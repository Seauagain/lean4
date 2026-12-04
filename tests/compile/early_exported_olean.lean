import Lean

open Lean

/-!
End-to-end test of single-file early `.olean` emission (`--early-olean-ready`):
1. Spawns `lean` on an unsplit `module` `EarlyUpstream` whose `public theorem slow_thm` blocks in
   its async proof tactic until `./_tmp_early_olean_test/downstream_done` is created.
2. Waits for `--early-olean-ready` to be signaled while `EarlyUpstream`'s proof is still blocked.
3. Compiles `EarlyDownstream` (`public import EarlyUpstream`), using `EarlyUpstream.slow_thm` while
   `EarlyUpstream`'s proof is still blocked — proving downstream elaboration proceeds before the
   upstream proof finishes, with zero `sorryAx` and zero `.private.lean` splitting.
4. Unblocks `EarlyUpstream`'s proof, verifies exit code 0, verifies `.olean` was not rewritten by
   `finishWriteModule` and is byte-identical to a normal build, and verifies `.olean.server` and
   `.olean.private` are produced cleanly.
5. Verifies that a failing async theorem proof still fails the build and removes the early `.olean`.
-/
private def waitForFile (path : System.FilePath) (timeoutMs : Nat := 15000) : IO Unit := do
  let mut waited := 0
  while !(← path.pathExists) do
    if waited ≥ timeoutMs then
      throw <| IO.userError s!"timed out waiting for '{path}'"
    IO.sleep 20
    waited := waited + 20

unsafe def main : IO Unit := do
  let workDir : System.FilePath := "./_tmp_early_olean_test"
  if ← workDir.pathExists then
    IO.FS.removeDirAll workDir
  IO.FS.createDirAll workDir

  try
    let upSrc := workDir / "EarlyUpstream.lean"
    let upOlean := workDir / "EarlyUpstream.olean"
    let downSrc := workDir / "EarlyDownstream.lean"
    let downOlean := workDir / "EarlyDownstream.olean"
    let readyFile := workDir / "ready"
    let gateFile := workDir / "downstream_done"

    IO.FS.writeFile upSrc s!"module\n\
meta import Lean\n\
\n\
public def val : Nat := 42\n\
\n\
meta def waitForGate : Lean.Elab.Tactic.TacticM Unit := do\n\
  let gate : System.FilePath := {repr gateFile.toString}\n\
  let mut waited := 0\n\
  while !(← gate.pathExists) do\n\
    if waited ≥ 15000 then\n\
      throwError \"timed out waiting for downstream gate\"\n\
    IO.sleep 20\n\
    waited := waited + 20\n\
\n\
local elab \"wait_for_gate\" : tactic => waitForGate\n\
\n\
public theorem slow_thm : val = 42 := by\n\
  wait_for_gate\n\
  rfl\n"

    IO.FS.writeFile downSrc
      "module\n\
public import EarlyUpstream\n\
\n\
public theorem use_upstream : EarlyUpstream.val = 42 :=\n\
  EarlyUpstream.slow_thm\n"

    let curPath := (← IO.getEnv "LEAN_PATH").getD ""
    let sep := System.SearchPath.separator.toString
    let leanPath := if curPath.isEmpty then workDir.toString else s!"{workDir}{sep}{curPath}"

    -- 1. Spawn upstream with `--early-olean-ready` while proof gate is closed
    let child ← IO.Process.spawn {
      cmd := "lean"
      args := #[
        "-R", workDir.toString,
        "-o", upOlean.toString,
        s!"--early-olean-ready={readyFile}",
        upSrc.toString
      ]
      env := #[("LEAN_PATH", some leanPath)]
      stdout := .piped
      stderr := .piped
    }

    -- 2. Wait for early `.olean` signal while upstream proof is still running
    waitForFile readyFile

    -- Verify `.olean` exists while `.olean.private` has not yet been written
    unless ← upOlean.pathExists do
      throw <| IO.userError "early .olean was not written before ready marker"
    if ← (OLeanLevel.private.adjustFileName upOlean).pathExists then
      throw <| IO.userError ".olean.private should not exist while upstream proof is still blocked"
    let earlyBytes ← IO.FS.readBinFile upOlean

    -- 3. Compile downstream while upstream proof is still blocked
    let downOut ← IO.Process.output {
      cmd := "lean"
      args := #[
        "-R", workDir.toString,
        "-o", downOlean.toString,
        downSrc.toString
      ]
      env := #[("LEAN_PATH", some leanPath)]
    }
    unless downOut.exitCode == 0 do
      IO.FS.writeFile gateFile "unblock\n"
      let _ ← child.wait
      throw <| IO.userError
        s!"downstream failed against early .olean (exit {downOut.exitCode}):\n\
          stdout:\n{downOut.stdout}\nstderr:\n{downOut.stderr}"

    -- 4. Unblock upstream proof and verify clean completion + byte identity
    IO.FS.writeFile gateFile "done\n"
    let upRc ← child.wait
    let upErr ← child.stderr.readToEnd
    unless upRc == 0 do
      throw <| IO.userError s!"upstream failed after gate release (exit {upRc}):\n{upErr}"
    unless ← (OLeanLevel.server.adjustFileName upOlean).pathExists do
      throw <| IO.userError ".olean.server missing after upstream completion"
    unless ← (OLeanLevel.private.adjustFileName upOlean).pathExists do
      throw <| IO.userError ".olean.private missing after upstream completion"

    let finalBytes ← IO.FS.readBinFile upOlean
    unless finalBytes == earlyBytes do
      throw <| IO.userError "final .olean differed from early-emitted .olean"

    let refOlean := workDir / "EarlyUpstreamRef.olean"
    let refOut ← IO.Process.output {
      cmd := "lean"
      args := #[
        "-R", workDir.toString,
        "-o", refOlean.toString,
        upSrc.toString
      ]
      env := #[("LEAN_PATH", some leanPath)]
    }
    unless refOut.exitCode == 0 do
      throw <| IO.userError s!"reference build failed:\n{refOut.stderr}"
    let refBytes ← IO.FS.readBinFile refOlean
    unless earlyBytes == refBytes do
      throw <| IO.userError "early .olean is not byte-identical to standard writeModule output"

    -- 5. Verify failing async theorem proof fails the build and removes the early `.olean`
    let badSrc := workDir / "EarlyBad.lean"
    let badOlean := workDir / "EarlyBad.olean"
    let badReady := workDir / "bad_ready"
    IO.FS.writeFile badSrc
      "module\n\
public theorem broken : 1 = 2 := by\n\
  rfl\n"
    let badOut ← IO.Process.output {
      cmd := "lean"
      args := #[
        "-R", workDir.toString,
        "-o", badOlean.toString,
        s!"--early-olean-ready={badReady}",
        badSrc.toString
      ]
      env := #[("LEAN_PATH", some leanPath)]
    }
    unless badOut.exitCode != 0 do
      throw <| IO.userError "failing proof unexpectedly succeeded"
    if ← badOlean.pathExists then
      throw <| IO.userError "early .olean should be removed when async proof fails"
  finally
    if ← workDir.pathExists then
      IO.FS.removeDirAll workDir
