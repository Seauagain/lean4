import Lean

open Lean

/-!
Tests `importBase` and `importModulesFromBase`:
1. Verifies that incremental import from a base closure produces the same imported modules,
   constants, namespaces, and scoped extension states as a fresh `importModules`.
2. Verifies that a single `ImportBase` can be reused across multiple distinct delta import sets
   without cross-contamination.
3. Verifies both legacy (`level := .private`) and module-system (`level := .exported`) modes.
-/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts : Options := {}

  -- 1. Build a reusable base on `Init`
  let base ← importBase #[{ module := `Init }] opts (loadExts := true) (level := .private)

  -- 2. Extend base with two distinct delta modules and compare against fresh `importModules`
  let targets : Array (Array Import) := #[
    #[{ module := `Init }, { module := `Lean.Data.Name }],
    #[{ module := `Init }, { module := `Lean.Environment }]
  ]
  for imports in targets do
    let freshEnv ← importModules imports opts (loadExts := true) (level := .private)
    let incrEnv ← importModulesFromBase base imports opts

    unless incrEnv.header.moduleNames == freshEnv.header.moduleNames do
      throw <| IO.userError s!"moduleNames mismatch for {imports.map (·.module)}"

    unless incrEnv.constants.map₁.size == freshEnv.constants.map₁.size do
      throw <| IO.userError
        s!"constant count mismatch: incr={incrEnv.constants.map₁.size} vs fresh={freshEnv.constants.map₁.size}"

    -- Check namespace parity (tests `namespacesExt.addImportedDeltaFn?`)
    for ns in [`Lean, `Lean.Environment, `Lean.Name, `Nat, `List] do
      unless incrEnv.isNamespace ns == freshEnv.isNamespace ns do
        throw <| IO.userError s!"namespace mismatch for `{ns}`"
    let freshNsCount := freshEnv.getNamespaces.toArray.size
    let incrNsCount := incrEnv.getNamespaces.toArray.size
    unless incrNsCount == freshNsCount do
      throw <| IO.userError s!"namespace count mismatch: incr={incrNsCount} vs fresh={freshNsCount}"

    -- Check scoped extensions (`simpExtension` summary-based + `congrExtension` with `finalizeImport`)
    let freshSimp := (Meta.simpExtension.getState freshEnv).isLemma (.decl ``Nat.add_zero true false)
    let incrSimp := (Meta.simpExtension.getState incrEnv).isLemma (.decl ``Nat.add_zero true false)
    unless incrSimp == freshSimp do
      throw <| IO.userError s!"simpExtension state mismatch: incr={incrSimp} vs fresh={freshSimp}"

    let freshCongr := (Meta.congrExtension.getState freshEnv).get ``Eq |>.length
    let incrCongr := (Meta.congrExtension.getState incrEnv).get ``Eq |>.length
    unless incrCongr == freshCongr do
      throw <| IO.userError s!"congrExtension state mismatch: incr={incrCongr} vs fresh={freshCongr}"

  -- 3. Verify module-system (`level := .exported`) incremental import
  let modBase ← importBase #[{ module := `Init, isExported := true }] opts
    (loadExts := true) (level := .exported)
  let modImports : Array Import := #[
    { module := `Init, isExported := true },
    { module := `Lean.Data.Name, isExported := true }
  ]
  let freshModEnv ← importModules modImports opts (loadExts := true) (level := .exported)
  let incrModEnv ← importModulesFromBase modBase modImports opts
  unless incrModEnv.header.moduleNames == freshModEnv.header.moduleNames do
    throw <| IO.userError "module-mode moduleNames mismatch"
  unless incrModEnv.constants.map₁.size == freshModEnv.constants.map₁.size do
    throw <| IO.userError
      s!"module-mode constant count mismatch: incr={incrModEnv.constants.map₁.size} vs fresh={freshModEnv.constants.map₁.size}"
