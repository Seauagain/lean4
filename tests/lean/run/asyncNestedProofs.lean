/-!
Tests for asynchronous elaboration of nested `Prop` tactic proofs (`Elab.asyncProofs`).
-/

set_option Elab.async true
set_option Elab.asyncProofs true

-- 1. Unused section variable & unused section instance + `omit`
section
variable {UnusedType : Type _} [Inhabited UnusedType] {L : Nat} (n : Nat)

def defWithNestedBy : { k : Nat // k > n } :=
  ⟨n + 1, by omega⟩

omit [Inhabited UnusedType] in
theorem checkNoUnusedSectionVar : (defWithNestedBy n).1 = n + 1 := rfl
end

-- 2. `def := by refine` with inline `by`, `·`, `{ ... }`, and tail `Prop` goal
structure Pack (n : Nat) where
  val : Nat
  h1 : val > n
  h2 : val + val = 2 * n + 2
  h3 : val * 1 = n + 1
  h4 : n < val + 1

def packDef (n : Nat) : Pack n := by
  let m := n + 1
  have hm : m = n + 1 := rfl
  refine ⟨m, by omega, ?_, ?_, ?_⟩
  · omega
  { simp [m] }
  omega

-- 3. `Prop`-valued `instance`
class MyPos (n : Nat) : Prop where
  pos : 0 < n

instance (n : Nat) : MyPos (n + 1) := by
  exact ⟨Nat.succ_pos n⟩

-- 4. Universe polymorphism with unused section universe (must not leak `v` into `polyDef`)
section
universe u v
variable {α : Type u} {β : Type v}
def polyDef (x : α) : { y : α // y = x } := ⟨x, by exact rfl⟩
theorem checkPoly (x : α) : (polyDef x).1 = x := rfl
end

-- 5. Recursive `def` (must stay sound and never break structural/WF recursion)
def recWithProof : Nat → { k : Nat // k ≥ 0 }
  | 0 => ⟨0, by omega⟩
  | n + 1 =>
    let r := recWithProof n
    ⟨r.1 + 1, by omega⟩

-- 6. Goal with unassigned metavariable solved by tactic (must fall back to sync)
def mvarInGoal : Nat :=
  let x : Nat := _
  have _ : x = 42 := by exact rfl
  x

-- 7. `Eq.rec` with trivial `by rfl` (definitional reduction preserved)
def castRfl (x : Fin (2 + 2)) : Fin 4 :=
  (by rfl : 2 + 2 = 4) ▸ x

theorem castRfl_eq (x : Fin 4) : castRfl x = x := rfl

-- 8. Verify zero `sorryAx` in all axioms
#print axioms defWithNestedBy
#print axioms packDef
#print axioms polyDef
#print axioms recWithProof
