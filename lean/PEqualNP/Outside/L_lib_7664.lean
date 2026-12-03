import Mathlib

theorem PEqualNP.Outside.L_lib_7664 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (3 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x3.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ (keep = false ∨ x2 ≠ x3); ∀ a b : Fin 3, (fits true a b ↔ (194 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  have emptyExists (p : Fin 0 → Prop) : (∃ i, p i) ↔ False :=
    ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.exists_fin_succ, emptyExists, or_false] <;>
    simp (config := { decide := true })
