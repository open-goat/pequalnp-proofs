import Mathlib

namespace PEqualNP.Outside.L_lib_6017

def cover : Finset (Fin 6 → Fin 3) :=
  {![1, 2, 0, 1, 0, 0],
   ![0, 0, 1, 2, 2, 2],
   ![0, 1, 0, 2, 1, 0],
   ![1, 1, 1, 2, 2, 0],
   ![1, 2, 2, 0, 0, 1],
   ![2, 1, 0, 0, 2, 2],
   ![2, 0, 2, 1, 1, 1],
   ![0, 0, 2, 0, 2, 0],
   ![0, 2, 2, 1, 0, 1],
   ![2, 1, 1, 2, 0, 1],
   ![1, 2, 2, 0, 1, 0],
   ![1, 2, 1, 0, 0, 2]}

end PEqualNP.Outside.L_lib_6017

open PEqualNP.Outside.L_lib_6017

theorem PEqualNP.Outside.L_lib_6017 : (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 12 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2495584957 : Nat) + (857527806 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  dsimp only
  refine ⟨cover, by decide, ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    ext i
    fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e, x 5 = f
  revert a b c d e f
  decide
