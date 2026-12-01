import Mathlib

namespace PEqualNP.Outside.L_lib_5687_aux

def cover : Finset (Fin 6 → Fin 3) :=
  {![0, 0, 0, 2, 0, 1], ![0, 0, 1, 1, 2, 1],
   ![0, 1, 0, 0, 1, 2], ![0, 1, 1, 2, 2, 0],
   ![0, 2, 0, 1, 0, 2], ![0, 2, 2, 0, 1, 0],
   ![1, 0, 2, 0, 1, 1], ![1, 0, 2, 1, 2, 0],
   ![1, 1, 0, 2, 0, 1], ![1, 1, 1, 2, 1, 1],
   ![1, 2, 2, 1, 1, 0], ![2, 1, 2, 1, 0, 1],
   ![2, 2, 1, 1, 1, 0]}

end PEqualNP.Outside.L_lib_5687_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_5687 :
    let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
    ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧
      ∀ x : Fin 6 → Bool,
        (Nat.testBit ((4199900992 : Nat) + (2426854665 : Nat) * 4294967296) (code x) = true ↔
          ∃ cube ∈ cover, ∀ i : Fin 6,
            cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  refine ⟨PEqualNP.Outside.L_lib_5687_aux.cover, ?_, ?_⟩
  · decide
  · decide
