import Mathlib

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_6225 :
    let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
    ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool,
      (Nat.testBit ((2327651322 : Nat) + (4121427656 : Nat) * 4294967296) (code x) = true ↔
        ∃ cube ∈ cover, ∀ i : Fin 6,
          cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  dsimp only
  refine ⟨{![0, 1, 2, 1, 2, 1], ![0, 2, 0, 0, 1, 2],
    ![0, 2, 2, 1, 1, 1], ![1, 0, 2, 0, 1, 1],
    ![1, 0, 2, 1, 0, 2], ![1, 0, 2, 2, 0, 0],
    ![1, 1, 1, 2, 1, 2], ![1, 1, 2, 0, 2, 0],
    ![1, 1, 2, 2, 0, 1], ![1, 2, 0, 1, 1, 0],
    ![2, 0, 0, 1, 0, 0], ![2, 0, 1, 0, 2, 0],
    ![2, 1, 1, 0, 0, 2], ![2, 2, 1, 1, 2, 1]}, ?_, ?_⟩
  · decide
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      ext i
      fin_cases i <;> rfl
    rw [hx]
    generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e, x 5 = f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
