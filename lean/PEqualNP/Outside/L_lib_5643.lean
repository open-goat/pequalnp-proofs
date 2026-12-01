import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5643

def cubes : Fin 15 → Fin 6 → Fin 3 := ![![2, 2, 1, 0, 0, 0], ![2, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 0, 2], ![1, 1, 2, 1, 0, 0], ![0, 0, 1, 1, 0, 2], ![1, 1, 0, 2, 1, 2], ![0, 1, 2, 1, 1, 0], ![1, 2, 0, 0, 0, 1], ![0, 1, 1, 2, 0, 1], ![1, 0, 0, 1, 2, 1], ![2, 0, 1, 0, 1, 1], ![0, 0, 0, 2, 1, 1], ![2, 1, 1, 1, 1, 1], ![1, 1, 1, 0, 2, 2], ![0, 2, 1, 0, 2, 0]]

theorem key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (Nat.testBit ((2094569713 : Nat) + (3417920203 : Nat) * 4294967296) (∑ i : Fin 6, if (![b0, b1, b2, b3, b4, b5] : Fin 6 → Bool) i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ j : Fin 15, ∀ i : Fin 6, cubes j i = (2 : Fin 3) ∨ cubes j i = (if (![b0, b1, b2, b3, b4, b5] : Fin 6 → Bool) i then 1 else 0)) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5643

theorem PEqualNP.Outside.L_lib_5643 : (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2094569713 : Nat) + (3417920203 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro code
  refine ⟨Finset.univ.image PEqualNP.Outside.L_lib_5643.cubes, Finset.card_image_le.trans (by simp), ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    ext i; fin_cases i <;> rfl
  have h := PEqualNP.Outside.L_lib_5643.key (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [← hx] at h
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  exact h
