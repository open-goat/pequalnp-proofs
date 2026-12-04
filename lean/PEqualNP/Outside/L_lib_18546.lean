import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_18546 :
  (∀ (c : Fin 5 → ZMod 3), (∀ i : Fin 5, c i ≠ c (i + 1)) →
    (∀ (i0 : Fin 5) (k : ZMod 3), (∀ j : Fin 5, j ≠ i0 → c j ≠ k) →
      c i0 = k ∧ (Finset.univ : Finset (Fin 5)).sum c + k = 0) ∧
    (∀ (i1 i2 : Fin 5) (k : ZMod 3), i1 ≠ i2 → c i1 = k → c i2 = k →
      ∀ j : Fin 5, j ≠ i1 → j ≠ i2 → c j ≠ k)) ∧
  (∀ (c : Fin 7 → ZMod 3), (∀ i : Fin 7, c i ≠ c (i + 1)) →
    (∀ (i0 : Fin 7) (k : ZMod 3), (∀ j : Fin 7, j ≠ i0 → c j ≠ k) → c i0 = k) ∧
    (∀ (i1 i2 i3 : Fin 7) (k : ZMod 3), i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      c i1 = k → c i2 = k → c i3 = k →
      ∀ j : Fin 7, j ≠ i1 → j ≠ i2 → j ≠ i3 → c j ≠ k)) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
