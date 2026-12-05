import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24690 :
  ∀ (l : List ℕ) (x i : ℕ),
    PEqualNP.UniformTemplate.getRel l 0 = PEqualNP.UniformTemplate.getRel l 1 ∧
    (l.length < i → PEqualNP.UniformTemplate.getRel l i = 0) ∧
    (1 ≤ i → i ≤ l.length → PEqualNP.UniformTemplate.getRel (l ++ [x]) i = PEqualNP.UniformTemplate.getRel l i) ∧
    PEqualNP.UniformTemplate.getRel (l ++ [x]) (l.length + 1) = x := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
