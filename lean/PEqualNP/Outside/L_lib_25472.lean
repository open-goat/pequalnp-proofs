import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25472 :
  ∀ L : Language Bool, L ∈ PEqualNP.Library.P →
    ∃ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r true T = true ∧
    ∀ n m : ℕ, 1 ≤ n → (PEqualNP.UniformTemplate.answer n r m T = true ↔ (List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ L) := by
  decide +kernel
