import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24716 :
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (M : DFA Bool σ),
    ∃ T : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 5 true T = true ∧
    ∀ n m : ℕ, 1 ≤ n →
      (PEqualNP.UniformTemplate.answer n 5 m T = true ↔ (List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ M.accepts) := by
  decide +kernel
