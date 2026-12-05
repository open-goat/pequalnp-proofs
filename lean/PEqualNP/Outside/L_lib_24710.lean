import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24710 :
  ∀ n m u v : ℕ, u < n → v < n →
    ((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).length = n * n ∧
    (((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).reverse).getD ((n - 1 - u) * n + (n - 1 - v)) false = PEqualNP.UniformTemplate.adj m u v := by
  decide +kernel
