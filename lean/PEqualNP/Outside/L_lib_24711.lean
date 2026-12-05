import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24711 :
  ∀ d r : ℕ, 1 ≤ d → 2 * d ≤ r →
    ∃ K : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r true K = true ∧ K.length ≤ d * d + d ∧
    ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m K k (K.map fun _ => 0)) K.length =
        PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => decide ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 < (List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (d + j + 1))) 0)) := by
  decide +kernel
