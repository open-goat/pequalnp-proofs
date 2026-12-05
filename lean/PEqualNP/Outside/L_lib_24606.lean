import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24606 :
  ∀ (n r m k : ℕ) (A : List PEqualNP.UniformTemplate.Rule), 1 ≤ n → 1 ≤ k → A ≠ [] →
    let T : List PEqualNP.UniformTemplate.Rule :=
      A ++ (PEqualNP.UniformTemplate.Rule.not A.length ::
        (List.range r).map (fun i => PEqualNP.UniformTemplate.Rule.ex (i + 1) (A.length + 1 + i)));
    let s : List ℕ := PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0);
    PEqualNP.UniformTemplate.getRel s T.length = (if PEqualNP.UniformTemplate.getRel s A.length = 2 ^ (n ^ r) - 1 then 0 else 2 ^ (n ^ r) - 1) := by
  decide +kernel
