import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24601 :
    let T : List PEqualNP.UniformTemplate.Rule :=
      [PEqualNP.UniformTemplate.Rule.prev 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.prev 7, PEqualNP.UniformTemplate.Rule.and 3 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.or 4 6];
    PEqualNP.UniformTemplate.WellFormed 1 false T = true ∧
    ∀ n m : ℕ, 1 ≤ n →
      ((PEqualNP.UniformTemplate.answer n 1 m T = true ↔ (n % 4 = 1 ∨ n % 4 = 2)) ∧
       (PEqualNP.UniformTemplate.answer n 2 m T = true ↔ n % 2 = 1)) := by
  decide +kernel
