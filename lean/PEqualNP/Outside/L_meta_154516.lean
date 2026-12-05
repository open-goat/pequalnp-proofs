import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154516 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364526652039827455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
