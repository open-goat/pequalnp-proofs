import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154759 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445617297629118259 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
