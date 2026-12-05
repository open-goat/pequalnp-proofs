import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149106 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72344588906659839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

