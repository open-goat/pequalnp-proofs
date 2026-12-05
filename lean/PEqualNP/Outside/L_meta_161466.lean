import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161466 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557351567360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

