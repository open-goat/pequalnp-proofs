import PEqualNP.Defs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem PEqualNP.Outside.L_meta_148043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073437966287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
