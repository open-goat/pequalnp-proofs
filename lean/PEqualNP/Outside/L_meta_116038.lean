import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_116038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235815 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.not, [14]⟩], 15⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel
