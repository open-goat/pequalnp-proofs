import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123467

-- Adapted from L_meta_120132.lean at d4827405464f1c610b4ee87eec0ef312e9719627.
-- The final repeated conjunction is removed and its earlier value is returned.
private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_123467

theorem PEqualNP.Outside.L_meta_123467 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_123467.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_123467.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide
  · decide +kernel
