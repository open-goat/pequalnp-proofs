import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81122

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 11]⟩], 27⟩

end PEqualNP.Outside.L_meta_81122

theorem PEqualNP.Outside.L_meta_81122 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55614545649 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_81122.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_81122.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
