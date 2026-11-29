import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80896

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80896

theorem PEqualNP.Outside.L_meta_80896 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61770888737 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80896.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80896.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
