import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116002

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 2]⟩,
  ⟨.and, [7, 10]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.and, [8, 12]⟩,
  ⟨.or, [11, 13]⟩,
  ⟨.or, [14, 9]⟩,
  ⟨.not, [15]⟩], 16⟩

end PEqualNP.Outside.L_meta_116002

theorem PEqualNP.Outside.L_meta_116002 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231651 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_116002.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
