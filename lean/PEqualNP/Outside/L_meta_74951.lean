import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74951

def candidate : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [11, 17]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.or, [13, 19]⟩,
    ⟨.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74951

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem PEqualNP.Outside.L_meta_74951 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268909 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74951.candidate, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_74951.candidate]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
