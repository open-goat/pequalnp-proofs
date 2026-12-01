import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124636

-- Adapted from ca038888fb7791e4a5af6a2d3978008fe5fac27d,
-- lean/PEqualNP/Outside/L_meta_71684.lean; tightened size bound.
def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 2]⟩,
  ⟨.or, [1, 5]⟩,
  ⟨.or, [2, 6]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.and, [7, 10]⟩,
  ⟨.or, [0, 11]⟩,
  ⟨.or, [9, 11]⟩,
  ⟨.or, [3, 13]⟩,
  ⟨.or, [13, 15]⟩,
  ⟨.and, [16, 17]⟩,
  ⟨.and, [12, 18]⟩,
  ⟨.or, [14, 20]⟩,
  ⟨.or, [19, 21]⟩], 22⟩

lemma size_bound : C.size ≤ 14 := by decide

end PEqualNP.Outside.L_meta_124636

open PEqualNP.Outside.L_meta_124636 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_124636 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493638 (5 * i.val + j.val)) C := by
  refine ⟨C, ?_, ?_, size_bound, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
