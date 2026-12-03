import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133660

open PEqualNP.CircuitLowerBounds

-- Wire 10 groups rows 3 and 4. Wire 15 selects neither that group nor column 4.
private def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [11, 17]⟩,
    ⟨.or, [5, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_133660

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_133660 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495525 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133660.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133660.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
