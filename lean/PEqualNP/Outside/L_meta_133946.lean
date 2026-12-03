import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133946

open PEqualNP.CircuitLowerBounds

-- Witness from lean/PEqualNP/Outside/L_meta_72695.lean at
-- 192ae4d65a908efa05d8323729dfe63cfeb3991c. Here we check FanInTwo
-- directly and use the actual list length for the tighter bound.
private def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [16, 10]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_133946

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_133946 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560293 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133946.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133946.witness]
  · decide +kernel
  · decide +kernel
  · decide +kernel
