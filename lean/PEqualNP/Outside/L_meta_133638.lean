import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133638_aux

open PEqualNP.CircuitLowerBounds

-- Witness from lean/PEqualNP/Outside/L_meta_119994.lean at
-- 2e2c87ca9dcb4bdc0ad3d9f079a371f7865d41da; count its ten gates directly.
def witness : Circuit := ⟨[⟨.or, [3, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [10, 11]⟩,
  ⟨.not, [12]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [6, 11]⟩,
  ⟨.or, [5, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_133638_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133638 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160772 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133638_aux.witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133638_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
