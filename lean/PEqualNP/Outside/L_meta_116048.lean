import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116048_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [6, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_116048_aux

theorem PEqualNP.Outside.L_meta_116048 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 6 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16236007 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116048_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116048_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
