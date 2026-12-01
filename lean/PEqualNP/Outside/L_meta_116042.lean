import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116042_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩, ⟨.not, [13]⟩, ⟨.not, [14]⟩], 15⟩

end PEqualNP.Outside.L_meta_116042_aux

theorem PEqualNP.Outside.L_meta_116042 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 6 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16236000 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116042_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116042_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
