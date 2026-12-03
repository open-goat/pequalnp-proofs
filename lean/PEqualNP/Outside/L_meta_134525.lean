import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_134525_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [17, 15]⟩, ⟨.not, [18]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 20]⟩, ⟨.and, [21, 19]⟩], 22⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_134525_aux

open PEqualNP.Outside.L_meta_134525_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134525 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724971 (5 * i.val + j.val)) C := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
