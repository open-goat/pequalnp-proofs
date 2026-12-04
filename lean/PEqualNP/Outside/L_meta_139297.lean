import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139297_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [17]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_139297_aux

open PEqualNP.Outside.L_meta_139297_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139297 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080773 (5 * i.val + j.val)) C := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
