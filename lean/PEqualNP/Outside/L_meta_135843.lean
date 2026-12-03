import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135843_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 11]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [19, 14]⟩, ⟨.or, [17, 12]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [0, 19]⟩, ⟨.and, [15, 23]⟩, ⟨.or, [22, 21]⟩, ⟨.or, [25, 24]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135843_aux

open PEqualNP.Outside.L_meta_135843_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135843 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
