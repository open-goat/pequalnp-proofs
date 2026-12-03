import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135842_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [8, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [16]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 20]⟩, ⟨.or, [21, 19]⟩, ⟨.and, [22, 14]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135842_aux

open PEqualNP.Outside.L_meta_135842_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135842 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3031497126 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
