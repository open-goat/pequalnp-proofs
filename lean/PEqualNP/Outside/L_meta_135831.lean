import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135831_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [2, 14]⟩, ⟨.not, [17]⟩, ⟨.and, [19, 21]⟩, ⟨.and, [22, 18]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135831_aux

open PEqualNP.Outside.L_meta_135831_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135831 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2124036933 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
