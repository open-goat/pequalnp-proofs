import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130741_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [8, 18]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [19, 20]⟩, ⟨.not, [22]⟩, ⟨.and, [23, 21]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [24, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_130741_aux

open PEqualNP.Outside.L_meta_130741_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_130741 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1955048825 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
