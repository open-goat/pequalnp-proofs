import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135849_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [11, 5]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [11, 19]⟩, ⟨.or, [21, 19]⟩, ⟨.and, [21, 22]⟩, ⟨.not, [23]⟩, ⟨.or, [24, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135849_aux

open PEqualNP.Outside.L_meta_135849_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135849 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
