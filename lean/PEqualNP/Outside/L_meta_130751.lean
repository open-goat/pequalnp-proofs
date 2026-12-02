import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130751_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [14, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [3, 21]⟩, ⟨.or, [18, 22]⟩, ⟨.or, [0, 19]⟩, ⟨.and, [15, 21]⟩, ⟨.or, [24, 9]⟩, ⟨.and, [22, 16]⟩, ⟨.and, [26, 22]⟩, ⟨.or, [28, 17]⟩, ⟨.or, [29, 20]⟩], 30⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_130751_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_130751 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2633643143 (6 * i.val + j.val)) C)) := by
  refine ⟨PEqualNP.Outside.L_meta_130751_aux.witness, PEqualNP.Outside.L_meta_130751_aux.basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
