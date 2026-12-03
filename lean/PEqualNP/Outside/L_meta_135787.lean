import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135787_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [17]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [21, 16]⟩, ⟨.or, [19, 15]⟩, ⟨.and, [22, 20]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [25, 23]⟩, ⟨.or, [24, 26]⟩], 27⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135787_aux

open PEqualNP.Outside.L_meta_135787_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135787 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7297111201 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
