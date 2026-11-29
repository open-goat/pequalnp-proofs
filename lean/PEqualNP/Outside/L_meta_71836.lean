import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71836

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.or, [10, 4]⟩,
  ⟨.not, [10]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.and, [13, 1]⟩,
  ⟨.and, [6, 11]⟩,
  ⟨.and, [9, 12]⟩,
  ⟨.or, [15, 16]⟩,
  ⟨.or, [17, 14]⟩,
  ⟨.or, [18, 5]⟩], 19⟩

lemma fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_71836

open PEqualNP.Outside.L_meta_71836 in
theorem PEqualNP.Outside.L_meta_71836 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497891 (5 * i.val + j.val)) C) := by
  exact ⟨witness, fan, by decide, by decide, by decide +kernel⟩
