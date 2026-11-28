import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58907
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [0, 3]⟩,
  ⟨.and, [2, 6]⟩,
  ⟨.or, [5, 7]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.or, [1, 9]⟩,
  ⟨.not, [10]⟩,
  ⟨.and, [2, 4]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.or, [3, 14]⟩,
  ⟨.and, [13, 15]⟩,
  ⟨.or, [12, 16]⟩,
  ⟨.or, [11, 17]⟩], 18⟩

lemma fanin : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58907

open PEqualNP.Outside.L_meta_58907 in
theorem PEqualNP.Outside.L_meta_58907 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182713 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, fanin, by decide, by decide +kernel⟩
