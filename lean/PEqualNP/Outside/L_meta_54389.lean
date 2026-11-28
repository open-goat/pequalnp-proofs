import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54389
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.and, [3, 4]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.or, [7, 11]⟩,
  ⟨.and, [2, 12]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [11, 15]⟩,
  ⟨.or, [4, 16]⟩,
  ⟨.and, [14, 17]⟩,
  ⟨.or, [13, 18]⟩,
  ⟨.or, [10, 19]⟩], 20⟩

lemma monotone : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54389

open PEqualNP.Outside.L_meta_54389 in
theorem PEqualNP.Outside.L_meta_54389 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (323063 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  exact ⟨witness, monotone, by decide, by decide +kernel⟩
