import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57801

open PEqualNP.CircuitLowerBounds

-- Finite replay pattern from 60f94483b0c1935df53c4b64ea7bc2e50432b13e,
-- lean/PEqualNP/Outside/L_meta_24157.lean, with a new shared twelve-gate witness.
def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 8]⟩,
    ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 13]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_57801

theorem PEqualNP.Outside.L_meta_57801 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50729 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57801.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57801.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
