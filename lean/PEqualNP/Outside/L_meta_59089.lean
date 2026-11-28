import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59089

open PEqualNP.CircuitLowerBounds

-- Finite evaluation proof pattern adapted from lean/PEqualNP/Outside/L_meta_24157.lean
-- at 86185da430ce933102784af0f36af2756095fa9e; the circuit is new.
private def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [8, 10]⟩,
    ⟨.or, [4, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [13, 15]⟩,
    ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.not, [19]⟩], 20⟩

end PEqualNP.Outside.L_meta_59089

theorem PEqualNP.Outside.L_meta_59089 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279137980 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_59089.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59089.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
