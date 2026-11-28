import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_54746

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 12]⟩,
    ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩], 15⟩

end PEqualNP.Outside.L_meta_54746

-- Finite replay follows L_meta_24157.lean at 775c070f55f4a80bd261b0e318e794e5dc11b5f8,
-- with a new circuit and the posted six-input mask.
theorem PEqualNP.Outside.L_meta_54746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649901 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_54746.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_54746.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
