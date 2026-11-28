import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58057

open PEqualNP.CircuitLowerBounds

-- The first two wires group inputs 1, 2 and 4, 5, respectively.
def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [8]⟩,
    ⟨.and, [6, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 12]⟩,
    ⟨.and, [0, 7]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_58057

-- Finite circuit verification follows lean/PEqualNP/Outside/L_meta_24157.lean
-- at 785d9d715124c0eadc94c611bd9db521bafc26c4, with the witness and bounds changed.
theorem PEqualNP.Outside.L_meta_58057 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313656 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58057.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58057.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
