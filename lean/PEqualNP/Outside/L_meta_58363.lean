import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58363

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 10]⟩,
    ⟨.or, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 13]⟩,
    ⟨.and, [2, 5]⟩, ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_58363

theorem PEqualNP.Outside.L_meta_58363 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279154621 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58363.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58363.witness]
