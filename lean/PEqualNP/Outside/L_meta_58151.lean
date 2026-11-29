import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58151_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_58151_aux

theorem PEqualNP.Outside.L_meta_58151 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409265 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58151_aux.witness, PEqualNP.Outside.L_meta_58151_aux.fan, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
