import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55376

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 8]⟩,
    ⟨.or, [3, 8]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [7, 12]⟩,
    ⟨.or, [9, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_55376

theorem PEqualNP.Outside.L_meta_55376 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2330301 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_55376.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_55376.witness]
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
