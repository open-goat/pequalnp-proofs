import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56756 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147502 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
