import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58257 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649532 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
