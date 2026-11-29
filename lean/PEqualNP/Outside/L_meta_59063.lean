import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59063 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860854 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
