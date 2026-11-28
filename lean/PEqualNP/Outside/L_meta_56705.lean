import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56705 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2117439 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
