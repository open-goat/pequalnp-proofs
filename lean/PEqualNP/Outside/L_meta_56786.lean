import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56786 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147636 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
