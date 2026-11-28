import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56841 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149685 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
