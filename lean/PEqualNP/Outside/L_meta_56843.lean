import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56843 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149822 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
