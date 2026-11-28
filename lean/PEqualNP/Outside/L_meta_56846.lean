import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56846 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164009 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [10, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
