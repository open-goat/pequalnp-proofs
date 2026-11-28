import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56654 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113974 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [0, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
