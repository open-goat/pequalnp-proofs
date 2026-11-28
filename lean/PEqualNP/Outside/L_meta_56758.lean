import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56758 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147606 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
