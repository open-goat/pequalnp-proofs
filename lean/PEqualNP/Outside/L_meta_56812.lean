import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56812 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147760 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
