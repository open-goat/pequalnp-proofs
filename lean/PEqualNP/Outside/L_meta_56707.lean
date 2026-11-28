import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56707 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147364 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
