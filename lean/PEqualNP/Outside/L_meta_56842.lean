import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56842 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149689 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
