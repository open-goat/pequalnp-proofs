import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56840 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149684 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
