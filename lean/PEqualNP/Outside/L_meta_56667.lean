import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56667 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114863 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [9, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
