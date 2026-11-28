import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56839 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149566 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
