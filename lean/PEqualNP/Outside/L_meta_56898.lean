import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56898 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165289 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [11, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
