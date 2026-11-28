import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56702 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116925 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.not, [12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
