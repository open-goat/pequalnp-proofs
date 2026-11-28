import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56706 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147363 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
