import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56691 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114974 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
