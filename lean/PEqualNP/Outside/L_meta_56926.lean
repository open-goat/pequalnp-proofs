import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165559 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
