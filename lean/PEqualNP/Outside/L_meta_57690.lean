import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57690 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274843814 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 16]⟩
  ], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
