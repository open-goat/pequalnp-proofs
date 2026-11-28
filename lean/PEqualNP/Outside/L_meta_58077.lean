import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58077 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311461 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [7, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
