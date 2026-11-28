import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58141 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376894 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
