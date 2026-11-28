import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58082 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311731 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
