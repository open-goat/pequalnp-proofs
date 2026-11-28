import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_58441 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164515 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.and, [17, 18]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
