import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58798 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071669 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.not, [17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff]
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
