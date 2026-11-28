import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58294 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715838 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.not, [17]⟩], 18⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff]
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
