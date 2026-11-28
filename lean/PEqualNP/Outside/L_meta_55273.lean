import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55273 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215357 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [0, 6]⟩,
    ⟨.or, [0, 7]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
