import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80280 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64694068495 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [9, 11]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.or, [4, 19]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.or, [3, 18]⟩,
    ⟨.or, [17, 21]⟩,
    ⟨.and, [20, 22]⟩,
    ⟨.and, [20, 24]⟩,
    ⟨.and, [23, 26]⟩,
    ⟨.or, [25, 27]⟩
  ], 28⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
