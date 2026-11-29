import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80044 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46912350577 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [0, 8]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [11, 19]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [5, 20]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [23, 24]⟩,
    ⟨.or, [26, 27]⟩,
    ⟨.or, [23, 25]⟩,
    ⟨.or, [18, 29]⟩,
    ⟨.or, [22, 28]⟩,
    ⟨.and, [30, 31]⟩
  ], 32⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
