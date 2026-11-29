import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74307 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [10, 22]⟩,
    ⟨.and, [23, 24]⟩
  ], 25⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
