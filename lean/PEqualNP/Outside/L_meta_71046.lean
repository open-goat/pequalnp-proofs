import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71046 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64086287673 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 17]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [16, 22]⟩,
    ⟨.or, [12, 19]⟩,
    ⟨.or, [4, 18]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [1, 24]⟩,
    ⟨.or, [0, 25]⟩,
    ⟨.or, [21, 25]⟩,
    ⟨.or, [20, 24]⟩,
    ⟨.or, [20, 28]⟩,
    ⟨.or, [5, 23]⟩,
    ⟨.and, [27, 31]⟩,
    ⟨.and, [30, 32]⟩,
    ⟨.and, [26, 29]⟩,
    ⟨.or, [33, 34]⟩,
    ⟨.or, [35, 36]⟩
  ], 37⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
