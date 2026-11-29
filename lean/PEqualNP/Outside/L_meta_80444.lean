import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80444 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35814366062 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [6, 11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [8, 21]⟩,
    ⟨.or, [20, 22]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [12, 24]⟩,
    ⟨.and, [17, 23]⟩,
    ⟨.or, [11, 23]⟩,
    ⟨.and, [19, 27]⟩,
    ⟨.or, [24, 26]⟩,
    ⟨.or, [3, 29]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [25, 28]⟩,
    ⟨.or, [31, 32]⟩,
    ⟨.or, [4, 33]⟩,
    ⟨.and, [30, 34]⟩
  ], 35⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
