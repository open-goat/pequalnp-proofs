import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80204 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3180414949 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [3, 11]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [5, 19]⟩,
    ⟨.or, [3, 19]⟩,
    ⟨.and, [14, 22]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 24]⟩,
    ⟨.or, [21, 23]⟩,
    ⟨.or, [25, 26]⟩,
    ⟨.or, [13, 18]⟩,
    ⟨.and, [20, 29]⟩,
    ⟨.or, [27, 28]⟩,
    ⟨.or, [30, 31]⟩
  ], 32⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
