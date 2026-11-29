import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68678 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7677270100 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [0, 9]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [3, 15]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [14, 21]⟩,
    ⟨.and, [5, 17]⟩,
    ⟨.or, [3, 19]⟩,
    ⟨.and, [20, 22]⟩,
    ⟨.and, [10, 21]⟩,
    ⟨.or, [25, 27]⟩,
    ⟨.and, [23, 28]⟩,
    ⟨.or, [24, 26]⟩,
    ⟨.or, [29, 30]⟩
  ], 31⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
