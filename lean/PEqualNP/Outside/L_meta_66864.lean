import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66864 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36058725847 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [6, 19]⟩,
    ⟨.or, [20, 22]⟩,
    ⟨.or, [21, 23]⟩,
    ⟨.and, [17, 24]⟩,
    ⟨.or, [25, 26]⟩
  ], 27⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
