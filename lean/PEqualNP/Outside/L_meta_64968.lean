import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64968 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333123 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [7, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.and, [14, 19]⟩,
    ⟨.or, [15, 20]⟩,
    ⟨.or, [21, 22]⟩
  ], 23⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
