import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80442 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8729710586 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [17, 6]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [19, 20]⟩, ⟨.and, [18, 12]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 1]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
