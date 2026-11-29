import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72647 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497902 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [9, 20]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [20, 16]⟩, ⟨.and, [21, 22]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
