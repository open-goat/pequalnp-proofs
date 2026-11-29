import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68590 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13667211733 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 10]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [15, 6]⟩,
    ⟨.or, [15, 9]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [1, 16]⟩,
    ⟨.and, [2, 12]⟩, ⟨.and, [3, 18]⟩, ⟨.and, [4, 17]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [20, 21]⟩,
    ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide
  · decide +kernel
