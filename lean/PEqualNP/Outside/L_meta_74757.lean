import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74757 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983779 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [4, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [13, 17]⟩,
    ⟨.not, [19]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [5, 22]⟩
  ], 23⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
