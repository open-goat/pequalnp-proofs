import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133956 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563425 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.and, [1, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.or, [14, 17]⟩
  ], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
