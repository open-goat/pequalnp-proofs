import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70269 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950657 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [8, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.or, [17, 20]⟩
  ], 21⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
