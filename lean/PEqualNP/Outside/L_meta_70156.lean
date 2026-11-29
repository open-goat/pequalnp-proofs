import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70156 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11766880 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [5, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
