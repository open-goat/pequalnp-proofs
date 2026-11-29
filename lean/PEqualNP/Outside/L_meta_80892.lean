import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80892
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 16]⟩,
    ⟨.and, [7, 17]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 19]⟩,
    ⟨.or, [5, 20]⟩,
    ⟨.and, [8, 21]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [9, 23]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 25]⟩,
    ⟨.or, [0, 26]⟩,
    ⟨.and, [10, 27]⟩,
    ⟨.or, [4, 17]⟩,
    ⟨.and, [11, 29]⟩,
    ⟨.or, [24, 30]⟩,
    ⟨.or, [28, 31]⟩,
    ⟨.or, [22, 32]⟩,
    ⟨.or, [15, 33]⟩,
    ⟨.or, [18, 34]⟩], 35⟩

end PEqualNP.Outside.L_meta_80892

theorem PEqualNP.Outside.L_meta_80892 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31888205431 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80892.witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.Outside.L_meta_80892.witness, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj
    change j < 24 at hj
    interval_cases j <;> decide
  · decide +kernel
