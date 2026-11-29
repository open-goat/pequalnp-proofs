import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80806
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
    ⟨.or, [6, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [11, 17]⟩,
    ⟨.and, [1, 18]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [7, 20]⟩,
    ⟨.or, [9, 21]⟩,
    ⟨.and, [2, 22]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [8, 24]⟩,
    ⟨.and, [3, 25]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [7, 28]⟩,
    ⟨.and, [5, 29]⟩,
    ⟨.or, [16, 30]⟩,
    ⟨.or, [27, 31]⟩,
    ⟨.or, [23, 32]⟩,
    ⟨.or, [26, 33]⟩,
    ⟨.or, [19, 34]⟩], 35⟩

end PEqualNP.Outside.L_meta_80806

theorem PEqualNP.Outside.L_meta_80806 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8182164151 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80806.witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.Outside.L_meta_80806.witness, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj
    change j < 24 at hj
    interval_cases j <;> decide
  · decide +kernel
