import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80886
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
    ⟨.or, [8, 11]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.and, [2, 18]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [7, 20]⟩,
    ⟨.and, [3, 21]⟩,
    ⟨.or, [9, 18]⟩,
    ⟨.or, [8, 23]⟩,
    ⟨.and, [4, 24]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [5, 26]⟩,
    ⟨.or, [16, 22]⟩,
    ⟨.or, [19, 28]⟩,
    ⟨.or, [27, 29]⟩,
    ⟨.or, [13, 30]⟩,
    ⟨.or, [25, 31]⟩], 32⟩

end PEqualNP.Outside.L_meta_80886

theorem PEqualNP.Outside.L_meta_80886 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37037620324 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80886.witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.Outside.L_meta_80886.witness, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj
    change j < 21 at hj
    interval_cases j <;> decide
  · decide +kernel
