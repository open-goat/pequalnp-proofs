import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133954

open PEqualNP.CircuitLowerBounds

-- Cover the zero entries instead of the ones. On one-hot row inputs,
-- the complement of the union of the last two rows is the first three rows.
private def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [15, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_133954

open PEqualNP.Outside.L_meta_133954 in
theorem PEqualNP.Outside.L_meta_133954 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561317 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
