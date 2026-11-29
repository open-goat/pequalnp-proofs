import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_69795 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507010 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
