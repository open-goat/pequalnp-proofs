import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_71994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565453 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
