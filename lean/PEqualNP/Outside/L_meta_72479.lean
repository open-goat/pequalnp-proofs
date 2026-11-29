import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_72479 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430316 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [15, 11]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
