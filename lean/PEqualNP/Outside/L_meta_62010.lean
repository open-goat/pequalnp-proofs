import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_62010 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27933674569 (6 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [15, 11]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [13, 17]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
