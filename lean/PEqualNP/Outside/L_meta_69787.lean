import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_69787 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7475297 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [17, 16]⟩], 18⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
