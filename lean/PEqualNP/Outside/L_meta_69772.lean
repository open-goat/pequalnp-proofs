import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_69772 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7441440 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
