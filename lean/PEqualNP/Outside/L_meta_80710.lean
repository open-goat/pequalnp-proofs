import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_80710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34011527101 (6 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [19, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [21, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 8]⟩, ⟨.or, [24, 9]⟩, ⟨.and, [14, 22]⟩, ⟨.and, [16, 20]⟩, ⟨.and, [12, 25]⟩, ⟨.and, [18, 7]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [30, 28]⟩, ⟨.or, [31, 29]⟩], 32⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
