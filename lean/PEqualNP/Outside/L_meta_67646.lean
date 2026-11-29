import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_67646 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58867915898 (6 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [16, 7]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [0, 20]⟩, ⟨.and, [17, 15]⟩, ⟨.and, [14, 18]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
