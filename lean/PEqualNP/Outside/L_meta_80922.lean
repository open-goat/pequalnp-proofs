import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80922 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8442755396 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [17, 14]⟩,
    ⟨.and, [7, 18]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [20, 14]⟩,
    ⟨.and, [8, 21]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [26, 22]⟩,
    ⟨.or, [27, 23]⟩,
    ⟨.or, [28, 24]⟩,
    ⟨.or, [29, 25]⟩
  ], 30⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
