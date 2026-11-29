import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_68098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22954967618 (6 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [17, 10]⟩, ⟨.and, [19, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [24, 22]⟩, ⟨.or, [25, 23]⟩], 26⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
