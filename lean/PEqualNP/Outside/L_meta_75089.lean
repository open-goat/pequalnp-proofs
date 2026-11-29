import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_75089 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004771 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [4, 18]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
