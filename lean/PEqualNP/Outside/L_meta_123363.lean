import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123363 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 8 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [13, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    fin_cases hg <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
  · decide
