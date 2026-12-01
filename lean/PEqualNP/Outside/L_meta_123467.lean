import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123467 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 6 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 5]⟩], 15⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    fin_cases hg <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
  · decide
