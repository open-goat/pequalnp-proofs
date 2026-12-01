import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123365 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 7]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [14, 12]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    fin_cases hg <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
  · decide
