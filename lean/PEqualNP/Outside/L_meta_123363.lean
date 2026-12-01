import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123363 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [4, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide +kernel
