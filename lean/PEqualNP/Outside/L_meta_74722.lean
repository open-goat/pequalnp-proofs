import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74722 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958447 (5 * i.val + j.val)) C) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 9]⟩,
      ⟨.or, [5, 8]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.and, [1, 12]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.and, [4, 14]⟩,
      ⟨.or, [10, 15]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.and, [11, 17]⟩,
      ⟨.or, [16, 18]⟩,
      ⟨.or, [13, 19]⟩,
      ⟨.not, [20]⟩], 21⟩
  refine ⟨witness, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
