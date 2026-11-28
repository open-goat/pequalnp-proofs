import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59019 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649918 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact ⟨Or.inl rfl, by decide⟩
      | exact ⟨Or.inr (Or.inl rfl), by decide⟩
      | exact ⟨Or.inr (Or.inr rfl), by decide⟩
  · decide +kernel
