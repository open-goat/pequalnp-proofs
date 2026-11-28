import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58150 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408636 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact ⟨Or.inl rfl, by decide⟩
      | exact ⟨Or.inr (Or.inl rfl), by decide⟩
      | exact ⟨Or.inr (Or.inr rfl), by decide⟩
  · decide +kernel
