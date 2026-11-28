import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55159 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198067 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 3]⟩,
      ⟨.and, [1, 5]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.and, [2, 4]⟩,
      ⟨.or, [4, 5]⟩,
      ⟨.or, [0, 10]⟩,
      ⟨.or, [7, 9]⟩,
      ⟨.and, [8, 11]⟩,
      ⟨.not, [13]⟩,
      ⟨.and, [6, 14]⟩,
      ⟨.or, [12, 15]⟩], 16⟩
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
