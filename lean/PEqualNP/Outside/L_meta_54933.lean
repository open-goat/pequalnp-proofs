import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54933 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50860 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [7, 14]⟩], 15⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
