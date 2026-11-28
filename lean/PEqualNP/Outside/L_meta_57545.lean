import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57545 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442813 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
