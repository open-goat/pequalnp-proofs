import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59365 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 20 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551862 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [3]⟩, ⟨.not, [8]⟩, ⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [22, 19]⟩, ⟨.and, [23, 20]⟩, ⟨.and, [24, 21]⟩], 25⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
