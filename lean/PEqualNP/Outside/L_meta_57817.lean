import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57817 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114615 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [17, 16]⟩], 18⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
