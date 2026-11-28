import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58835 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115004 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [6]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [14, 0]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩, ⟨.not, [19]⟩], 20⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
