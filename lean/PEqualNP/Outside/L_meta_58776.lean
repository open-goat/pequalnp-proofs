import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58776 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910654 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩], 19⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
