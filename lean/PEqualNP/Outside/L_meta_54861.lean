import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54861 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (16913 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [8, 14]⟩], 15⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
