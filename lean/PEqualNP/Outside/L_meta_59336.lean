import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59336 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666023 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.not, [8]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], 23⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
