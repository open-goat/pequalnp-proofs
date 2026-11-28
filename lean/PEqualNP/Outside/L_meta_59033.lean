import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59033 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682679 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [12, 1]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩, ⟨.not, [19]⟩], 20⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
