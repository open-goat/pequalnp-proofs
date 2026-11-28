import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59134 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313402 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [19, 17]⟩, ⟨.and, [20, 18]⟩], 21⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
