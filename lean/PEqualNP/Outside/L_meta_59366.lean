import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59366 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 20 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682678 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [14, 2]⟩, ⟨.and, [16, 13]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩], 25⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
