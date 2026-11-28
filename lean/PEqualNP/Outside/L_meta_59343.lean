import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59343 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682942 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], 23⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
