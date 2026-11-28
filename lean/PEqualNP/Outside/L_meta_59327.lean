import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59327 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375604 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [19, 17]⟩, ⟨.and, [20, 18]⟩], 21⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
