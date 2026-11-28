import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59116 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181296 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [14, 0]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩, ⟨.or, [19, 13]⟩, ⟨.not, [20]⟩], 21⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
