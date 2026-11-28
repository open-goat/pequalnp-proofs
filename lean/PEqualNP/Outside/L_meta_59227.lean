import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59227 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (276990910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [4]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [14, 4]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
