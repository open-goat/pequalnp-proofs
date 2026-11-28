import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55401 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4294563 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [15, 13]⟩], 16⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
