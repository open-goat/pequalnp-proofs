import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57464 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344251 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [2]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
