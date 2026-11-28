import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58278 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682805 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 8]⟩,
      ⟨.and, [2, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [12]⟩,
      ⟨.and, [5, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.not, [15]⟩], 16⟩
  refine ⟨witness, ?_, ?_, ?_⟩
  · intro gate member
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [witness]
    decide
  · dsimp only [witness]
    decide +kernel
