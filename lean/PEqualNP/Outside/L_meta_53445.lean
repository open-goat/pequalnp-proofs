import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53445 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (800557 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
