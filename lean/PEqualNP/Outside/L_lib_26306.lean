import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26306

private theorem sameThird : ∀ a b x y : Fin 3,
    a ≠ b → a ≠ x → b ≠ x → a ≠ y → b ≠ y → x = y := by
  decide +kernel

end PEqualNP.Outside.L_lib_26306

theorem PEqualNP.Outside.L_lib_26306 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 6), (0, 8), (1, 6), (1, 8), (2, 3), (2, 8), (2, 9), (3, 7), (3, 8), (4, 5), (4, 7), (4, 9), (5, 7), (5, 9), (6, 7)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨c, h⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true] at h
  obtain ⟨h01, h06, h08, h16, h18, h23, h28, h29, h37, h38, h45, h47, h49,
    h57, h59, h67⟩ := h
  have h68 := L_lib_26306.sameThird (c 0) (c 1) (c 6) (c 8) h01 h06 h16 h08 h18
  have h79 := L_lib_26306.sameThird (c 4) (c 5) (c 7) (c 9) h45 h47 h57 h49 h59
  have h87 := L_lib_26306.sameThird (c 2) (c 3) (c 8) (c 7) h23 h28 h38
    (h79 ▸ h29) h37
  exact h67 (h68.trans h87)
