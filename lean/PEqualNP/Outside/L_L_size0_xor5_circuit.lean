import Mathlib

theorem PEqualNP.Outside.L_L_size0_xor5_circuit : () := by
  have h₁ : C.gates = [] := by
    have h₂ : C.gates.length = 0 := by simpa [Circuit.size] using hsize
    simpa using h₂
  have h₂ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₁, List.foldl_nil]
  by_cases h₃ : C.output < 5
  · -- output < 5: circuit returns x[output]
    have h₄ : C.output = 0 ∨ C.output = 1 ∨ C.output = 2 ∨ C.output = 3 ∨ C.output = 4 := by omega
    rcases h₄ with (rfl | rfl | rfl | rfl | rfl)
    · intro h₅
      have h₆ := h₅ [true, false, true, false, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [false, true, false, true, false] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₆
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₅
      have h₆ := h₅ [true, true, false, false, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₄
      have h₅ := h₄ [true, false, true, false, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
    · intro h₄
      have h₅ := h₄ [false, true, true, true, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ])
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₅
      <;> simp_all [List.getD_cons_zero, List.getD_cons_succ]
      <;> omega
  · -- output ≥ 5: circuit returns false (getD out of bounds)
    intro h₃
    have h₄ := h₃ [true, false, true, false, true] (by norm_num) (by simp [List.cons_val_zero, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ])
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h] at h₄
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_size0_eq2_circuit_aux

theorem PEqualNP.Outside.L_size0_xor5_circuit :
    ∀ (C : Circuit), C.size = 0 → ¬C.Decides ({x : List Bool | x.length = 5 ∧ (x.0 ≠ x.1) ∧ (x.1 ≠ x.2) ∧ (x.2 ≠ x.3) ∧ (x.3 ≠ x.4)}) 5 := by
  intro C hsize
  exact PEqualNP.Outside.L_size0_eq2_circuit_aux.size0_not_xor5 C hsize
