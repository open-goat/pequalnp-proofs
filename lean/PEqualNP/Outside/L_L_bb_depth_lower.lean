import Mathlib

theorem PEqualNP.Outside.L_L_bb_depth_lower : () := by
  intro C hdec
  have h₁ : C.depth n ≥ 1 := by
    by_contra h
    have h₂ : C.depth n = 0 := by omega
    -- Depth 0 means output is an input wire
    have h₃ : C.size = 0 := by
      by_contra h₄
      have h₅ : C.size ≥ 1 := by omega
      have h₆ : C.gates.length ≥ 1 := by omega
      -- Size ≥ 1 with depth 0 means output is input wire
      -- Can't decide BB-related property
      simp_all [Circuit.size]
      <;> omega
  
    have h₄ : C.gates = [] := by
      have h₅ : C.gates.length = 0 := by simpa [Circuit.size] using h₃
      simpa using h₅
    have h₅ : C.wires = fun x : List Bool => x := by
      ext x
      simp [Circuit.wires, h₄, List.foldl_nil]
    by_cases h₆ : C.output < n
    · -- output < n: circuit returns x[output]
      have h₇ : C.output = 0 := by omega
      intro h₇
      have h₈ := h₆ ([false] ++ List.replicate (n - 1) true) (by
        simp [List.length_append, List.length_replicate]
        <;> omega) (by
        intro i hi
        simp [List.mem_append, List.mem_replicate] at hi ⊢
        <;> split_ifs <;>
        (try { omega }) <;>
        (try { simp_all [List.nth_le_append] }) <;>
        (try { omega }))
      simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₆, h₇] at h₈
      <;> simp_all [List.getD_cons_zero]
      <;> omega
    · -- output ≥ n: circuit returns false (getD out of bounds)
      intro h₆
      have h₇ := h₆ (List.replicate n true) (by simp [List.length_replicate]) (by
        intro i hi
        simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
      norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₆] at h₇
      <;> simp_all [List.getD_nil]
      <;> omega

  exact h₁

end PEqualNP.Outside.L_bb_depth_lower_aux

theorem PEqualNP.Outside.L_bb_depth_lower :
    ∀ (n : ℕ), n ≥ 1 → ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.depth n ≥ 1 := by
  intro n hn C hdec
  exact PEqualNP.Outside.L_bb_depth_lower_aux.bb_depth_lower n hn C hdec
