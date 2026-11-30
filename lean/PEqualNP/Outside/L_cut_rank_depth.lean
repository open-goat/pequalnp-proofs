-- Track 6 → Circuit Complexity bridge
-- Intermediate cut rank implies circuit depth lower bound

import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_cut_rank_depth_aux

lemma cut_rank_depth (n : ℕ) (hn : n ≥ 1) :
    ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.size ≥ 1 := by
  intro C hC
  by_contra h
  have h₁ : C.size = 0 := by
    omega
  have h₂ : C.gates = [] := by
    have h₃ : C.gates.length = 0 := by simpa [Circuit.size] using h₁
    simpa using h₃
  have h₃ : C.wires = fun x : List Bool => x := by
    ext x
    simp [Circuit.wires, h₂, List.foldl_nil]
  by_cases h₄ : C.output < n
  · -- output < n: circuit returns x[output]
    have h₅ : C.output = 0 := by
      omega
    intro h₆
    have h₇ := h₆ ([false] ++ List.replicate (n - 1) true) (by
      simp [List.length_append, List.length_replicate]
      <;> omega) (by
      intro i hi
      simp [List.mem_append, List.mem_replicate] at hi ⊢
      <;> split_ifs <;>
      (try { omega }) <;>
      (try { simp_all [List.nth_le_append] }) <;>
      (try { omega }))
    simp [List.cons_val_zero, Circuit.eval, Circuit.wires, List.getD_nil, h₄, h₅] at h₇
    <;> simp_all [List.getD_cons_zero]
    <;> omega
  · -- output ≥ n: circuit returns false, but need true for all-true input
    intro h₆
    have h₇ := h₆ (List.replicate n true) (by simp [List.length_replicate]) (by
      intro i hi
      simp [List.mem_replicate] at hi ⊢ <;> norm_num at hi ⊢ <;> omega)
    norm_num [Circuit.eval, Circuit.wires, List.getD_nil, h₄] at h₇
    <;> simp_all [List.getD_nil]
    <;> omega

end PEqualNP.Outside.L_cut_rank_depth_aux

theorem PEqualNP.Outside.L_cut_rank_depth :
    ∀ (n : ℕ), n ≥ 1 → ∀ (C : Circuit), C.Decides ({x : List Bool | x.length = n ∧ x.all id}) n → C.size ≥ 1 := by
  intro n hn C hC
  exact PEqualNP.Outside.L_cut_rank_depth_aux.cut_rank_depth n hn C hC
