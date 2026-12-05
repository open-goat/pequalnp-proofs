import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24708 :
  ∀ (n m u v : ℕ),
    PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u ∧
    PEqualNP.UniformTemplate.adj m u u = false ∧
    (u < n → v < n → PEqualNP.UniformTemplate.adj (m % 2 ^ (n * (n - 1) / 2)) u v = PEqualNP.UniformTemplate.adj m u v) := by
  intro n m u v
  have hsym : ∀ u v, PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
    intro u v
    simp only [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx]
    rw [min_comm, max_comm, bne_comm]
  refine ⟨hsym u v, by simp [PEqualNP.UniformTemplate.adj], ?_⟩
  intro hu hv
  by_cases huv : u = v
  · subst huv
    simp [PEqualNP.UniformTemplate.adj]
  · have hlh : min u v < max u v := min_lt_max.mpr huv
    have hhn : max u v < n := max_lt hu hv
    have hbound : PEqualNP.UniformTemplate.pairIdx u v < n * (n - 1) / 2 := by
      simp only [PEqualNP.UniformTemplate.pairIdx]
      generalize hl : min u v = l at hlh ⊢
      generalize hh : max u v = h at hlh hhn ⊢
      obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      have e1 : (k + 1) * (k + 1 - 1) / 2 + (k + 1) = (k + 2) * (k + 1) / 2 := by
        have e0 : (k + 2) * (k + 1) = (k + 1) * (k + 1 - 1) + (k + 1) * 2 := by
          simp only [Nat.add_sub_cancel]
          ring
        rw [e0, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
      have e2 : (k + 2) * (k + 1) / 2 ≤ n * (n - 1) / 2 := by
        apply Nat.div_le_div_right
        apply Nat.mul_le_mul <;> omega
      omega
    simp [PEqualNP.UniformTemplate.adj, Nat.testBit_mod_two_pow, hbound]
