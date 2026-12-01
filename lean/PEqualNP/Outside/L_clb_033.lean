import Mathlib

open Polynomial

theorem PEqualNP.Outside.L_clb_033 :
    ∀ m k : ℕ, 1 ≤ k → ∃ F : Polynomial ℤ, F.natDegree ≤ 2 * k - 1 ∧ ∀ x : ℤ, ((m : ℤ) ∣ x → (m : ℤ) ^ k ∣ F.eval x) ∧ ((m : ℤ) ∣ x - 1 → (m : ℤ) ^ k ∣ F.eval x - 1) := by
  intro m k hk
  have hc : IsCoprime (X : Polynomial ℤ) (X - 1) := by
    refine ⟨1, -1, ?_⟩
    ring
  have hc' : IsCoprime ((X : Polynomial ℤ) ^ k) ((X - 1) ^ k) := hc.pow_left.pow_right
  obtain ⟨a, b, hab⟩ := hc'
  let q : Polynomial ℤ := X ^ k * (X - 1) ^ k
  let p : Polynomial ℤ := a * X ^ k
  let F : Polynomial ℤ := p %ₘ q
  have hq : q.Monic := (monic_X.pow k).mul ((monic_X_sub_C (1 : ℤ)).pow k)
  have hqd : q.natDegree = 2 * k := by
    change (X ^ k * (X - C (1 : ℤ)) ^ k).natDegree = 2 * k
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero (1 : ℤ)))]
    rw [natDegree_pow, natDegree_pow, natDegree_X, natDegree_X_sub_C]
    omega
  have hq1 : q ≠ 1 := by
    intro h
    have := hqd
    rw [h] at this
    simp at this
    omega
  have hdeg := natDegree_modByMonic_lt p hq hq1
  have hd : q ∣ F - p := dvd_modByMonic_sub p q
  have hx : (X : Polynomial ℤ) ^ k ∣ F := by
    have h₁ : (X : Polynomial ℤ) ^ k ∣ F - p := dvd_trans (dvd_mul_right _ _) hd
    have h₂ : (X : Polynomial ℤ) ^ k ∣ p := dvd_mul_left _ _
    convert dvd_add h₁ h₂ using 1 <;> ring
  have hy : (X - 1 : Polynomial ℤ) ^ k ∣ F - 1 := by
    have h₁ : (X - 1 : Polynomial ℤ) ^ k ∣ F - p := dvd_trans (dvd_mul_left _ _) hd
    have h₂ : (X - 1 : Polynomial ℤ) ^ k ∣ p - 1 := by
      use -b
      dsimp [p]
      linear_combination hab
    convert dvd_add h₁ h₂ using 1 <;> ring
  refine ⟨F, ?_, ?_⟩
  · change (p %ₘ q).natDegree ≤ 2 * k - 1
    omega
  intro x
  constructor
  · intro h
    have he := (evalRingHom x).map_dvd hx
    change eval x (X ^ k) ∣ eval x F at he
    simp only [eval_pow, eval_X] at he
    exact dvd_trans (pow_dvd_pow_of_dvd h k) he
  · intro h
    have he := (evalRingHom x).map_dvd hy
    change eval x ((X - 1) ^ k) ∣ eval x (F - 1) at he
    simp only [eval_pow, eval_sub, eval_X, eval_one] at he
    exact dvd_trans (pow_dvd_pow_of_dvd h k) he
