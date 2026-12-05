import Mathlib
import PEqualNP.Defs
theorem aux25274_step :
  ∀ (n k : ℕ) (S : Finset (Fin n → Fin k)) (j : Fin n),
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
        (fun u : Fin n => c (Fin.castSucc u)) ∈ S ∧ c (Fin.last n) ≠ c (Fin.castSucc j)).card =
    (k - 1) * S.card := by
  intro n k S j
  have key : (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
      (fun u : Fin n => c (Fin.castSucc u)) ∈ S ∧ c (Fin.last n) ≠ c (Fin.castSucc j)).card =
      (S.sigma fun s => Finset.univ.filter fun x : Fin k => x ≠ s j).card := by
    apply Finset.card_bij (fun c _ => (⟨fun u => c (Fin.castSucc u), c (Fin.last n)⟩ :
      Σ _ : Fin n → Fin k, Fin k))
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
    · intro c1 _ c2 _ h
      simp only [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      have h2' : c1 (Fin.last n) = c2 (Fin.last n) := by simpa using h2
      funext i
      induction i using Fin.lastCases with
      | last => exact h2'
      | cast i => exact congrFun h1 i
    · rintro ⟨s, x⟩ hsx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hsx
      refine ⟨Fin.snoc (α := fun _ => Fin k) s x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc, Fin.snoc_last]
        exact hsx
      · simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [key, Finset.card_sigma]
  have hc : ∀ s : Fin n → Fin k, (Finset.univ.filter fun x : Fin k => x ≠ s j).card = k - 1 := by
    intro s
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun s _ => hc s), Finset.sum_const, smul_eq_mul, mul_comm]

theorem aux25274_tree :
  ∀ (n k : ℕ) (p : ℕ → ℕ), (∀ w, 0 < w → p w < w) →
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
        ∀ u w : Fin (n + 1), 0 < w.val → u.val = p w.val → c u ≠ c w).card = k * (k - 1) ^ n := by
  intro n k p hp
  induction n with
  | zero =>
    rw [Finset.filter_true_of_mem (fun c _ u w hw => absurd hw (by have := w.isLt; omega))]
    simp
  | succ n ih =>
    have hj : p (n + 1) < n + 1 := hp (n + 1) (by omega)
    have key : (Finset.univ.filter fun c : Fin (n + 1 + 1) → Fin k =>
        ∀ u w : Fin (n + 1 + 1), 0 < w.val → u.val = p w.val → c u ≠ c w) =
      (Finset.univ.filter fun c : Fin (n + 1 + 1) → Fin k =>
        (fun u : Fin (n + 1) => c (Fin.castSucc u)) ∈ (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
          ∀ u w : Fin (n + 1), 0 < w.val → u.val = p w.val → c u ≠ c w) ∧
        c (Fin.last (n + 1)) ≠ c (Fin.castSucc ⟨p (n + 1), hj⟩)) := by
      apply Finset.filter_congr
      intro c _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro H
        refine ⟨fun u w hw hu => H (Fin.castSucc u) (Fin.castSucc w) hw hu, ?_⟩
        intro e
        exact H (Fin.castSucc ⟨p (n + 1), hj⟩) (Fin.last (n + 1)) (by simp) (by simp) e.symm
      · rintro ⟨H1, H2⟩ u w hw hu
        by_cases hwl : w.val < n + 1
        · have hul : u.val < n + 1 := by have := hp w.val hw; omega
          have e1 : u = Fin.castSucc ⟨u.val, hul⟩ := Fin.ext rfl
          have e2 : w = Fin.castSucc ⟨w.val, hwl⟩ := Fin.ext rfl
          rw [e1, e2]
          exact H1 ⟨u.val, hul⟩ ⟨w.val, hwl⟩ hw hu
        · have e2 : w = Fin.last (n + 1) := Fin.ext (by rw [Fin.val_last]; have := w.isLt; omega)
          have e1 : u = Fin.castSucc ⟨p (n + 1), hj⟩ := Fin.ext (by rw [Fin.coe_castSucc, hu, e2, Fin.val_last])
          rw [e1, e2]
          exact fun e => H2 e.symm
    rw [key, aux25274_step, ih]
    ring


theorem PEqualNP.Outside.L_lib_25274 :
  ∀ n k : ℕ,
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v).card = k * (k - 1) ^ n := by
  intro n k
  have h := aux25274_tree n k (fun w => w - 1) (fun w hw => Nat.sub_lt hw Nat.one_pos)
  have e : (Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v) =
      (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
        ∀ u w : Fin (n + 1), 0 < w.val → u.val = (fun w => w - 1) w.val → c u ≠ c w) := by
    apply Finset.filter_congr
    intro c _
    constructor
    · intro H u w hw hu
      try dsimp only at hu
      exact H u w (by omega)
    · intro H u v huv
      exact H u v (by omega) (by (try dsimp only); omega)
  rw [e]
  exact h
