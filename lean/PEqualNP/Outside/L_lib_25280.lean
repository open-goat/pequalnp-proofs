import Mathlib
import PEqualNP.Defs
theorem aux25280_step :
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

theorem aux25280_tree :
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
    rw [key, aux25280_step, ih]
    ring

theorem aux25280_path :
  ∀ n k : ℕ,
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v).card = k * (k - 1) ^ n := by
  intro n k
  have h := aux25280_tree n k (fun w => w - 1) (fun w hw => Nat.sub_lt hw Nat.one_pos)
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


theorem PEqualNP.Outside.L_lib_25280 :
  ∀ n k : ℕ, 1 ≤ n →
    (((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card : ℕ) : ℤ) =
    ((k : ℤ) - 1) ^ n + (-1) ^ n * ((k : ℤ) - 1) := by
  intro n k hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e : (Finset.univ.filter fun c : Fin n → Fin 0 => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun c _ _ => (c ⟨0, hn⟩).elim0)
    rw [e, Finset.card_empty]
    push_cast
    ring
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have L1 : ∀ m, 1 ≤ m →
      (Finset.univ.filter fun c : Fin (m + 1) → Fin (j + 1) =>
        ∀ u v : Fin (m + 1), v.val = (u.val + 1) % (m + 1) → c u ≠ c v).card +
      (Finset.univ.filter fun c : Fin m → Fin (j + 1) => ∀ u v : Fin m, v.val = (u.val + 1) % m → c u ≠ c v).card =
      (j + 1) * j ^ m := by
    intro m hm
    have hP := aux25280_path m (j + 1)
    rw [Nat.add_sub_cancel] at hP
    rw [← hP, ← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun c : Fin (m + 1) → Fin (j + 1) =>
        ∀ u v : Fin (m + 1), u.val + 1 = v.val → c u ≠ c v)
      (fun c : Fin (m + 1) → Fin (j + 1) => c (Fin.last m) ≠ c 0)]
    have e0 : (Fin.castSucc (⟨0, hm⟩ : Fin m) : Fin (m + 1)) = 0 := Fin.ext (by simp)
    congr 1
    · congr 1
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro c _
      constructor
      · intro H
        refine ⟨fun u v huv => H u v ?_, fun e => H (Fin.last m) 0 (by simp) e⟩
        rw [Nat.mod_eq_of_lt (by have := v.isLt; omega)]
        exact huv.symm
      · rintro ⟨H1, H2⟩ u v huv
        by_cases hu : u.val < m
        · rw [Nat.mod_eq_of_lt (show u.val + 1 < m + 1 by omega)] at huv
          exact H1 u v huv.symm
        · have hu' : u = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := u.isLt; omega)
          have hv' : v = 0 := Fin.ext (by simp [huv, hu'])
          rw [hu', hv']
          exact H2
    · symm
      rw [Finset.filter_filter]
      apply Finset.card_bij (fun c _ => fun u : Fin m => c (Fin.castSucc u))
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hc ⊢
        obtain ⟨H1, H2⟩ := hc
        intro u v huv
        by_cases hu : u.val + 1 < m
        · rw [Nat.mod_eq_of_lt hu] at huv
          exact H1 (Fin.castSucc u) (Fin.castSucc v) (by simp [huv])
        · have hu2 : u.val + 1 = m := by have := u.isLt; omega
          rw [hu2, Nat.mod_self] at huv
          have hv0 : (Fin.castSucc v : Fin (m + 1)) = 0 := Fin.ext (by simp [huv])
          rw [hv0, ← H2]
          exact H1 (Fin.castSucc u) (Fin.last m) (by simp [hu2])
      · intro c1 hc1 c2 hc2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hc1 hc2
        funext x
        induction x using Fin.lastCases with
        | last =>
          rw [hc1.2, hc2.2, ← e0]
          exact congrFun h ⟨0, hm⟩
        | cast i => exact congrFun h i
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        refine ⟨Fin.snoc (α := fun _ => Fin (j + 1)) d (d ⟨0, hm⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
          refine ⟨fun u v huv => ?_, ?_⟩
          · by_cases hv : v.val < m
            · have hu : u.val < m := by omega
              have eu : u = Fin.castSucc ⟨u.val, hu⟩ := Fin.ext rfl
              have ev : v = Fin.castSucc ⟨v.val, hv⟩ := Fin.ext rfl
              rw [eu, ev, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hd ⟨u.val, hu⟩ ⟨v.val, hv⟩
                (by show v.val = (u.val + 1) % m; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            · have hvm : v.val = m := by have := v.isLt; omega
              have hu : u.val < m := by omega
              have eu : u = Fin.castSucc ⟨u.val, hu⟩ := Fin.ext rfl
              have ev : v = Fin.last m := Fin.ext (by rw [Fin.val_last]; exact hvm)
              rw [eu, ev, Fin.snoc_castSucc, Fin.snoc_last]
              exact hd ⟨u.val, hu⟩ ⟨0, hm⟩
                (by show 0 = (u.val + 1) % m; rw [show u.val + 1 = m by omega, Nat.mod_self])
          · rw [Fin.snoc_last, ← e0, Fin.snoc_castSucc]
        · funext u
          simp only [Fin.snoc_castSucc]
  induction n with
  | zero => exact absurd hn (by norm_num)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have e : (Finset.univ.filter fun c : Fin (0 + 1) → Fin (j + 1) =>
          ∀ u v : Fin (0 + 1), v.val = (u.val + 1) % (0 + 1) → c u ≠ c v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun c _ h => h 0 0 (by simp) rfl)
      rw [e, Finset.card_empty]
      push_cast
      ring
    · have h1 := L1 m hm
      have h2 := ih hm
      have h1z : (((Finset.univ.filter fun c : Fin (m + 1) → Fin (j + 1) =>
            ∀ u v : Fin (m + 1), v.val = (u.val + 1) % (m + 1) → c u ≠ c v).card : ℕ) : ℤ) +
          (((Finset.univ.filter fun c : Fin m → Fin (j + 1) =>
            ∀ u v : Fin m, v.val = (u.val + 1) % m → c u ≠ c v).card : ℕ) : ℤ) =
          ((j : ℤ) + 1) * (j : ℤ) ^ m := by
        exact_mod_cast h1
      push_cast at h2 ⊢
      linear_combination h1z - h2
