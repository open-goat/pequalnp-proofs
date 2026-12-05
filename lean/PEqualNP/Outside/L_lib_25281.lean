import Mathlib
import PEqualNP.Defs
theorem aux25281_step :
  ∀ (n k : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Bool) (a : Fin (n + 1)) (j : Fin (k + 1)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ w, w ≠ a → adj a w = true) →
    (Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = j).card =
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true → c u ≠ c v).card := by
  intro n k adj a j hsym hirr hall
  symm
  apply Finset.card_bij (fun d _ => Fin.insertNth a j (fun u => j.succAbove (d u)))
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨?_, Fin.insertNth_apply_same _ _ _⟩
    intro x y hxy
    rcases Fin.eq_self_or_eq_succAbove a x with hx | ⟨u, hx⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove a y with hy | ⟨v, hy⟩
    · rw [hx, hy, hirr] at hxy
      exact absurd hxy (by decide)
    · rw [hx, hy, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact (Fin.succAbove_ne j (d v)).symm
    · rw [hx, hy, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact Fin.succAbove_ne j (d u)
    · rw [hx, hy] at hxy
      rw [hx, hy, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      intro h
      exact hd u v hxy (Fin.succAbove_right_injective h)
  · intro d1 _ d2 _ h
    funext u
    have := congrFun h (a.succAbove u)
    simp only [Fin.insertNth_apply_succAbove] at this
    exact Fin.succAbove_right_injective this
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hcp, hca⟩ := hc
    have hne : ∀ u, c (a.succAbove u) ≠ j := by
      intro u h
      have hadj : adj a (a.succAbove u) = true := hall _ (Fin.succAbove_ne a u)
      exact hcp a (a.succAbove u) hadj (hca.trans h.symm)
    choose d hd using fun u => Fin.exists_succAbove_eq (hne u)
    refine ⟨d, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv h
      have := hcp _ _ huv
      rw [← hd u, ← hd v, h] at this
      exact this rfl
    · funext x
      rcases Fin.eq_self_or_eq_succAbove a x with hx | ⟨u, hx⟩
      · rw [hx, Fin.insertNth_apply_same, hca]
      · rw [hx, Fin.insertNth_apply_succAbove, hd u]

theorem aux25281_hub :
  ∀ (n k : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Bool) (a : Fin (n + 1)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ w, w ≠ a → adj a w = true) →
    (Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) => ∀ u v, adj u v = true → c u ≠ c v).card =
    (k + 1) * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj (Fin.succAbove a u) (Fin.succAbove a v) = true → c u ≠ c v).card := by
  intro n k adj a hs hirr hall
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Fin (n + 1) → Fin (k + 1) => c a)
    (s := Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) => ∀ u v, adj u v = true → c u ≠ c v)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp only [Finset.filter_filter]
  rw [Finset.sum_congr rfl (fun j _ => aux25281_step n k adj a j hs hirr hall)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]


theorem PEqualNP.Outside.L_lib_25281 :
  ∀ n k : ℕ,
    (Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) =>
        (∀ u v : Fin (n + 1), u.val < n → v.val = (u.val + 1) % n → c u ≠ c v) ∧
        ∀ u : Fin (n + 1), u.val < n → c u ≠ c (Fin.last n)).card =
    (k + 1) * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card := by
  intro n k
  rcases (show n = 1 ∨ n ≠ 1 by omega) with rfl | hn1
  · have e1 : ∀ c : Fin 1 → Fin k, ¬ (∀ u v : Fin 1, v.val = (u.val + 1) % 1 → c u ≠ c v) :=
      fun c h => h 0 0 (by simp) rfl
    have e2 : ∀ c : Fin (1 + 1) → Fin (k + 1), ¬ ((∀ u v : Fin (1 + 1), u.val < 1 → v.val = (u.val + 1) % 1 → c u ≠ c v) ∧
        ∀ u : Fin (1 + 1), u.val < 1 → c u ≠ c (Fin.last 1)) :=
      fun c h => h.1 0 0 (by simp) (by simp) rfl
    simp only [e1, e2, Finset.filter_false, Finset.card_empty, Nat.mul_zero]
  · have modfact : ∀ x : ℕ, x < n → (x + 1) % n ≠ x := by
      intro x hx
      rcases Nat.lt_or_ge (x + 1) n with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · have e : x + 1 = n := by omega
        rw [e, Nat.mod_self]; omega
    obtain ⟨adj, hadj⟩ : ∃ adj : Fin (n + 1) → Fin (n + 1) → Bool, ∀ u v, adj u v = true ↔
        (u ≠ v ∧ ((u.val < n ∧ v.val < n ∧ (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) ∨ u.val = n ∨ v.val = n)) :=
      ⟨fun u v => decide (u ≠ v ∧ ((u.val < n ∧ v.val < n ∧ (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) ∨
        u.val = n ∨ v.val = n)), fun u v => by simp⟩
    have hs : ∀ u v, adj u v = adj v u := by
      intro u v
      apply Bool.eq_iff_iff.mpr
      rw [hadj, hadj]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Ne.symm h1, by tauto⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Ne.symm h1, by tauto⟩
    have hirr : ∀ u, adj u u = false := by
      intro u
      cases h : adj u u
      · rfl
      · exact absurd rfl ((hadj u u).1 h).1
    have hall : ∀ w, w ≠ Fin.last n → adj (Fin.last n) w = true :=
      fun w hw => (hadj _ _).2 ⟨Ne.symm hw, Or.inr (Or.inl (Fin.val_last n))⟩
    have eL : (Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) =>
        (∀ u v : Fin (n + 1), u.val < n → v.val = (u.val + 1) % n → c u ≠ c v) ∧
        ∀ u : Fin (n + 1), u.val < n → c u ≠ c (Fin.last n)) =
        (Finset.univ.filter fun c : Fin (n + 1) → Fin (k + 1) => ∀ u v, adj u v = true → c u ≠ c v) := by
      apply Finset.filter_congr
      intro c _
      constructor
      · rintro ⟨W1, W2⟩ u v huv
        obtain ⟨hne, h⟩ := (hadj u v).1 huv
        rcases h with ⟨hu, hv, h | h⟩ | h | h
        · exact W1 u v hu h
        · exact fun e => W1 v u hv h e.symm
        · have hul : u = Fin.last n := Fin.ext (by rw [Fin.val_last]; exact h)
          have hvl : v.val < n := by
            have h1 := v.isLt
            have h2 : v.val ≠ n := fun e => hne (hul.trans (Fin.ext (by rw [Fin.val_last]; exact e.symm)))
            omega
          rw [hul]
          exact fun e => W2 v hvl e.symm
        · have hvl' : v = Fin.last n := Fin.ext (by rw [Fin.val_last]; exact h)
          have hul : u.val < n := by
            have h1 := u.isLt
            have h2 : u.val ≠ n := fun e => hne ((Fin.ext (by rw [Fin.val_last]; exact e)).trans hvl'.symm)
            omega
          rw [hvl']
          exact W2 u hul
      · intro P
        refine ⟨fun u v hu huv => P u v ((hadj u v).2 ⟨fun e => ?_, Or.inl ⟨hu, ?_, Or.inl huv⟩⟩),
          fun u hu => P u (Fin.last n) ((hadj _ _).2 ⟨fun e => ?_, Or.inr (Or.inr (Fin.val_last n))⟩)⟩
        · rw [← e] at huv
          exact modfact u.val hu huv.symm
        · rw [huv]
          exact Nat.mod_lt _ (by omega)
        · rw [e, Fin.val_last] at hu
          omega
    have eR : (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v) =
        (Finset.univ.filter fun c : Fin n → Fin k =>
          ∀ u v, adj (Fin.succAbove (Fin.last n) u) (Fin.succAbove (Fin.last n) v) = true → c u ≠ c v) := by
      apply Finset.filter_congr
      intro c _
      simp only [Fin.succAbove_last, hadj, ne_eq, Fin.ext_iff, Fin.coe_castSucc]
      constructor
      · intro R u v ⟨hne, h⟩
        rcases h with ⟨_, _, h | h⟩ | h | h
        · exact R u v h
        · exact fun e => R v u h e.symm
        · exact absurd h (by have := u.isLt; omega)
        · exact absurd h (by have := v.isLt; omega)
      · intro P u v huv
        apply P u v
        refine ⟨?_, Or.inl ⟨u.isLt, v.isLt, Or.inl huv⟩⟩
        rw [huv]
        exact (modfact u.val u.isLt).symm
    rw [eL, eR]
    exact aux25281_hub n k adj (Fin.last n) hs hirr hall
