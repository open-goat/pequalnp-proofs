import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18544 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (volt : Fin n → Fin n → ZMod 3) (c : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = true → c v + volt u v ≠ c u) →
  let deg : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).card;
  let dP : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w + volt u w = c u + 1)).card;
  let dM : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w + volt u w = c u + 2)).card;
  let S1 : Fin n → ℤ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => u1 (c w + volt u w));
  let S2 : Fin n → ℤ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => u2 (c w + volt u w));
  let reDot : Fin n → ℤ := fun u => u1 (c u) * S1 u + 3 * u2 (c u) * S2 u;
  let imDot : Fin n → ℤ := fun u => u1 (c u) * S2 u - u2 (c u) * S1 u;
  (∀ u : Fin n,
    deg u = dP u + dM u ∧
    reDot u + 2 * (deg u : ℤ) = 0 ∧
    imDot u = 2 * ((dP u : ℤ) - (dM u : ℤ)) ∧
    reDot u * reDot u + 3 * imDot u * imDot u =
      4 * (deg u : ℤ) * (deg u : ℤ) + 12 * ((dP u : ℤ) - (dM u : ℤ)) * ((dP u : ℤ) - (dM u : ℤ)) ∧
    (deg u % 2 = 1 → imDot u ≠ 0 ∧ 4 ≤ imDot u * imDot u ∧ 12 ≤ 3 * imDot u * imDot u)) ∧
  ((∀ u : Fin n, deg u % 2 = 1) →
    12 * (n : ℤ) ≤ (Finset.univ : Finset (Fin n)).sum (fun u => 3 * imDot u * imDot u))) := by
  intro u1 u2 n adj volt c hc deg dP dM S1 S2 reDot imDot
  have pt1 : ∀ x y : ZMod 3, x ≠ y → u1 y * u1 x + 3 * u2 y * u2 x = -2 := by
    simp only [u1, u2]; decide
  have pt2 : ∀ x y : ZMod 3, x ≠ y → u1 y * u2 x - u2 y * u1 x =
      2 * ((if x = y + 1 then (1 : ℤ) else 0) - (if x = y + 2 then (1 : ℤ) else 0)) := by
    simp only [u1, u2]; decide
  have pt3 : ∀ x y : ZMod 3, x ≠ y → (¬ x = y + 1 ↔ x = y + 2) := by decide
  have key : ∀ u : Fin n, deg u = dP u + dM u ∧ reDot u = -2 * (deg u : ℤ) ∧
      imDot u = 2 * ((dP u : ℤ) - (dM u : ℤ)) := by
    intro u
    have hx : ∀ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true), c w + volt u w ≠ c u :=
      fun w hw => hc u w (Finset.mem_filter.mp hw).2
    have hdP : dP u = ((Finset.univ.filter (fun w : Fin n => adj u w = true)).filter
        (fun w => c w + volt u w = c u + 1)).card := by
      simp only [dP, Finset.filter_filter]
    have hdM : dM u = ((Finset.univ.filter (fun w : Fin n => adj u w = true)).filter
        (fun w => c w + volt u w = c u + 2)).card := by
      simp only [dM, Finset.filter_filter]
    have hdeg : deg u = (Finset.univ.filter (fun w : Fin n => adj u w = true)).card := rfl
    have h1 : deg u = dP u + dM u := by
      rw [hdeg, hdP, hdM, ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun w : Fin n => adj u w = true)) (fun w => c w + volt u w = c u + 1)]
      congr 2
      exact Finset.filter_congr (fun w hw => pt3 _ _ (hx w hw))
    have h2 : reDot u = -2 * (deg u : ℤ) := by
      have e : reDot u = ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
          (u1 (c u) * u1 (c w + volt u w) + 3 * u2 (c u) * u2 (c w + volt u w)) := by
        simp only [reDot, S1, S2, Finset.mul_sum, Finset.sum_add_distrib]
      rw [e, Finset.sum_congr rfl (fun w hw => pt1 _ _ (hx w hw)), Finset.sum_const, hdeg]
      simp [mul_comm]
    have h3 : imDot u = 2 * ((dP u : ℤ) - (dM u : ℤ)) := by
      have e : imDot u = ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
          (u1 (c u) * u2 (c w + volt u w) - u2 (c u) * u1 (c w + volt u w)) := by
        simp only [imDot, S1, S2, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [e, Finset.sum_congr rfl (fun w hw => pt2 _ _ (hx w hw)), ← Finset.mul_sum,
        Finset.sum_sub_distrib, hdP, hdM, Finset.sum_boole, Finset.sum_boole]
    exact ⟨h1, h2, h3⟩
  refine ⟨fun u => ?_, fun hodd => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key u
    refine ⟨h1, by rw [h2]; ring, h3, by rw [h2, h3]; ring, fun hd => ?_⟩
    have hk : (dP u : ℤ) - (dM u : ℤ) ≠ 0 := by
      intro h0
      have : dP u = dM u := by exact_mod_cast sub_eq_zero.mp h0
      rw [h1, this] at hd
      omega
    have hk2 : 1 ≤ ((dP u : ℤ) - (dM u : ℤ)) * ((dP u : ℤ) - (dM u : ℤ)) := by
      rcases lt_trichotomy ((dP u : ℤ) - (dM u : ℤ)) 0 with h | h | h
      · nlinarith
      · exact absurd h hk
      · nlinarith
    rw [h3]
    refine ⟨by intro h0; apply hk; linarith, by nlinarith, by nlinarith⟩
  · have hterm : ∀ u : Fin n, (12 : ℤ) ≤ 3 * imDot u * imDot u := by
      intro u
      obtain ⟨h1, h2, h3⟩ := key u
      have hd := hodd u
      have hk : (dP u : ℤ) - (dM u : ℤ) ≠ 0 := by
        intro h0
        have : dP u = dM u := by exact_mod_cast sub_eq_zero.mp h0
        rw [h1, this] at hd
        omega
      have hk2 : 1 ≤ ((dP u : ℤ) - (dM u : ℤ)) * ((dP u : ℤ) - (dM u : ℤ)) := by
        rcases lt_trichotomy ((dP u : ℤ) - (dM u : ℤ)) 0 with h | h | h
        · nlinarith
        · exact absurd h hk
        · nlinarith
      rw [h3]; nlinarith
    calc 12 * (n : ℤ) = ∑ _u : Fin n, (12 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ u : Fin n, 3 * imDot u * imDot u := Finset.sum_le_sum (fun u _ => hterm u)
