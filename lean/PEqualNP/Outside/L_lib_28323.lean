import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28323_aux

def graph : List (List ℕ) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 7], [7, 18], [8, 19], [9, 20], [21, 22],
   [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [7, 8], [8, 9],
   [9, 10], [0, 10, 22], [0, 10], [0, 1]]

def toRingOk : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u => (graph.getD u []).all fun v => if v < 11 then true else toRingOk fuel v

def nextRingOk (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u => (graph.getD u []).all fun v =>
      if v < 11 then (v == (x + 1) % 11) || (v == (x + 2) % 11) else nextRingOk x fuel v

theorem h12 : toRingOk 1 12 = true := by decide
theorem h21 : toRingOk 2 21 = true := by decide
theorem hnext : (List.range 11).all (fun x => nextRingOk x 3 x) = true := by decide

theorem toRingOk_sound (p : ℕ → ℕ) (hstep : ∀ i, p (i + 1) ∈ graph.getD (p i) []) :
    ∀ fuel s, toRingOk fuel (p s) = true → ∃ j, p j < 11
  | 0, _, h => by simp [toRingOk] at h
  | fuel + 1, s, h => by
    simp only [toRingOk, List.all_eq_true] at h
    have hv := h (p (s + 1)) (hstep s)
    split_ifs at hv with hlt
    · exact ⟨s + 1, hlt⟩
    · exact toRingOk_sound p hstep fuel (s + 1) hv

theorem nextRingOk_sound (x : ℕ) (p : ℕ → ℕ) (hstep : ∀ i, p (i + 1) ∈ graph.getD (p i) []) :
    ∀ fuel s, nextRingOk x fuel (p s) = true →
      ∃ j, p j = (x + 1) % 11 ∨ p j = (x + 2) % 11
  | 0, _, h => by simp [nextRingOk] at h
  | fuel + 1, s, h => by
    simp only [nextRingOk, List.all_eq_true] at h
    have hv := h (p (s + 1)) (hstep s)
    split_ifs at hv with hlt
    · simp only [Bool.or_eq_true, beq_iff_eq] at hv
      exact ⟨s + 1, hv⟩
    · exact nextRingOk_sound x p hstep fuel (s + 1) hv

theorem build_seq (p : ℕ → ℕ) (hstep : ∀ i, p (i + 1) ∈ graph.getD (p i) [])
    (i₀ : ℕ) (hlt : p i₀ < 11) :
    ∀ m : ℕ, ∃ (idx d : ℕ → ℕ), d 0 = 0 ∧
      (∀ k < m, d k < d (k + 1) ∧ d (k + 1) ≤ d k + 2) ∧
      (∀ k ≤ m, p (idx k) = (p i₀ + d k) % 11)
  | 0 => ⟨fun _ => i₀, fun _ => 0, rfl, fun k hk => by omega, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp [Nat.mod_eq_of_lt hlt]⟩
  | m + 1 => by
    obtain ⟨idx, d, hd0, hmono, hval⟩ := build_seq p hstep i₀ hlt m
    have hcur_lt : p (idx m) < 11 := by rw [hval m (le_refl m)]; exact Nat.mod_lt _ (by omega)
    have hnx : nextRingOk (p (idx m)) 3 (p (idx m)) = true := by
      have := List.all_eq_true.mp hnext (p (idx m)) (List.mem_range.mpr hcur_lt)
      exact this
    obtain ⟨j, hj⟩ := nextRingOk_sound (p (idx m)) p hstep 3 (idx m) hnx
    rw [hval m (le_refl m)] at hj
    rcases hj with hj | hj
    · refine ⟨fun k => if k ≤ m then idx k else j, fun k => if k ≤ m then d k else d m + 1,
        by simp [hd0], fun k hk => ?_, fun k hk => ?_⟩
      · by_cases hkm : k < m
        · have h1 : k ≤ m := by omega
          have h2 : k + 1 ≤ m := by omega
          simp [h1, h2, hmono k hkm]
        · have hkm_eq : k = m := by omega
          subst hkm_eq
          simp
      · by_cases hkm : k ≤ m
        · simp [hkm, hval k hkm]
        · simp [hkm, hj, Nat.add_assoc]
    · refine ⟨fun k => if k ≤ m then idx k else j, fun k => if k ≤ m then d k else d m + 2,
        by simp [hd0], fun k hk => ?_, fun k hk => ?_⟩
      · by_cases hkm : k < m
        · have h1 : k ≤ m := by omega
          have h2 : k + 1 ≤ m := by omega
          simp [h1, h2, hmono k hkm]
        · have hkm_eq : k = m := by omega
          subst hkm_eq
          simp
      · by_cases hkm : k ≤ m
        · simp [hkm, hval k hkm]
        · simp [hkm, hj, Nat.add_assoc]

theorem mod11_inj (a₀ : ℕ) (d : ℕ → ℕ) (hd0 : d 0 = 0)
    (hmono : ∀ k < 5, d k < d (k + 1) ∧ d (k + 1) ≤ d k + 2) :
    Set.InjOn (fun k => (a₀ + d k) % 11) (Finset.range 6) := by
  have hle2 : ∀ k ≤ 5, d k ≤ 2 * k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have := hmono k (by omega)
      have := ih (by omega)
      omega
  have hlt : ∀ u v, u < v → v ≤ 5 → d u < d v := by
    intro u v huv hv
    induction v with
    | zero => omega
    | succ v ih =>
      have := hmono v (by omega)
      by_cases huv_eq : u = v
      · subst huv_eq; omega
      · exact Nat.lt_trans (ih (by omega) (by omega)) this.1
  have aux : ∀ x y, x < 6 → y < 6 → x ≤ y → (a₀ + d x) % 11 = (a₀ + d y) % 11 → x = y := by
    intro x y hx hy hle hxy
    by_cases heq : x = y
    · exact heq
    · have hduv : d x < d y := hlt x y (Nat.lt_of_le_of_ne hle heq) (by omega)
      have hdy : d y ≤ 10 := Nat.le_trans (hle2 y (by omega)) (by omega)
      have hr : (a₀ + d y) % 11 = ((a₀ + d x) % 11 + (d y - d x)) % 11 := by
        have : a₀ + d y = (a₀ + d x) + (d y - d x) := by omega
        rw [this, Nat.add_mod, Nat.mod_eq_of_lt (by omega : d y - d x < 11)]
      rw [← hxy] at hr
      have hb := Nat.mod_lt (a₀ + d x) (by omega : 0 < 11)
      have hdiff : d y - d x < 11 := by omega
      omega
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  dsimp only at hxy
  rcases Nat.le_total x y with hle | hle
  · exact aux x y hx hy hle hxy
  · exact (aux y x hy hx hle hxy.symm).symm

theorem main_proof : ¬ (∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 21 ∧
      (∀ i : ℕ, (p (i + 1) ∈ graph.getD (p i) [] ∧ q (i + 1) ∈ graph.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hpstep : ∀ i, p (i + 1) ∈ graph.getD (p i) [] := fun i => (hstep i).1
  have hqstep : ∀ i, q (i + 1) ∈ graph.getD (q i) [] := fun i => (hstep i).2
  obtain ⟨i₀, hi₀⟩ := toRingOk_sound p hpstep 1 0 (by simpa [hp0] using h12)
  obtain ⟨j₀, hj₀⟩ := toRingOk_sound q hqstep 2 0 (by simpa [hq0] using h21)
  obtain ⟨idx₁, d₁, hd₁0, hd₁m, hpval⟩ := build_seq p hpstep i₀ hi₀ 5
  obtain ⟨idx₂, d₂, hd₂0, hd₂m, hqval⟩ := build_seq q hqstep j₀ hj₀ 5
  let S₁ := (Finset.range 6).image (fun k => (p i₀ + d₁ k) % 11)
  let S₂ := (Finset.range 6).image (fun k => (q j₀ + d₂ k) % 11)
  have hc1 : S₁.card = 6 := by
    rw [Finset.card_image_of_injOn (mod11_inj (p i₀) d₁ hd₁0 hd₁m), Finset.card_range]
  have hc2 : S₂.card = 6 := by
    rw [Finset.card_image_of_injOn (mod11_inj (q j₀) d₂ hd₂0 hd₂m), Finset.card_range]
  have hsub : S₁ ∪ S₂ ⊆ Finset.range 11 := by
    intro v hv
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hv ⊢
    rcases hv with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> exact Nat.mod_lt _ (by omega)
  have hnotdisj : ¬ Disjoint S₁ S₂ := by
    intro hd
    have hu := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hc1, hc2, Finset.card_range] at hu
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨v, hv1, hv2⟩
  simp only [S₁, S₂, Finset.mem_image, Finset.mem_range] at hv1 hv2
  rcases hv1 with ⟨k₁, hk₁, rfl⟩
  rcases hv2 with ⟨k₂, hk₂, hveq⟩
  have heq : p (idx₁ k₁) = q (idx₂ k₂) := by
    rw [hpval k₁ (by omega), hqval k₂ (by omega), hveq]
  exact hdisj (idx₁ k₁) (idx₂ k₂) heq

end PEqualNP.Outside.L_lib_28323_aux

theorem PEqualNP.Outside.L_lib_28323 : (
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 7], [7, 18], [8, 19], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 22], [0, 10], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 21 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  exact PEqualNP.Outside.L_lib_28323_aux.main_proof
