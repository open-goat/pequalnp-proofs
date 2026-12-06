import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26071 : ∀ (Cl : List (List ℕ)),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let row : (ℕ → ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := fun w y c =>
    ∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)
  ((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ↔
   (∃ S : Finset ℕ, S ⊆ Finset.range m ∧ S.Nonempty ∧
      ∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c : ℕ, c ∈ S → ∀ p : ℕ, p < len c → 0 < w c p) →
        (∀ c : ℕ, c ∈ S → row w y c = 0) → ∀ c : ℕ, c ∈ S → ∀ p : ℕ, p < len c → y (lit c p / 2) = 0)) := by
  classical
  intro Cl m len lit nae row
  have hnae : ∀ A c, nae A c ↔ ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1)) :=
    fun _ _ => Iff.rfl
  have hrow : ∀ w y c, row w y c = ∑ p ∈ Finset.range (len c),
      w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2) := fun _ _ _ => rfl
  have hsgn : ∀ (n : ℕ) (b : Bool), ((if n % 2 = 0 then (1:ℤ) else -1) * (if b then 1 else -1))
      = if (b != (n % 2 == 1)) then 1 else -1 := by
    intro n b
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases b <;> simp [h]
  have hval : ∀ (n : ℕ) (wv yv : ℤ) (b : Bool), 0 < wv →
      (0 < wv * (if n % 2 = 0 then (1:ℤ) else -1) * yv →
        ((if 0 < yv then true else if yv < 0 then false else b) != (n % 2 == 1)) = true) ∧
      (wv * (if n % 2 = 0 then (1:ℤ) else -1) * yv < 0 →
        ((if 0 < yv then true else if yv < 0 then false else b) != (n % 2 == 1)) = false) := by
    intro n wv yv b hwv
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      rcases lt_trichotomy yv 0 with hy | hy | hy
    · have : wv * yv < 0 := mul_neg_of_pos_of_neg hwv hy
      refine ⟨fun H => ?_, fun _ => ?_⟩
      · simp [h] at H; linarith
      · simp [h, hy, not_lt.2 hy.le]
    · subst hy; simp
    · have : 0 < wv * yv := mul_pos hwv hy
      refine ⟨fun _ => ?_, fun H => ?_⟩
      · simp [h, hy]
      · simp [h] at H; linarith
    · have : wv * yv < 0 := mul_neg_of_pos_of_neg hwv hy
      refine ⟨fun _ => ?_, fun H => ?_⟩
      · simp [h, hy, not_lt.2 hy.le]
      · simp [h] at H; linarith
    · subst hy; simp
    · have : 0 < wv * yv := mul_pos hwv hy
      refine ⟨fun H => ?_, fun _ => ?_⟩
      · simp [h] at H; linarith
      · simp [h, hy]
  constructor
  · intro hunsat
    let P : Finset ℕ → Prop := fun T => ¬ ∃ A : ℕ → Bool, ∀ c ∈ T, nae A c
    have hne : ((Finset.range m).powerset.filter P).Nonempty := by
      refine ⟨Finset.range m, ?_⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨subset_refl _, ?_⟩
      rintro ⟨A, hA⟩
      exact hunsat ⟨A, fun c hc => hA c (Finset.mem_range.2 hc)⟩
    obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image _ Finset.card hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hSmem
    obtain ⟨hSsub, hSP⟩ := hSmem
    refine ⟨S, hSsub, ?_, ?_⟩
    · rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hSP ⟨fun _ => true, fun c hc => absurd hc (Finset.notMem_empty c)⟩
    · intro w y hw hz c hc p hp
      by_contra hy
      let T := S.filter (fun c => ∀ p < len c, y (lit c p / 2) = 0)
      have hTS : T ⊂ S := by
        refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have := h hc
        rw [Finset.mem_filter] at this
        exact hy (this.2 p hp)
      have hTsat : ¬ P T := by
        intro hPT
        have := hSmin T (by
          rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hTS.1.trans hSsub, hPT⟩)
        exact absurd (Finset.card_lt_card hTS) (not_lt.2 this)
      have hTsat' : ∃ A : ℕ → Bool, ∀ c ∈ T, nae A c := not_not.1 hTsat
      obtain ⟨B, hB⟩ := hTsat'
      apply hSP
      let A' : ℕ → Bool := fun v => if 0 < y v then true else if y v < 0 then false else B v
      refine ⟨A', ?_⟩
      intro d hd
      by_cases hdT : d ∈ T
      · have hd0 := (Finset.mem_filter.1 hdT).2
        obtain ⟨p1, hp1, q1, hq1, hne1⟩ := (hnae B d).1 (hB d hdT)
        refine (hnae A' d).2 ⟨p1, hp1, q1, hq1, ?_⟩
        simp only [A', hd0 p1 hp1, hd0 q1 hq1, lt_irrefl, ite_false]
        exact hne1
      · have hex : ∃ p0 < len d, y (lit d p0 / 2) ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hdT (Finset.mem_filter.2 ⟨hd, hcon⟩)
        obtain ⟨p0, hp0, hy0⟩ := hex
        let f : ℕ → ℤ := fun p =>
          w d p * (if lit d p % 2 = 0 then (1 : ℤ) else -1) * y (lit d p / 2)
        have hsum : ∑ p ∈ Finset.range (len d), f p = 0 := by rw [← hz d hd, hrow]
        have hf0 : f p0 ≠ 0 := by
          have := hw d hd p0 hp0
          simp only [f]
          split_ifs <;> simp [this.ne', hy0]
        have hpos : ∃ p < len d, 0 < f p := by
          by_contra hcon; push Not at hcon
          exact hf0 ((Finset.sum_eq_zero_iff_of_nonpos
            (fun p hp => hcon p (Finset.mem_range.1 hp))).1 hsum p0 (Finset.mem_range.2 hp0))
        have hneg : ∃ p < len d, f p < 0 := by
          by_contra hcon; push Not at hcon
          exact hf0 ((Finset.sum_eq_zero_iff_of_nonneg
            (fun p hp => hcon p (Finset.mem_range.1 hp))).1 hsum p0 (Finset.mem_range.2 hp0))
        obtain ⟨p1, hp1, h1⟩ := hpos
        obtain ⟨q1, hq1, h2⟩ := hneg
        refine (hnae A' d).2 ⟨p1, hp1, q1, hq1, ?_⟩
        rw [(hval _ _ _ (B (lit d p1 / 2)) (hw d hd p1 hp1)).1 h1,
          (hval _ _ _ (B (lit d q1 / 2)) (hw d hd q1 hq1)).2 h2]
        decide
  · rintro ⟨S, hSsub, hSne, hS⟩ ⟨A, hA⟩
    let val : ℕ → ℕ → Bool := fun c p => (A (lit c p / 2) != (lit c p % 2 == 1))
    let y : ℕ → ℤ := fun v => if A v then 1 else -1
    let w : ℕ → ℕ → ℤ := fun c p =>
      if val c p then (((Finset.range (len c)).filter (fun p => val c p = false)).card : ℤ)
      else (((Finset.range (len c)).filter (fun p => val c p = true)).card : ℤ)
    have hterm : ∀ c p, (if lit c p % 2 = 0 then (1:ℤ) else -1) * y (lit c p / 2)
        = if val c p then 1 else -1 := fun c p => hsgn _ _
    have hcm : ∀ c ∈ S, c < m := fun c hc => Finset.mem_range.1 (hSsub hc)
    have hboth : ∀ c ∈ S, (∃ r < len c, val c r = true) ∧ (∃ r < len c, val c r = false) := by
      intro c hc
      obtain ⟨p1, hp1, q1, hq1, hne⟩ := (hnae A c).1 (hA c (hcm c hc))
      change val c p1 ≠ val c q1 at hne
      cases h1 : val c p1 <;> rw [h1] at hne
      · exact ⟨⟨q1, hq1, by cases h2 : val c q1 <;> simp_all⟩, ⟨p1, hp1, h1⟩⟩
      · exact ⟨⟨p1, hp1, h1⟩, ⟨q1, hq1, by cases h2 : val c q1 <;> simp_all⟩⟩
    have hw : ∀ c ∈ S, ∀ p < len c, 0 < w c p := by
      intro c hc p hp
      obtain ⟨⟨r, hr, hrt⟩, ⟨s, hs, hsf⟩⟩ := hboth c hc
      simp only [w]
      split_ifs
      · exact_mod_cast Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, hsf⟩⟩
      · exact_mod_cast Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hrt⟩⟩
    have hz : ∀ c ∈ S, row w y c = 0 := by
      intro c _
      rw [hrow]
      simp only [mul_assoc, hterm]
      rw [Finset.sum_congr rfl (fun p _ => show w c p * (if val c p then (1:ℤ) else -1)
          = if val c p = true
            then (((Finset.range (len c)).filter (fun p => val c p = false)).card : ℤ)
            else -(((Finset.range (len c)).filter (fun p => val c p = true)).card : ℤ) from by
            simp only [w]; split_ifs <;> simp)]
      rw [Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul, Bool.not_eq_true]
      ring
    obtain ⟨c, hc⟩ := hSne
    obtain ⟨p1, hp1, -⟩ := (hnae A c).1 (hA c (hcm c hc))
    have := hS w y hw hz c hc p1 hp1
    simp only [y] at this
    split_ifs at this <;> norm_num at this
