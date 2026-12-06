import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1923

open Classical

abbrev Hist' (a n : ℕ) := Fin n → Fin a × Option (Fin a)

noncomputable def Legal (a n z h : ℕ) (s : Hist' a n) : Prop :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => (s i).2 = none)).card ≤ z ∧
  ((Finset.univ : Finset (Fin n)).filter
    (fun i => ((s i).2).isSome ∧ (s i).2 ≠ some (s i).1)).card ≤ h

noncomputable def Valid (a q n z h : ℕ) (p : Fin q → Fin a → ℚ)
    (f : Fin n → (Fin n → Option (Fin a)) → Fin q) (μ : Hist' a n → ℚ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ Finset.univ.sum μ = 1 ∧ (∀ s, μ s ≠ 0 → Legal a n z h s) ∧
  ∀ (i : Fin n) (s : Hist' a n) (x : Fin a),
    ((Finset.univ : Finset (Hist' a n)).filter
      (fun t => (∀ j : Fin n, j < i → s j = t j) ∧ (t i).1 = x)).sum μ =
    ((Finset.univ : Finset (Hist' a n)).filter
      (fun t => ∀ j : Fin n, j < i → s j = t j)).sum μ * p (f i (fun j => (s j).2)) x

noncomputable def Vis (a n : ℕ) (μ : Hist' a n → ℚ) (t : Fin n → Option (Fin a)) : ℚ :=
  ((Finset.univ : Finset (Hist' a n)).filter (fun s => (fun i => (s i).2) = t)).sum μ

noncomputable def Gap (a n : ℕ) (μ ν : Hist' a n → ℚ) : ℚ :=
  Finset.univ.sum (fun t : Fin n → Option (Fin a) => |Vis a n μ t - Vis a n ν t|)

noncomputable def Tail (n : ℕ) (d : ℚ) (m : ℕ) : ℚ :=
  ((Finset.range (n+1)).filter (fun k => m < k)).sum
    (fun k => (n.choose k : ℚ) * d ^ k * (1 - d) ^ (n - k))

def Causal (a q n : ℕ) (f : Fin n → (Fin n → Option (Fin a)) → Fin q) : Prop :=
  ∀ (i : Fin n) (s t : Fin n → Option (Fin a)),
    (∀ j : Fin n, j < i → s j = t j) → f i s = f i t

theorem max_coupling (a : ℕ) (p₀ p₁ : Fin a → ℚ) (d : ℚ) (h0 : ∀ x, 0 ≤ p₀ x) (h1 : ∀ x, 0 ≤ p₁ x) (s0 : Finset.univ.sum p₀ = 1) (s1 : Finset.univ.sum p₁ = 1) (hd : Finset.univ.sum (fun x => |p₀ x - p₁ x|) ≤ 2 * d) : ∃ γ : Fin a → Fin a → ℚ, (∀ x y, 0 ≤ γ x y) ∧ (∀ x, Finset.univ.sum (fun y => γ x y) = p₀ x) ∧ (∀ y, Finset.univ.sum (fun x => γ x y) = p₁ y) ∧ Finset.univ.sum (fun x => Finset.univ.sum (fun y => if x = y then 0 else γ x y)) ≤ d := by
  set u : Fin a → ℚ := fun x => max (p₀ x - p₁ x) 0 with hu
  set v : Fin a → ℚ := fun x => max (p₁ x - p₀ x) 0 with hv
  set δ : ℚ := Finset.univ.sum u with hδ
  have u0 : ∀ x, 0 ≤ u x := fun x => le_max_right _ _
  have v0 : ∀ x, 0 ≤ v x := fun x => le_max_right _ _
  have δ0 : 0 ≤ δ := Finset.sum_nonneg (fun x _ => u0 x)
  have uv : ∀ x, u x - v x = p₀ x - p₁ x := by
    intro x; simp only [hu, hv]
    rcases le_total (p₀ x) (p₁ x) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have abs_eq : ∀ x, |p₀ x - p₁ x| = u x + v x := by
    intro x; simp only [hu, hv]
    rcases le_total (p₀ x) (p₁ x) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have sv : Finset.univ.sum v = δ := by
    have : Finset.univ.sum (fun x => u x - v x) = 0 := by
      simp only [uv, Finset.sum_sub_distrib, s0, s1]; ring
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hδd : δ ≤ d := by
    have : Finset.univ.sum (fun x => |p₀ x - p₁ x|) = 2 * δ := by
      simp only [abs_eq, Finset.sum_add_distrib, sv]; ring
    linarith
  have uδ : ∀ x, u x ≤ δ := fun x =>
    Finset.single_le_sum (fun y _ => u0 y) (Finset.mem_univ x)
  have vδ : ∀ x, v x ≤ δ := fun x => by
    rw [← sv]; exact Finset.single_le_sum (fun y _ => v0 y) (Finset.mem_univ x)
  have key : ∀ x, u x * δ / δ = u x := by
    intro x
    by_cases h : δ = 0
    · have : u x = 0 := le_antisymm (h ▸ uδ x) (u0 x)
      simp [this]
    · field_simp
  have key2 : ∀ y, δ * v y / δ = v y := by
    intro y
    by_cases h : δ = 0
    · have : v y = 0 := le_antisymm (h ▸ vδ y) (v0 y)
      simp [this]
    · field_simp
  have mn : ∀ x, min (p₀ x) (p₁ x) + u x = p₀ x := by
    intro x; simp only [hu]
    rcases le_total (p₀ x) (p₁ x) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have mn2 : ∀ x, min (p₀ x) (p₁ x) + v x = p₁ x := by
    intro x; simp only [hv]
    rcases le_total (p₀ x) (p₁ x) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  refine ⟨fun x y => (if x = y then min (p₀ x) (p₁ x) else 0) + u x * v y / δ, ?_, ?_, ?_, ?_⟩
  · intro x y
    have : 0 ≤ min (p₀ x) (p₁ x) := le_min (h0 x) (h1 x)
    have : 0 ≤ u x * v y / δ := div_nonneg (mul_nonneg (u0 x) (v0 y)) δ0
    show 0 ≤ (if x = y then min (p₀ x) (p₁ x) else 0) + u x * v y / δ
    split_ifs <;> linarith
  · intro x
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_div, ← Finset.mul_sum, sv, key, mn]
  · intro y
    simp only [Finset.sum_add_distrib]
    have : (Finset.univ.sum fun x : Fin a => if x = y then min (p₀ x) (p₁ x) else 0) = min (p₀ y) (p₁ y) := by
      simp
    rw [this, ← Finset.sum_div, ← Finset.sum_mul, show Finset.univ.sum u = δ from rfl, key2, mn2]
  · calc _ ≤ Finset.univ.sum (fun x : Fin a => Finset.univ.sum (fun y => u x * v y / δ)) := by
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro y _
          have : 0 ≤ u x * v y / δ := div_nonneg (mul_nonneg (u0 x) (v0 y)) δ0
          by_cases h : x = y
          · rw [if_pos h]; exact this
          · simp only [if_neg h, zero_add, le_refl]
      _ = δ := by
          have e : Finset.univ.sum (fun x : Fin a => Finset.univ.sum (fun y => u x * v y / δ)) = (Finset.univ.sum u) * (Finset.univ.sum v) / δ := by
            rw [Finset.sum_mul_sum, Finset.sum_div]
            simp only [Finset.sum_div]
            rfl
          rw [e, sv]
          show δ * δ / δ = δ
          by_cases h : δ = 0
          · simp [h]
          · field_simp
      _ ≤ d := hδd

theorem tail_eq (n m : ℕ) (d : ℚ) : Tail n d m = (Finset.range (n+1)).sum (fun k => if m < k then (n.choose k : ℚ) * d ^ k * (1 - d) ^ (n - k) else 0) := by
  unfold Tail; rw [Finset.sum_filter]

theorem tail_nonneg (n m : ℕ) (d : ℚ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : 0 ≤ Tail n d m := by
  rw [tail_eq]
  apply Finset.sum_nonneg; intro k _
  split_ifs
  · have : 0 ≤ 1 - d := by linarith
    positivity
  · exact le_refl 0

theorem tail_full (n : ℕ) (d : ℚ) : (Finset.range (n+1)).sum (fun k => (n.choose k : ℚ) * d ^ k * (1 - d) ^ (n - k)) = 1 := by
  have := add_pow d (1 - d) n
  rw [show d + (1 - d) = 1 by ring, one_pow] at this
  refine (Finset.sum_congr rfl fun k _ => ?_).trans this.symm
  ring

theorem tail_le_one (n m : ℕ) (d : ℚ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : Tail n d m ≤ 1 := by
  rw [tail_eq]
  refine le_of_le_of_eq (Finset.sum_le_sum (g := fun k => (n.choose k : ℚ) * d ^ k * (1 - d) ^ (n - k)) ?_) (tail_full n d)
  intro k _
  split_ifs
  · exact le_refl _
  · have : 0 ≤ 1 - d := by linarith
    positivity

theorem tail_anti (n m : ℕ) (d : ℚ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : Tail n d (m+1) ≤ Tail n d m := by
  rw [tail_eq, tail_eq]
  apply Finset.sum_le_sum; intro k _
  have : 0 ≤ 1 - d := by linarith
  by_cases h : m + 1 < k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h]; split_ifs
    · positivity
    · exact le_refl 0

theorem tail_term (n k : ℕ) (d : ℚ) : ((n+1).choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n + 1 - (k+1)) = d * ((n.choose k : ℚ) * d ^ k * (1 - d) ^ (n - k)) + (1 - d) * ((n.choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n - (k+1))) := by
  rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
  push_cast
  rcases lt_or_ge k n with h | h
  · have h2 : n - k = (n - (k+1)) + 1 := by omega
    rw [h2]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    push_cast; ring

theorem tail_succ (n m : ℕ) (d : ℚ) : Tail (n+1) d (m+1) = (1-d) * Tail n d (m+1) + d * Tail n d m := by
  have A : Tail (n+1) d (m+1) = (Finset.range (n+1)).sum (fun k => if m + 1 < k + 1 then ((n+1).choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n + 1 - (k+1)) else 0) := by
    rw [tail_eq (n+1), Finset.sum_range_succ']
    simp
  have B : Tail n d (m+1) = (Finset.range n).sum (fun k => if m + 1 < k + 1 then (n.choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n - (k+1)) else 0) := by
    rw [tail_eq n, Finset.sum_range_succ']
    simp
  rw [A, B, tail_eq n m]
  have e1 : (Finset.range (n+1)).sum (fun k => if m + 1 < k + 1 then ((n+1).choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n + 1 - (k+1)) else 0)
      = d * (Finset.range (n+1)).sum (fun k => if m < k then (n.choose k : ℚ) * d ^ k * (1 - d) ^ (n - k) else 0)
        + (1 - d) * (Finset.range (n+1)).sum (fun k => if m < k then (n.choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n - (k+1)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases h : m < k
    · rw [if_pos (by omega), if_pos h, if_pos h, tail_term]
    · rw [if_neg (by omega), if_neg h, if_neg h]; ring
  have e2 : (Finset.range (n+1)).sum (fun k => if m < k then (n.choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n - (k+1)) else 0)
      = (Finset.range n).sum (fun k => if m < k then (n.choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n - (k+1)) else 0) := by
    rw [Finset.sum_range_succ]
    rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
    simp
  have e5 : (Finset.range n).sum (fun k => if m + 1 < k + 1 then (n.choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n - (k+1)) else 0)
     = (Finset.range n).sum (fun k => if m < k then (n.choose (k+1) : ℚ) * d ^ (k+1) * (1 - d) ^ (n - (k+1)) else 0) := by
    apply Finset.sum_congr rfl; intro k _
    simp
  rw [e1, e2, e5]; ring

theorem tail_zero_eq (n : ℕ) (d : ℚ) : Tail n d 0 = 1 - (1 - d) ^ n := by
  have h := tail_full n d
  rw [Finset.sum_range_succ'] at h
  rw [tail_eq, Finset.sum_range_succ']
  simp only [Nat.zero_lt_succ, if_true, Nat.not_lt_zero, if_false, add_zero]
  simp at h
  linarith

theorem tail_succ_zero (n : ℕ) (d : ℚ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : Tail (n+1) d 0 = (1-d) * Tail n d 0 + d := by
  rw [tail_zero_eq, tail_zero_eq]; ring

theorem tail_zero_succ (n : ℕ) (d : ℚ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : Tail (n+1) d 0 = (1-d) * Tail n d 0 + d * 1 := by
  rw [mul_one]; exact tail_succ_zero n d h0 h1



lemma cyl_mass (a q n z h : ℕ) (p : Fin q → Fin a → ℚ)
    (f : Fin n → (Fin n → Option (Fin a)) → Fin q) (ν : Hist' a n → ℚ) (x0 : Fin a) (d : ℚ)
    (hp : ∀ u, p u x0 = d) (hν : Valid a q n z h p f ν) (i : Fin n) (P : Hist' a n → Prop)
    (hP : ∀ s t : Hist' a n, (∀ j : Fin n, j < i → s j = t j) → (P s ↔ P t)) :
    ((Finset.univ : Finset (Hist' a n)).filter (fun t => P t ∧ (t i).1 = x0)).sum ν =
      d * ((Finset.univ : Finset (Hist' a n)).filter P).sum ν := by
  let π : Hist' a n → (Fin n → Option (Fin a × Option (Fin a))) :=
    fun t j => if j < i then some (t j) else none
  have hπ : ∀ s t : Hist' a n, π s = π t ↔ ∀ j : Fin n, j < i → s j = t j := by
    intro s t
    constructor
    · intro e j hj
      have := congrFun e j
      simp only [π, if_pos hj] at this
      exact Option.some.inj this
    · intro e
      funext j
      by_cases hj : j < i
      · simp only [π, if_pos hj, e j hj]
      · simp only [π, if_neg hj]
  rw [← Finset.sum_fiberwise _ π, ← Finset.sum_fiberwise (Finset.univ.filter P) π, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : ∃ t, π t = k
  · obtain ⟨t, rfl⟩ := hk
    by_cases hPt : P t
    · have e1 : ((Finset.univ.filter (fun t => P t ∧ (t i).1 = x0)).filter (fun u => π u = π t)) =
          Finset.univ.filter (fun u => (∀ j : Fin n, j < i → t j = u j) ∧ (u i).1 = x0) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ]
        constructor
        · rintro ⟨⟨_, hx⟩, he⟩
          exact ⟨fun j hj => (he j hj).symm, hx⟩
        · rintro ⟨he, hx⟩
          exact ⟨⟨(hP t u he).1 hPt, hx⟩, fun j hj => (he j hj).symm⟩
      have e2 : ((Finset.univ.filter P).filter (fun u => π u = π t)) =
          Finset.univ.filter (fun u => ∀ j : Fin n, j < i → t j = u j) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ]
        constructor
        · rintro ⟨_, he⟩
          exact fun j hj => (he j hj).symm
        · intro he
          exact ⟨(hP t u he).1 hPt, fun j hj => (he j hj).symm⟩
      rw [e1, e2, hν.2.2.2 i t x0]
      rw [hp, mul_comm]
    · have e1 : ((Finset.univ.filter (fun t => P t ∧ (t i).1 = x0)).filter (fun u => π u = π t)) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hu, _⟩, he⟩
        exact hPt ((hP t u (fun j hj => (he j hj).symm)).2 hu)
      have e2 : ((Finset.univ.filter P).filter (fun u => π u = π t)) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ, Finset.notMem_empty, iff_false]
        rintro ⟨hu, he⟩
        exact hPt ((hP t u (fun j hj => (he j hj).symm)).2 hu)
      rw [e1, e2]; simp
  · push_neg at hk
    have e1 : ((Finset.univ.filter (fun t => P t ∧ (t i).1 = x0)).filter (fun u => π u = k)) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, he⟩
      exact hk u he
    have e2 : ((Finset.univ.filter P).filter (fun u => π u = k)) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, he⟩
      exact hk u he
    rw [e1, e2]; simp

lemma cyl_mass_not (a q n z h : ℕ) (p : Fin q → Fin a → ℚ)
    (f : Fin n → (Fin n → Option (Fin a)) → Fin q) (ν : Hist' a n → ℚ) (x0 : Fin a) (d : ℚ)
    (hp : ∀ u, p u x0 = d) (hν : Valid a q n z h p f ν) (i : Fin n) (P : Hist' a n → Prop)
    (hP : ∀ s t : Hist' a n, (∀ j : Fin n, j < i → s j = t j) → (P s ↔ P t)) :
    ((Finset.univ : Finset (Hist' a n)).filter (fun t => P t ∧ ¬ (t i).1 = x0)).sum ν =
      (1 - d) * ((Finset.univ : Finset (Hist' a n)).filter P).sum ν := by
  have h1 := cyl_mass a q n z h p f ν x0 d hp hν i P hP
  have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter P) (fun t => (t i).1 = x0) ν
  simp only [Finset.filter_filter] at h2
  rw [h1] at h2
  linarith

noncomputable def Ncnt (a n : ℕ) (x0 : Fin a) (m : ℕ) (t : Hist' a n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < m ∧ (t j).1 = x0)).card

lemma Ncnt_succ (a n : ℕ) (x0 : Fin a) (m : ℕ) (hm : m < n) (t : Hist' a n) :
    Ncnt a n x0 (m+1) t = Ncnt a n x0 m t + (if (t ⟨m, hm⟩).1 = x0 then 1 else 0) := by
  unfold Ncnt
  by_cases hx : (t ⟨m, hm⟩).1 = x0
  · rw [if_pos hx]
    have : (Finset.univ.filter (fun j : Fin n => j.val < m + 1 ∧ (t j).1 = x0)) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin n => j.val < m ∧ (t j).1 = x0)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hj : j.val = m
        · left; exact Fin.ext hj
        · right; exact ⟨by omega, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by simp, hx⟩
        · exact ⟨by omega, h2⟩
    rw [this, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg hx, add_zero]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hj
      have : j = ⟨m, hm⟩ := Fin.ext (show j.val = m by omega)
      subst this
      exact hx h2
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

lemma Ncnt_mass (a q n z h : ℕ) (p : Fin q → Fin a → ℚ)
    (f : Fin n → (Fin n → Option (Fin a)) → Fin q) (ν : Hist' a n → ℚ) (x0 : Fin a) (d : ℚ)
    (hp : ∀ u, p u x0 = d) (hν : Valid a q n z h p f ν) :
    ∀ m, m ≤ n → ∀ k : ℕ,
      ((Finset.univ : Finset (Hist' a n)).filter (fun t => Ncnt a n x0 m t = k)).sum ν =
        (m.choose k : ℚ) * d ^ k * (1 - d) ^ (m - k) := by
  intro m
  induction m with
  | zero =>
    intro _ k
    have h0 : ∀ t : Hist' a n, Ncnt a n x0 0 t = 0 := by
      intro t; simp [Ncnt]
    cases k with
    | zero => simp [h0, hν.2.1]
    | succ k => simp [h0]
  | succ m ih =>
    intro hm k
    have hm' : m < n := hm
    let i : Fin n := ⟨m, hm'⟩
    have hP : ∀ (k : ℕ) (s t : Hist' a n), (∀ j : Fin n, j < i → s j = t j) →
        (Ncnt a n x0 m s = k ↔ Ncnt a n x0 m t = k) := by
      intro k s t hst
      have : Ncnt a n x0 m s = Ncnt a n x0 m t := by
        unfold Ncnt
        apply congrArg Finset.card
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by rw [← hst j (by show j.val < m; exact h1)]; exact h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by rw [hst j (by show j.val < m; exact h1)]; exact h2⟩
      rw [this]
    have hX := cyl_mass a q n z h p f ν x0 d hp hν i
    have hN := cyl_mass_not a q n z h p f ν x0 d hp hν i
    have split := fun (k : ℕ) => (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 (m+1) t = k))
      (fun t => (t i).1 = x0) ν)
    have ih' := ih (by omega)
    have sX : ∀ k : ℕ, ((Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 (m+1) t = k + 1)).filter
        (fun t => (t i).1 = x0)).sum ν = d * (m.choose k : ℚ) * d ^ k * (1 - d) ^ (m - k) := by
      intro k
      have : (Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 (m+1) t = k + 1)).filter
          (fun t => (t i).1 = x0) =
          Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 m t = k ∧ (t i).1 = x0) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Ncnt_succ a n x0 m hm' t]
        constructor
        · rintro ⟨h1, h2⟩
          rw [if_pos h2] at h1
          exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rw [if_pos h2]
          exact ⟨by omega, h2⟩
      rw [this]
      have h3 : (Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 m t = k ∧ (t i).1 = x0)).sum ν = d * (Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 m t = k)).sum ν := by
        convert hX (fun t => Ncnt a n x0 m t = k) (hP k)
      rw [h3, ih' k]
      ring
    have sN : ∀ k : ℕ, ((Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 (m+1) t = k)).filter
        (fun t => ¬ (t i).1 = x0)).sum ν = (1 - d) * (m.choose k : ℚ) * d ^ k * (1 - d) ^ (m - k) := by
      intro k
      have : (Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 (m+1) t = k)).filter
          (fun t => ¬ (t i).1 = x0) =
          Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 m t = k ∧ ¬ (t i).1 = x0) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Ncnt_succ a n x0 m hm' t]
        constructor
        · rintro ⟨h1, h2⟩
          rw [if_neg h2] at h1
          exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rw [if_neg h2]
          exact ⟨by omega, h2⟩
      rw [this]
      have h3 : (Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 m t = k ∧ ¬ (t i).1 = x0)).sum ν = (1 - d) * (Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 m t = k)).sum ν := by
        convert hN (fun t => Ncnt a n x0 m t = k) (hP k)
      rw [h3, ih' k]
      ring
    cases k with
    | zero =>
      have e := split 0
      have e0 : ((Finset.univ.filter (fun t : Hist' a n => Ncnt a n x0 (m+1) t = 0)).filter
          (fun t => (t i).1 = x0)) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [Ncnt_succ a n x0 m hm' t]
        rintro ⟨h1, h2⟩
        rw [if_pos h2] at h1
        omega
      rw [e0, Finset.sum_empty, zero_add, sN 0] at e
      rw [← e]
      simp
      ring
    | succ k =>
      have e := split (k+1)
      rw [sX k, sN (k+1)] at e
      rw [← e]
      by_cases hk : k + 1 ≤ m
      · obtain ⟨r, rfl⟩ : ∃ r, m = k + 1 + r := ⟨m - (k+1), by omega⟩
        have e1 : k + 1 + r - k = r + 1 := by omega
        have e2 : k + 1 + r - (k + 1) = r := by omega
        have e3 : k + 1 + r + 1 - (k + 1) = r + 1 := by omega
        rw [e1, e2, e3, Nat.choose_succ_succ]
        push_cast
        ring
      · have e1 : m - k = 0 := by omega
        have e2 : m - (k+1) = 0 := by omega
        have e3 : m + 1 - (k + 1) = 0 := by omega
        have e4 : m.choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [e1, e2, e3, Nat.choose_succ_succ, e4]
        push_cast
        ring

noncomputable def BigE (a n h : ℕ) (x0 : Fin a) : Finset (Fin n → Option (Fin a)) :=
  (Finset.univ : Finset (Fin n → Option (Fin a))).filter
    (fun t => h < ((Finset.univ : Finset (Fin n)).filter (fun i => t i = some x0)).card)

noncomputable def BigE' (a n m : ℕ) (x0 : Fin a) : Finset (Hist' a n) :=
  (Finset.univ : Finset (Hist' a n)).filter (fun s => m < Ncnt a n x0 n s)

lemma Ncnt_le (a n : ℕ) (x0 : Fin a) (s : Hist' a n) : Ncnt a n x0 n s ≤ n := by
  unfold Ncnt
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

lemma rep_mem' (a q n z h : ℕ) (p : Fin q → Fin a → ℚ)
    (f : Fin n → (Fin n → Option (Fin a)) → Fin q) (ν : Hist' a n → ℚ) (x0 : Fin a)
    (hν : Valid a q n z h p f ν) (s : Hist' a n) (hne : ν s ≠ 0) (hs : s ∈ BigE' a n (z + 2 * h) x0) :
    (fun i => (s i).2) ∈ BigE a n h x0 := by
  have hl := hν.2.2.1 s hne
  simp only [BigE', Finset.mem_filter, Finset.mem_univ, true_and] at hs
  simp only [BigE, Finset.mem_filter, Finset.mem_univ, true_and]
  have hA : Ncnt a n x0 n s =
      ((Finset.univ : Finset (Fin n)).filter (fun i => (s i).1 = x0)).card := by
    unfold Ncnt
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    simp [j.isLt]
  have hsub : ((Finset.univ : Finset (Fin n)).filter (fun i => (s i).1 = x0)) ⊆
      (((Finset.univ : Finset (Fin n)).filter (fun i => (s i).2 = none)) ∪
        ((Finset.univ : Finset (Fin n)).filter
          (fun i => ((s i).2).isSome ∧ (s i).2 ≠ some (s i).1))) ∪
      ((Finset.univ : Finset (Fin n)).filter (fun i => (s i).2 = some x0)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    cases hr : (s i).2 with
    | none => left; left; rfl
    | some y =>
      by_cases hy : y = x0
      · right; rw [hy]
      · left; right
        refine ⟨by simp, ?_⟩
        rw [hi]
        intro e
        exact hy (Option.some.inj e)
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_union_le
    (((Finset.univ : Finset (Fin n)).filter (fun i => (s i).2 = none)) ∪
        ((Finset.univ : Finset (Fin n)).filter
          (fun i => ((s i).2).isSome ∧ (s i).2 ≠ some (s i).1)))
    ((Finset.univ : Finset (Fin n)).filter (fun i => (s i).2 = some x0))
  have c3 := Finset.card_union_le
    ((Finset.univ : Finset (Fin n)).filter (fun i => (s i).2 = none))
    ((Finset.univ : Finset (Fin n)).filter
          (fun i => ((s i).2).isSome ∧ (s i).2 ≠ some (s i).1))
  have := hl.1
  have := hl.2
  omega

theorem lower_bound (a q n z h : ℕ) (p₀ p₁ : Fin q → Fin a → ℚ) (d : ℚ) (f : Fin n → (Fin n → Option (Fin a)) → Fin q) (hx : ∃ x : Fin a, ∀ u, p₀ u x = 0 ∧ p₁ u x = d) (μ ν : Hist' a n → ℚ) (hμ : Valid a q n z h p₀ f μ) (hν : Valid a q n z h p₁ f ν) : 2 * Tail n d (z + 2 * h) ≤ Gap a n μ ν := by
  obtain ⟨x0, hx0⟩ := hx
  have hp0 : ∀ u, p₀ u x0 = 0 := fun u => (hx0 u).1
  have hp1 : ∀ u, p₁ u x0 = d := fun u => (hx0 u).2
  have step1 : ∀ s, μ s ≠ 0 → ∀ i, (s i).1 ≠ x0 := by
    intro s hs i hi
    have key := hμ.2.2.2 i s x0
    rw [hp0, mul_zero] at key
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hμ.1 t)).1 key s (by simp [hi])
    exact hs hz
  have hVμ : ∀ t ∈ BigE a n h x0, Vis a n μ t = 0 := by
    intro t ht
    unfold Vis
    apply Finset.sum_eq_zero
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    subst hs
    by_contra hne
    have hl := hμ.2.2.1 s hne
    simp only [BigE, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hsub : ((Finset.univ : Finset (Fin n)).filter (fun i => (s i).2 = some x0)) ⊆
        (Finset.univ : Finset (Fin n)).filter
          (fun i => ((s i).2).isSome ∧ (s i).2 ≠ some (s i).1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨by simp [hi], ?_⟩
      rw [hi]
      intro e
      exact step1 s hne i (Option.some.inj e).symm
    have := Finset.card_le_card hsub
    have := hl.2
    omega
  have hEν : Tail n d (z + 2 * h) = (BigE' a n (z + 2 * h) x0).sum ν := by
    unfold Tail
    have hm : ∀ s ∈ BigE' a n (z + 2 * h) x0, Ncnt a n x0 n s ∈
        (Finset.range (n+1)).filter (fun k => z + 2 * h < k) := by
      intro s hs
      simp only [BigE', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
      have := Ncnt_le a n x0 s
      exact ⟨by omega, hs⟩
    rw [← Finset.sum_fiberwise_of_maps_to hm ν]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hm2 := Ncnt_mass a q n z h p₁ f ν x0 d hp1 hν n le_rfl k
    have e : (BigE' a n (z + 2 * h) x0).filter (fun s => Ncnt a n x0 n s = k) =
        Finset.univ.filter (fun s => Ncnt a n x0 n s = k) := by
      ext s
      simp only [BigE', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, e⟩
        exact e
      · intro e
        exact ⟨by omega, e⟩
    rw [e]
    convert hm2.symm
  have sumVis : ∀ ρ : Hist' a n → ℚ, ∑ t, Vis a n ρ t = ∑ s, ρ s := by
    intro ρ
    unfold Vis
    refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ (fun s i => (s i).2) ρ)
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have step3 : (BigE' a n (z + 2 * h) x0).sum ν ≤ (BigE a n h x0).sum (Vis a n ν) := by
    have h1 : (BigE a n h x0).sum (Vis a n ν) =
        (Finset.univ.filter (fun s : Hist' a n => (fun i => (s i).2) ∈ BigE a n h x0)).sum ν := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun s : Hist' a n => (fun i => (s i).2) ∈ BigE a n h x0))
        (g := fun s i => (s i).2) (t := BigE a n h x0) ?_ ν]
      · apply Finset.sum_congr rfl
        intro t ht
        unfold Vis
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro e
          exact ⟨by rw [e]; exact ht, e⟩
        · rintro ⟨_, e⟩
          exact e
      · intro s hs
        simpa using hs
    rw [h1, Finset.sum_filter]
    calc (BigE' a n (z + 2 * h) x0).sum ν
        = (BigE' a n (z + 2 * h) x0).sum
            (fun s => if (fun i => (s i).2) ∈ BigE a n h x0 then ν s else 0) := by
          apply Finset.sum_congr rfl
          intro s hs
          by_cases hz : ν s = 0
          · simp [hz]
          · rw [if_pos (rep_mem' a q n z h p₁ f ν x0 hν s hz hs)]
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro s _ _
          split_ifs
          · exact hν.1 s
          · exact le_rfl
  have hge : ∀ t, (if t ∈ BigE a n h x0 then Vis a n ν t - Vis a n μ t
      else Vis a n μ t - Vis a n ν t) ≤ |Vis a n μ t - Vis a n ν t| := by
    intro t
    split_ifs
    · rw [abs_sub_comm]; exact le_abs_self _
    · exact le_abs_self _
  have htot : ∑ t, (Vis a n μ t - Vis a n ν t) = 0 := by
    rw [Finset.sum_sub_distrib, sumVis, sumVis, hμ.2.1, hν.2.1]; ring
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => t ∈ BigE a n h x0)
    (fun t => Vis a n μ t - Vis a n ν t)
  have hfe : (Finset.univ.filter (fun t => t ∈ BigE a n h x0)) = BigE a n h x0 := by
    ext t; simp
  rw [hfe, htot] at hsplit
  have hsum : ∑ t, (if t ∈ BigE a n h x0 then Vis a n ν t - Vis a n μ t
      else Vis a n μ t - Vis a n ν t) = 2 * (BigE a n h x0).sum (Vis a n ν) := by
    rw [Finset.sum_ite, hfe]
    have e0 : (BigE a n h x0).sum (Vis a n μ) = 0 := Finset.sum_eq_zero hVμ
    have e1 : (BigE a n h x0).sum (fun t => Vis a n ν t - Vis a n μ t) =
        (BigE a n h x0).sum (Vis a n ν) := by
      rw [Finset.sum_sub_distrib, e0]; ring
    have e2 : (BigE a n h x0).sum (fun t => Vis a n μ t - Vis a n ν t) =
        - (BigE a n h x0).sum (Vis a n ν) := by
      rw [Finset.sum_sub_distrib, e0]; ring
    rw [e1]
    rw [e2] at hsplit
    have := hsplit
    linarith
  calc 2 * Tail n d (z + 2 * h) ≤ 2 * (BigE a n h x0).sum (Vis a n ν) := by
        rw [hEν]; linarith
    _ = _ := hsum.symm
    _ ≤ Gap a n μ ν := Finset.sum_le_sum (fun t _ => hge t)


lemma sum_succ {A : Type} [Fintype A] (n : ℕ) (F : (Fin (n+1) → A) → ℚ) :
    ∑ s, F s = ∑ a : A, ∑ t : Fin n → A, F (Fin.cons a t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

def tl {a n : ℕ} (s : Hist' a (n+1)) : Hist' a n := fun i => s i.succ

noncomputable def Cat (a n : ℕ) (x : Fin a) (r : Option (Fin a)) (m : Hist' a n → ℚ) :
    Hist' a (n+1) → ℚ :=
  fun s => if s 0 = (x, r) then m (tl s) else 0

def sub {a q n : ℕ} (f : Fin (n+1) → (Fin (n+1) → Option (Fin a)) → Fin q)
    (r : Option (Fin a)) : Fin n → (Fin n → Option (Fin a)) → Fin q :=
  fun i t => f i.succ (Fin.cons r t)

lemma tl_cons {a n : ℕ} (e : Fin a × Option (Fin a)) (t : Hist' a n) :
    tl (Fin.cons e t : Hist' a (n+1)) = t := by
  funext i; simp [tl]

lemma cat_cons {a n : ℕ} (x : Fin a) (r : Option (Fin a)) (m : Hist' a n → ℚ)
    (e : Fin a × Option (Fin a)) (t : Hist' a n) :
    Cat a n x r m (Fin.cons e t) = if e = (x, r) then m t else 0 := by
  simp [Cat, tl_cons]

lemma sum_cat {a n : ℕ} (x : Fin a) (r : Option (Fin a)) (m : Hist' a n → ℚ) :
    ∑ s, Cat a n x r m s = ∑ t, m t := by
  rw [sum_succ]
  simp [cat_cons]

lemma causal_sub {a q n : ℕ} (f : Fin (n+1) → (Fin (n+1) → Option (Fin a)) → Fin q)
    (hf : Causal a q (n+1) f) (r : Option (Fin a)) : Causal a q n (sub f r) := by
  intro i s t hst
  apply hf
  intro j hj
  induction j using Fin.cases with
  | zero => simp
  | succ j => simpa using hst j (by simpa using hj)

lemma rep_cons {a n : ℕ} (s : Hist' a (n+1)) :
    (fun j => (s j).2) = Fin.cons (s 0).2 (fun j : Fin n => (tl s j).2) := by
  funext j
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp [tl]

lemma legal_of_tl {a n : ℕ} (s : Hist' a (n+1)) (z h z' h' : ℕ)
    (hl : Legal a n z' h' (tl s))
    (hz : z' + (if (s 0).2 = none then 1 else 0) ≤ z)
    (hh : h' + (if ((s 0).2).isSome ∧ (s 0).2 ≠ some (s 0).1 then 1 else 0) ≤ h) :
    Legal a (n+1) z h s := by
  obtain ⟨h1, h2⟩ := hl
  have e1 : ((Finset.univ : Finset (Fin (n+1))).filter (fun i => (s i).2 = none)).card =
      (if (s 0).2 = none then 1 else 0) +
      ((Finset.univ : Finset (Fin n)).filter (fun i => (tl s i).2 = none)).card := by
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    rfl
  have e2 : ((Finset.univ : Finset (Fin (n+1))).filter
      (fun i => ((s i).2).isSome ∧ (s i).2 ≠ some (s i).1)).card =
      (if ((s 0).2).isSome ∧ (s 0).2 ≠ some (s 0).1 then 1 else 0) +
      ((Finset.univ : Finset (Fin n)).filter
        (fun i => ((tl s i).2).isSome ∧ (tl s i).2 ≠ some (tl s i).1)).card := by
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    rfl
  unfold Legal
  rw [e1, e2]
  constructor <;> omega

lemma cat_cyl_succ {a n : ℕ} (x : Fin a) (r : Option (Fin a)) (m : Hist' a n → ℚ)
    (s : Hist' a (n+1)) (k : Fin n) :
    ∑ t ∈ (Finset.univ : Finset (Hist' a (n+1))).filter
        (fun t => ∀ j : Fin (n+1), j < k.succ → s j = t j), Cat a n x r m t =
      if s 0 = (x, r) then ∑ t' ∈ (Finset.univ : Finset (Hist' a n)).filter
        (fun t' => ∀ j : Fin n, j < k → tl s j = t' j), m t' else 0 := by
  rw [Finset.sum_filter, sum_succ]
  have key : ∀ (e : Fin a × Option (Fin a)) (t : Hist' a n),
      (∀ j : Fin (n+1), j < k.succ → s j = (Fin.cons e t : Hist' a (n+1)) j) ↔
        (s 0 = e ∧ ∀ j : Fin n, j < k → tl s j = t j) := by
    intro e t
    rw [Fin.forall_fin_succ]
    simp [tl, Fin.succ_lt_succ_iff]
  simp only [key, cat_cons]
  split_ifs with h0
  · rw [Finset.sum_eq_single (x, r)]
    · simp [h0, Finset.sum_filter]
    · intro b _ hb
      simp [hb]
    · simp
  · apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro t _
    by_cases he : e = (x, r)
    · subst he; simp [h0]
    · simp [he]

lemma cat_cyl_succ' {a n : ℕ} (x : Fin a) (r : Option (Fin a)) (m : Hist' a n → ℚ)
    (s : Hist' a (n+1)) (k : Fin n) (x' : Fin a) :
    ∑ t ∈ (Finset.univ : Finset (Hist' a (n+1))).filter
        (fun t => (∀ j : Fin (n+1), j < k.succ → s j = t j) ∧ (t k.succ).1 = x'),
        Cat a n x r m t =
      if s 0 = (x, r) then ∑ t' ∈ (Finset.univ : Finset (Hist' a n)).filter
        (fun t' => (∀ j : Fin n, j < k → tl s j = t' j) ∧ (t' k).1 = x'), m t' else 0 := by
  rw [Finset.sum_filter, sum_succ]
  have key : ∀ (e : Fin a × Option (Fin a)) (t : Hist' a n),
      ((∀ j : Fin (n+1), j < k.succ → s j = (Fin.cons e t : Hist' a (n+1)) j) ∧
        ((Fin.cons e t : Hist' a (n+1)) k.succ).1 = x') ↔
        ((s 0 = e ∧ ∀ j : Fin n, j < k → tl s j = t j) ∧ (t k).1 = x') := by
    intro e t
    rw [Fin.forall_fin_succ]
    simp [tl, Fin.succ_lt_succ_iff]
  simp only [key, cat_cons]
  split_ifs with h0
  · rw [Finset.sum_eq_single (x, r)]
    · simp [h0, Finset.sum_filter]
    · intro b _ hb
      simp [hb]
    · simp
  · apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro t _
    by_cases he : e = (x, r)
    · subst he; simp [h0]
    · simp [he]

lemma cat_cyl_zero {a n : ℕ} (x : Fin a) (r : Option (Fin a)) (m : Hist' a n → ℚ)
    (x' : Fin a) :
    ∑ t ∈ (Finset.univ : Finset (Hist' a (n+1))).filter (fun t => (t 0).1 = x'),
        Cat a n x r m t = if x = x' then ∑ t', m t' else 0 := by
  rw [Finset.sum_filter, sum_succ]
  simp only [cat_cons]
  rw [Finset.sum_eq_single (x, r)]
  · by_cases hx : x = x'
    · simp [hx]
    · simp [hx]
  · intro b _ hb
    simp [hb]
  · simp

lemma valid_glue (a q n z h : ℕ) (p : Fin q → Fin a → ℚ)
    (f : Fin (n+1) → (Fin (n+1) → Option (Fin a)) → Fin q) (hf : Causal a q (n+1) f)
    (ι : Type) [Fintype ι] (c : ι → ℚ) (xs : ι → Fin a) (rs : ι → Option (Fin a))
    (M : ι → Hist' a n → ℚ) (zz hh : ι → ℕ)
    (hc : ∀ i, 0 ≤ c i)
    (hV : ∀ i, c i ≠ 0 → Valid a q n (zz i) (hh i) p (sub f (rs i)) (M i))
    (hb : ∀ i, c i ≠ 0 → zz i + (if rs i = none then 1 else 0) ≤ z ∧
        hh i + (if (rs i).isSome ∧ rs i ≠ some (xs i) then 1 else 0) ≤ h)
    (hm : ∀ x, ∑ i ∈ Finset.univ.filter (fun i => xs i = x), c i =
      p (f 0 (fun _ => none)) x)
    (hp : ∑ x, p (f 0 (fun _ => none)) x = 1) :
    Valid a q (n+1) z h p f (fun s => ∑ i, c i * Cat a n (xs i) (rs i) (M i) s) := by
  have hsum : ∑ s : Hist' a (n+1), (∑ i, c i * Cat a n (xs i) (rs i) (M i) s) = 1 := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ s : Hist' a (n+1), c i * Cat a n (xs i) (rs i) (M i) s = c i := by
      intro i
      rw [← Finset.mul_sum, sum_cat]
      by_cases hci : c i = 0
      · simp [hci]
      · rw [(hV i hci).2.1, mul_one]
    simp_rw [this]
    rw [← Finset.sum_fiberwise Finset.univ xs c]
    simp_rw [hm]
    exact hp
  refine ⟨?_, hsum, ?_, ?_⟩
  · intro s
    apply Finset.sum_nonneg
    intro i _
    by_cases hci : c i = 0
    · simp [hci]
    · apply mul_nonneg (hc i)
      unfold Cat
      split_ifs
      · exact (hV i hci).1 _
      · exact le_rfl
  · intro s hs
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have hci : c i ≠ 0 := left_ne_zero_of_mul hi
    have hC := right_ne_zero_of_mul hi
    unfold Cat at hC
    by_cases e : s 0 = (xs i, rs i)
    · simp only [e, ite_true] at hC
      have hl := (hV i hci).2.2.1 _ hC
      have hbi := hb i hci
      apply legal_of_tl s z h (zz i) (hh i) hl
      · rw [e]; exact hbi.1
      · rw [e]; exact hbi.2
    · simp [e] at hC
  · intro i s x'
    induction i using Fin.cases with
    | zero =>
      have hz : (Finset.univ : Finset (Hist' a (n+1))).filter
          (fun t => (∀ j : Fin (n+1), j < 0 → s j = t j) ∧ (t 0).1 = x') =
          (Finset.univ : Finset (Hist' a (n+1))).filter (fun t => (t 0).1 = x') := by
        apply Finset.filter_congr
        intro t _
        simp
      have hz2 : (Finset.univ : Finset (Hist' a (n+1))).filter
          (fun t => ∀ j : Fin (n+1), j < 0 → s j = t j) = Finset.univ := by
        apply Finset.filter_true_of_mem
        intro t _ j hj
        exact absurd hj (Fin.not_lt_zero j)
      rw [hz, hz2, hsum, one_mul]
      have hfs : f 0 (fun j => (s j).2) = f 0 (fun _ => none) :=
        hf 0 _ _ (fun j hj => absurd hj (Fin.not_lt_zero j))
      rw [hfs, ← hm x', Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      simp_rw [cat_cyl_zero]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hci : c i = 0
      · simp [hci]
      · by_cases hx : xs i = x'
        · simp [hx, (hV i hci).2.1]
        · simp [hx]
    | succ k =>
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ.filter
        (fun t : Hist' a (n+1) => ∀ j : Fin (n+1), j < k.succ → s j = t j)))]
      simp_rw [← Finset.mul_sum]
      simp_rw [cat_cyl_succ', cat_cyl_succ]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hci : c i = 0
      · simp [hci]
      · by_cases e : s 0 = (xs i, rs i)
        · simp only [e, ite_true]
          rw [(hV i hci).2.2.2 k (tl s) x', mul_assoc]
          congr 3
          have h2 : (s 0).2 = rs i := by rw [e]
          simp only [sub]
          rw [rep_cons s, h2]
        · simp [e]

lemma vis_nonneg {a n : ℕ} (μ : Hist' a n → ℚ) (h : ∀ s, 0 ≤ μ s) (t : Fin n → Option (Fin a)) :
    0 ≤ Vis a n μ t := by
  unfold Vis
  exact Finset.sum_nonneg (fun s _ => h s)

lemma sum_vis {a n : ℕ} (μ : Hist' a n → ℚ) :
    ∑ t, Vis a n μ t = ∑ s, μ s := by
  unfold Vis
  exact Finset.sum_fiberwise Finset.univ (fun s : Hist' a n => fun i => (s i).2) μ

lemma gap_le_two {a n : ℕ} (μ ν : Hist' a n → ℚ) (h1 : ∀ s, 0 ≤ μ s) (h2 : ∀ s, 0 ≤ ν s)
    (s1 : ∑ s, μ s = 1) (s2 : ∑ s, ν s = 1) : Gap a n μ ν ≤ 2 := by
  unfold Gap
  calc ∑ t, |Vis a n μ t - Vis a n ν t| ≤ ∑ t, (Vis a n μ t + Vis a n ν t) := by
        apply Finset.sum_le_sum
        intro t _
        have := vis_nonneg μ h1 t
        have := vis_nonneg ν h2 t
        rw [abs_le]; constructor <;> linarith
    _ = 2 := by rw [Finset.sum_add_distrib, sum_vis, sum_vis, s1, s2]; norm_num

lemma vis_comb {a n : ℕ} {ι : Type} [Fintype ι] (c : ι → ℚ) (g : ι → Hist' a n → ℚ)
    (t : Fin n → Option (Fin a)) :
    Vis a n (fun s => ∑ i, c i * g i s) t = ∑ i, c i * Vis a n (g i) t := by
  unfold Vis
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

lemma gap_comb {a n : ℕ} {ι : Type} [Fintype ι] (c : ι → ℚ) (hc : ∀ i, 0 ≤ c i)
    (g1 g2 : ι → Hist' a n → ℚ) :
    Gap a n (fun s => ∑ i, c i * g1 i s) (fun s => ∑ i, c i * g2 i s) ≤
      ∑ i, c i * Gap a n (g1 i) (g2 i) := by
  unfold Gap
  simp_rw [vis_comb]
  calc ∑ t, |∑ i, c i * Vis a n (g1 i) t - ∑ i, c i * Vis a n (g2 i) t|
      ≤ ∑ t, ∑ i, c i * |Vis a n (g1 i) t - Vis a n (g2 i) t| := by
        apply Finset.sum_le_sum
        intro t _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hc i)]
    _ = ∑ i, c i * ∑ t, |Vis a n (g1 i) t - Vis a n (g2 i) t| := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]

lemma vis_cat {a n : ℕ} (x : Fin a) (r : Option (Fin a)) (m : Hist' a n → ℚ)
    (r' : Option (Fin a)) (t' : Fin n → Option (Fin a)) :
    Vis a (n+1) (Cat a n x r m) (Fin.cons r' t') = if r' = r then Vis a n m t' else 0 := by
  unfold Vis
  rw [Finset.sum_filter, sum_succ]
  have key : ∀ (e : Fin a × Option (Fin a)) (t : Hist' a n),
      ((fun i => ((Fin.cons e t : Hist' a (n+1)) i).2) = (Fin.cons r' t' : Fin (n+1) → Option (Fin a)))
        ↔ (e.2 = r' ∧ (fun i => (t i).2) = t') := by
    intro e t
    have : (fun i => ((Fin.cons e t : Hist' a (n+1)) i).2) =
        (Fin.cons e.2 (fun i => (t i).2) : Fin (n+1) → Option (Fin a)) := by
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp
    rw [this]
    exact Fin.cons_injective2.eq_iff
  simp only [key, cat_cons]
  rw [Finset.sum_eq_single (x, r)]
  · by_cases hr : r' = r
    · subst hr
      simp [Finset.sum_filter]
    · simp [hr, Ne.symm hr]
  · intro b _ hb
    simp [hb]
  · simp

lemma gap_cat_same {a n : ℕ} (x y : Fin a) (r : Option (Fin a)) (m1 m2 : Hist' a n → ℚ) :
    Gap a (n+1) (Cat a n x r m1) (Cat a n y r m2) = Gap a n m1 m2 := by
  unfold Gap
  rw [sum_succ]
  rw [Finset.sum_eq_single r]
  · simp only [vis_cat]
    simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro t _
    simp [vis_cat, hb]
  · simp

def r0f {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) : Option (Fin a) :=
  if ω.1 = ω.2 then some ω.1 else if 0 < z0 ∧ 0 < z1 then none
  else if 0 < h0 then some ω.2 else some ω.1

def r1f {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) : Option (Fin a) :=
  if ω.1 = ω.2 then some ω.2 else if 0 < z0 ∧ 0 < z1 then none
  else if 0 < h0 then some ω.2 else if 0 < h1 then some ω.1 else some ω.2

def Z0f {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) : ℕ :=
  if ω.1 ≠ ω.2 ∧ (0 < z0 ∧ 0 < z1) then z0 - 1 else z0

def Z1f {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) : ℕ :=
  if ω.1 ≠ ω.2 ∧ (0 < z0 ∧ 0 < z1) then z1 - 1 else z1

def H0f {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) : ℕ :=
  if ω.1 ≠ ω.2 ∧ ¬ (0 < z0 ∧ 0 < z1) ∧ 0 < h0 then h0 - 1 else h0

def H1f {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) : ℕ :=
  if ω.1 ≠ ω.2 ∧ ¬ (0 < z0 ∧ 0 < z1) ∧ ¬ (0 < h0) ∧ 0 < h1 then h1 - 1 else h1

lemma step_budget0 {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) :
    Z0f z0 z1 h0 h1 ω + (if r0f z0 z1 h0 h1 ω = none then 1 else 0) ≤ z0 ∧
    H0f z0 z1 h0 h1 ω +
      (if (r0f z0 z1 h0 h1 ω).isSome ∧ r0f z0 z1 h0 h1 ω ≠ some ω.1 then 1 else 0) ≤ h0 := by
  obtain ⟨x, y⟩ := ω
  have hyx : (y = x) ↔ (x = y) := eq_comm
  simp only [Z0f, H0f, r0f]
  by_cases hxy : x = y <;> by_cases e : 0 < z0 ∧ 0 < z1 <;> by_cases k0 : 0 < h0 <;>
    simp [hyx, hxy, e, k0] <;> omega

lemma step_budget1 {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) :
    Z1f z0 z1 h0 h1 ω + (if r1f z0 z1 h0 h1 ω = none then 1 else 0) ≤ z1 ∧
    H1f z0 z1 h0 h1 ω +
      (if (r1f z0 z1 h0 h1 ω).isSome ∧ r1f z0 z1 h0 h1 ω ≠ some ω.2 then 1 else 0) ≤ h1 := by
  obtain ⟨x, y⟩ := ω
  have hyx : (y = x) ↔ (x = y) := eq_comm
  simp only [Z1f, H1f, r1f]
  by_cases hxy : x = y <;> by_cases e : 0 < z0 ∧ 0 < z1 <;> by_cases k0 : 0 < h0 <;>
    by_cases k1 : 0 < h1 <;> simp [hyx, hxy, e, k0, k1] <;> omega

lemma step_same {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) (hxy : ω.1 = ω.2) :
    r0f z0 z1 h0 h1 ω = r1f z0 z1 h0 h1 ω ∧ Z0f z0 z1 h0 h1 ω = z0 ∧ Z1f z0 z1 h0 h1 ω = z1 ∧
      H0f z0 z1 h0 h1 ω = h0 ∧ H1f z0 z1 h0 h1 ω = h1 := by
  simp [r0f, r1f, Z0f, Z1f, H0f, H1f, hxy]

lemma step_diff {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) (hxy : ω.1 ≠ ω.2)
    (hm : 0 < min z0 z1 + h0 + h1) :
    r0f z0 z1 h0 h1 ω = r1f z0 z1 h0 h1 ω ∧
      min (Z0f z0 z1 h0 h1 ω) (Z1f z0 z1 h0 h1 ω) + H0f z0 z1 h0 h1 ω + H1f z0 z1 h0 h1 ω + 1
        = min z0 z1 + h0 + h1 := by
  by_cases e : 0 < z0 ∧ 0 < z1 <;> by_cases k0 : 0 < h0 <;> by_cases k1 : 0 < h1 <;>
    simp [r0f, r1f, Z0f, Z1f, H0f, H1f, hxy, e, k0, k1] <;> omega

lemma step_fail {a : ℕ} (z0 z1 h0 h1 : ℕ) (ω : Fin a × Fin a) (hxy : ω.1 ≠ ω.2)
    (hm : ¬ 0 < min z0 z1 + h0 + h1) : min z0 z1 + h0 + h1 = 0 := by omega

lemma couple_zero (a q : ℕ) (p₀ p₁ : Fin q → Fin a → ℚ) (d : ℚ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (z0 z1 h0 h1 : ℕ) (f : Fin 0 → (Fin 0 → Option (Fin a)) → Fin q) :
    ∃ μ ν : Hist' a 0 → ℚ, Valid a q 0 z0 h0 p₀ f μ ∧ Valid a q 0 z1 h1 p₁ f ν ∧
      Gap a 0 μ ν ≤ 2 * Tail 0 d (min z0 z1 + h0 + h1) := by
  have hv : ∀ (z h : ℕ) (p : Fin q → Fin a → ℚ),
      Valid a q 0 z h p f (fun _ => 1) := by
    intro z h p
    refine ⟨fun _ => zero_le_one, ?_, ?_, ?_⟩
    · simp
    · intro s _
      simp [Legal]
    · intro i
      exact i.elim0
  refine ⟨fun _ => 1, fun _ => 1, hv _ _ _, hv _ _ _, ?_⟩
  have : Gap a 0 (fun _ => 1) (fun _ => 1) = 0 := by simp [Gap]
  rw [this]
  have := tail_nonneg 0 (min z0 z1 + h0 + h1) d hd0 hd1
  linarith

lemma sum_diag_filter (a : ℕ) (g : Fin a → Fin a → ℚ) (x : Fin a) :
    ∑ ω ∈ (Finset.univ : Finset (Fin a × Fin a)).filter (fun ω => ω.1 = x), g ω.1 ω.2 =
      ∑ y, g x y := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp

lemma sum_diag_filter2 (a : ℕ) (g : Fin a → Fin a → ℚ) (y : Fin a) :
    ∑ ω ∈ (Finset.univ : Finset (Fin a × Fin a)).filter (fun ω => ω.2 = y), g ω.1 ω.2 =
      ∑ x, g x y := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp

lemma final_arith (n m : ℕ) (d : ℚ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (S D : ℚ) (hSD : S + D = 1)
    (hD0 : 0 ≤ D) (hDd : D ≤ d) :
    2 * Tail n d m * S + 2 * (if 0 < m then Tail n d (m-1) else 1) * D ≤
      2 * Tail (n+1) d m := by
  have hS : S = 1 - D := by linarith
  subst hS
  rcases m with _ | m'
  · have h1 := tail_le_one n 0 d hd0 hd1
    have h2 := tail_succ_zero n d hd0 hd1
    simp only [lt_self_iff_false, if_false]
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_right hDd (sub_nonneg.mpr h1)]
  · have h1 := tail_anti n m' d hd0 hd1
    have h2 := tail_succ n m' d
    simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel]
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_right hDd (sub_nonneg.mpr h1)]

lemma cat_nonneg {a n : ℕ} (x : Fin a) (r : Option (Fin a)) (m : Hist' a n → ℚ)
    (h : ∀ s, 0 ≤ m s) : ∀ s, 0 ≤ Cat a n x r m s := by
  intro s
  unfold Cat
  split_ifs
  · exact h _
  · exact le_rfl

lemma couple_succ (a q n : ℕ) (p₀ p₁ : Fin q → Fin a → ℚ) (d : ℚ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : ∀ u, (∀ x, 0 ≤ p₀ u x ∧ 0 ≤ p₁ u x) ∧ ∑ x, p₀ u x = 1 ∧ ∑ x, p₁ u x = 1 ∧
      ∑ x, |p₀ u x - p₁ u x| ≤ 2 * d)
    (ih : ∀ (z0 z1 h0 h1 : ℕ) (f : Fin n → (Fin n → Option (Fin a)) → Fin q), Causal a q n f →
      ∃ μ ν : Hist' a n → ℚ, Valid a q n z0 h0 p₀ f μ ∧ Valid a q n z1 h1 p₁ f ν ∧
        Gap a n μ ν ≤ 2 * Tail n d (min z0 z1 + h0 + h1))
    (z0 z1 h0 h1 : ℕ) (f : Fin (n+1) → (Fin (n+1) → Option (Fin a)) → Fin q)
    (hf : Causal a q (n+1) f) :
    ∃ μ ν : Hist' a (n+1) → ℚ, Valid a q (n+1) z0 h0 p₀ f μ ∧ Valid a q (n+1) z1 h1 p₁ f ν ∧
      Gap a (n+1) μ ν ≤ 2 * Tail (n+1) d (min z0 z1 + h0 + h1) := by
  choose! Mμ Mν hM using ih
  set u := f 0 (fun _ => none) with hu
  obtain ⟨hpos, hs0, hs1, hl1⟩ := hp u
  obtain ⟨γ, hγ0, hγ1, hγ2, hγd⟩ := max_coupling a (p₀ u) (p₁ u) d
    (fun x => (hpos x).1) (fun x => (hpos x).2) hs0 hs1 hl1
  let c : Fin a × Fin a → ℚ := fun ω => γ ω.1 ω.2
  let M0 : Fin a × Fin a → Hist' a n → ℚ := fun ω =>
    Mμ (Z0f z0 z1 h0 h1 ω) (Z1f z0 z1 h0 h1 ω) (H0f z0 z1 h0 h1 ω) (H1f z0 z1 h0 h1 ω)
      (sub f (r0f z0 z1 h0 h1 ω))
  let M1 : Fin a × Fin a → Hist' a n → ℚ := fun ω =>
    Mν (Z0f z0 z1 h0 h1 ω) (Z1f z0 z1 h0 h1 ω) (H0f z0 z1 h0 h1 ω) (H1f z0 z1 h0 h1 ω)
      (sub f (r1f z0 z1 h0 h1 ω))
  have hV0 : ∀ ω, Valid a q n (Z0f z0 z1 h0 h1 ω) (H0f z0 z1 h0 h1 ω) p₀
      (sub f (r0f z0 z1 h0 h1 ω)) (M0 ω) := fun ω =>
    (hM _ _ _ _ _ (causal_sub f hf _)).1
  have hV1 : ∀ ω, Valid a q n (Z1f z0 z1 h0 h1 ω) (H1f z0 z1 h0 h1 ω) p₁
      (sub f (r1f z0 z1 h0 h1 ω)) (M1 ω) := fun ω =>
    (hM _ _ _ _ _ (causal_sub f hf _)).2.1
  have hc : ∀ ω, 0 ≤ c ω := fun ω => hγ0 _ _
  have vμ := valid_glue a q n z0 h0 p₀ f hf (Fin a × Fin a) c (fun ω => ω.1)
    (r0f z0 z1 h0 h1) M0 (Z0f z0 z1 h0 h1) (H0f z0 z1 h0 h1) hc (fun ω _ => hV0 ω)
    (fun ω _ => step_budget0 z0 z1 h0 h1 ω)
    (fun x => by
      rw [sum_diag_filter a γ x, hγ1 x]) (hs0)
  have vν := valid_glue a q n z1 h1 p₁ f hf (Fin a × Fin a) c (fun ω => ω.2)
    (r1f z0 z1 h0 h1) M1 (Z1f z0 z1 h0 h1) (H1f z0 z1 h0 h1) hc (fun ω _ => hV1 ω)
    (fun ω _ => step_budget1 z0 z1 h0 h1 ω)
    (fun y => by
      rw [sum_diag_filter2 a γ y, hγ2 y]) (hs1)
  refine ⟨_, _, vμ, vν, ?_⟩
  refine (gap_comb c hc (fun ω => Cat a n ω.1 (r0f z0 z1 h0 h1 ω) (M0 ω))
    (fun ω => Cat a n ω.2 (r1f z0 z1 h0 h1 ω) (M1 ω))).trans ?_
  let T : ℚ := Tail n d (min z0 z1 + h0 + h1)
  let T' : ℚ := if 0 < min z0 z1 + h0 + h1 then Tail n d (min z0 z1 + h0 + h1 - 1) else 1
  have hB : ∀ ω : Fin a × Fin a,
      Gap a (n+1) (Cat a n ω.1 (r0f z0 z1 h0 h1 ω) (M0 ω))
        (Cat a n ω.2 (r1f z0 z1 h0 h1 ω) (M1 ω)) ≤
      if ω.1 = ω.2 then 2 * T else 2 * T' := by
    intro ω
    by_cases hxy : ω.1 = ω.2
    · obtain ⟨hr, hz0, hz1, hh0, hh1⟩ := step_same z0 z1 h0 h1 ω hxy
      simp only [hxy, if_true]
      simp only [M0, M1]
      rw [hr, hz0, hz1, hh0, hh1, gap_cat_same]
      exact (hM z0 z1 h0 h1 _ (causal_sub f hf _)).2.2
    · by_cases hm : 0 < min z0 z1 + h0 + h1
      · obtain ⟨hr, hmm⟩ := step_diff z0 z1 h0 h1 ω hxy hm
        simp only [hxy, if_false]
        have hT' : T' = Tail n d (min z0 z1 + h0 + h1 - 1) := by simp [T', hm]
        rw [hT']
        have hmm' : min (Z0f z0 z1 h0 h1 ω) (Z1f z0 z1 h0 h1 ω) + H0f z0 z1 h0 h1 ω +
            H1f z0 z1 h0 h1 ω = min z0 z1 + h0 + h1 - 1 := by omega
        have h3 := (hM (Z0f z0 z1 h0 h1 ω) (Z1f z0 z1 h0 h1 ω) (H0f z0 z1 h0 h1 ω)
          (H1f z0 z1 h0 h1 ω) (sub f (r1f z0 z1 h0 h1 ω)) (causal_sub f hf _)).2.2
        rw [hmm'] at h3
        simp only [M0, M1]
        rw [hr, gap_cat_same]
        exact h3
      · have hT' : T' = 1 := by simp [T', hm]
        simp only [hxy, if_false]
        rw [hT']
        have v0 := (hV0 ω)
        have v1 := (hV1 ω)
        have := gap_le_two (Cat a n ω.1 (r0f z0 z1 h0 h1 ω) (M0 ω))
          (Cat a n ω.2 (r1f z0 z1 h0 h1 ω) (M1 ω)) (cat_nonneg _ _ _ v0.1)
          (cat_nonneg _ _ _ v1.1) (by rw [sum_cat]; exact v0.2.1)
          (by rw [sum_cat]; exact v1.2.1)
        linarith
  calc ∑ ω : Fin a × Fin a, c ω * Gap a (n+1) (Cat a n ω.1 (r0f z0 z1 h0 h1 ω) (M0 ω))
        (Cat a n ω.2 (r1f z0 z1 h0 h1 ω) (M1 ω))
      ≤ ∑ ω : Fin a × Fin a, c ω * (if ω.1 = ω.2 then 2 * T else 2 * T') := by
        apply Finset.sum_le_sum
        intro ω _
        exact mul_le_mul_of_nonneg_left (hB ω) (hc ω)
    _ = 2 * T * (∑ x, γ x x) + 2 * T' *
          (∑ x, ∑ y, if x = y then 0 else γ x y) := by
        rw [Fintype.sum_prod_type]
        simp only [c]
        have e : ∀ x y : Fin a, γ x y * (if x = y then 2 * T else 2 * T') =
            (if x = y then 2 * T * γ x y else 0) +
              2 * T' * (if x = y then 0 else γ x y) := by
          intro x y
          by_cases hxy : x = y
          · simp [hxy]; ring
          · simp [hxy]; ring
        simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
        simp [Finset.mul_sum]
    _ ≤ 2 * Tail (n+1) d (min z0 z1 + h0 + h1) := by
        have hD0 : 0 ≤ ∑ x, ∑ y, (if x = y then (0:ℚ) else γ x y) :=
          Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => by
            split_ifs
            · exact le_rfl
            · exact hγ0 _ _))
        have hSD : (∑ x, γ x x) + (∑ x, ∑ y, if x = y then (0:ℚ) else γ x y) = 1 := by
          rw [← Finset.sum_add_distrib]
          have : ∀ x, γ x x + ∑ y, (if x = y then (0:ℚ) else γ x y) = p₀ u x := by
            intro x
            rw [← hγ1 x]
            have h2 : ∑ y, (if x = y then (0:ℚ) else γ x y) + γ x x = ∑ y, γ x y := by
              have h3 : ∑ y, γ x y = ∑ y, ((if x = y then γ x y else 0) +
                  (if x = y then (0:ℚ) else γ x y)) := by
                apply Finset.sum_congr rfl
                intro y _
                by_cases hxy : x = y <;> simp [hxy]
              rw [h3, Finset.sum_add_distrib, Finset.sum_ite_eq]
              simp [add_comm]
            linarith
          simp_rw [this]
          exact hs0
        exact final_arith n _ d hd0 hd1 _ _ hSD hD0 hγd

lemma couple_main (a q : ℕ) (p₀ p₁ : Fin q → Fin a → ℚ) (d : ℚ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : ∀ u, (∀ x, 0 ≤ p₀ u x ∧ 0 ≤ p₁ u x) ∧ ∑ x, p₀ u x = 1 ∧ ∑ x, p₁ u x = 1 ∧
      ∑ x, |p₀ u x - p₁ u x| ≤ 2 * d) (n : ℕ) :
    ∀ (z0 z1 h0 h1 : ℕ) (f : Fin n → (Fin n → Option (Fin a)) → Fin q), Causal a q n f →
      ∃ μ ν : Hist' a n → ℚ, Valid a q n z0 h0 p₀ f μ ∧ Valid a q n z1 h1 p₁ f ν ∧
        Gap a n μ ν ≤ 2 * Tail n d (min z0 z1 + h0 + h1) := by
  induction n with
  | zero => intro z0 z1 h0 h1 f _; exact couple_zero a q p₀ p₁ d hd0 hd1 z0 z1 h0 h1 f
  | succ n ih => intro z0 z1 h0 h1 f hf; exact couple_succ a q n p₀ p₁ d hd0 hd1 hp ih z0 z1 h0 h1 f hf

end PEqualNP.Outside.L_lib_1923

theorem PEqualNP.Outside.L_lib_1923 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ a q n z h : Nat,
  let X := Fin a
  let Query := Fin q
  let Obs := Option X
  let Trace := Fin n → Obs
  let Hist := Fin n → X × Obs
  let rep := fun (s : Hist) (i : Fin n) => (s i).2
  let agrees := fun (i : Fin n) (s t : Hist) => ∀ j : Fin n, j < i → s j = t j
  let legalReport := fun (s : Hist) =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => rep s i = none)).card ≤ z ∧
    ((Finset.univ : Finset (Fin n)).filter (fun i =>
      (rep s i).isSome ∧ rep s i ≠ some (s i).1)).card ≤ h
  let Policy := Fin n → Trace → Query
  let causal := fun (f : Policy) => ∀ (i : Fin n) (s t : Trace),
    (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
  let valid := fun (p : Query → X → ℚ) (f : Policy) (μ : Hist → ℚ) =>
    (∀ s, 0 ≤ μ s) ∧ Finset.univ.sum μ = 1 ∧ (∀ s, μ s ≠ 0 → legalReport s) ∧
    ∀ (i : Fin n) (s : Hist) (x : X),
      ((Finset.univ : Finset Hist).filter (fun t => agrees i s t ∧ (t i).1 = x)).sum μ =
        ((Finset.univ : Finset Hist).filter (agrees i s)).sum μ * p (f i (rep s)) x
  ∀ (p₀ p₁ : Query → X → ℚ) (d : ℚ), 0 ≤ d → d ≤ 1 →
  (∀ u, (∀ x, 0 ≤ p₀ u x ∧ 0 ≤ p₁ u x) ∧
    Finset.univ.sum (p₀ u) = 1 ∧ Finset.univ.sum (p₁ u) = 1 ∧
    (Finset.univ.sum (fun x => |p₀ u x - p₁ u x|)) ≤ 2*d) →
  ∀ f : Policy, causal f →
  let visible := fun (μ : Hist → ℚ) (t : Trace) =>
    ((Finset.univ : Finset Hist).filter (fun s => rep s = t)).sum μ
  let gap := fun (μ ν : Hist → ℚ) =>
    Finset.univ.sum (fun t => |visible μ t - visible ν t|)
  let tail := ((Finset.range (n+1)).filter (fun k => z+2*h < k)).sum
    (fun k => (n.choose k : ℚ)*d^k*(1-d)^(n-k))
  (∃ μ ν : Hist → ℚ, valid p₀ f μ ∧ valid p₁ f ν ∧ gap μ ν ≤ 2*tail) ∧
  ((∃ x : X, ∀ u, p₀ u x = 0 ∧ p₁ u x = d) →
    ∀ μ ν : Hist → ℚ, valid p₀ f μ → valid p₁ f ν → 2*tail ≤ gap μ ν)
  ) := by
  intro a q n z h X Query Obs Trace Hist rep agrees legalReport Policy causal valid p₀ p₁ d hd0 hd1 hp f hf visible gap tail
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, ν, h1, h2, h3⟩ := PEqualNP.Outside.L_lib_1923.couple_main a q p₀ p₁ d hd0 hd1 hp n z z h h f hf
    have e : min z z + h + h = z + 2 * h := by omega
    rw [e] at h3
    refine ⟨μ, ν, ?_, ?_, ?_⟩
    · convert h1; simp only [valid, legalReport, agrees, rep, PEqualNP.Outside.L_lib_1923.Valid, PEqualNP.Outside.L_lib_1923.Legal]; congr!
    · convert h2; simp only [valid, legalReport, agrees, rep, PEqualNP.Outside.L_lib_1923.Valid, PEqualNP.Outside.L_lib_1923.Legal]; congr!
    · convert h3
      · simp only [gap, visible, rep, PEqualNP.Outside.L_lib_1923.Gap, PEqualNP.Outside.L_lib_1923.Vis]; congr!
      · simp only [tail, PEqualNP.Outside.L_lib_1923.Tail]; congr!
  · intro hx μ ν hμ hν
    have hlb := PEqualNP.Outside.L_lib_1923.lower_bound a q n z h p₀ p₁ d f hx μ ν (by convert hμ; simp only [valid, legalReport, agrees, rep, PEqualNP.Outside.L_lib_1923.Valid, PEqualNP.Outside.L_lib_1923.Legal]; congr!) (by convert hν; simp only [valid, legalReport, agrees, rep, PEqualNP.Outside.L_lib_1923.Valid, PEqualNP.Outside.L_lib_1923.Legal]; congr!)
    have hg : gap μ ν = PEqualNP.Outside.L_lib_1923.Gap a n μ ν := by
      simp only [gap, visible, rep, PEqualNP.Outside.L_lib_1923.Gap, PEqualNP.Outside.L_lib_1923.Vis]
      congr!
    rw [hg]
    convert hlb
    simp only [tail, PEqualNP.Outside.L_lib_1923.Tail]
    congr!
