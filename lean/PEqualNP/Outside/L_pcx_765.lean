import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_765

open MvPolynomial PEqualNP.ProofComplexity

section NonColorableConstraints

lemma valid_coloring_of_r_zero (k : ℕ) :
    ∃ f : Fin (0 * k + 1) → ZMod 3, ∀ u v, (genMycielski k 0).Adj u v → f u ≠ f v := by
  refine ⟨fun _ => 0, fun u v huv => ?_⟩
  have hne : u ≠ v := huv.ne
  have heq : u = v := Fin.ext (by omega)
  exact (hne heq).elim

lemma valid_coloring_of_k_zero (r : ℕ) :
    ∃ f : Fin (r * 0 + 1) → ZMod 3, ∀ u v, (genMycielski 0 r).Adj u v → f u ≠ f v := by
  refine ⟨fun _ => 0, fun u v huv => ?_⟩
  have hne : u ≠ v := huv.ne
  have heq : u = v := Fin.ext (by omega)
  exact (hne heq).elim

lemma valid_coloring_of_k_one (r : ℕ) :
    ∃ f : Fin (r * 1 + 1) → ZMod 3, ∀ u v, (genMycielski 1 r).Adj u v → f u ≠ f v := by
  refine ⟨fun v => if v.val % 2 = 0 then 0 else 1, fun u v huv => ?_⟩
  change genMycielskiAdj 1 r u v at huv
  unfold genMycielskiAdj at huv
  rcases huv with ⟨hne, h1 | h2 | h3⟩
  · exfalso
    apply hne
    exact Fin.ext (by omega)
  · rcases h2 with ⟨_, _, hdiv, _⟩
    have hpar : u.val % 2 ≠ v.val % 2 := by omega
    by_cases hu : u.val % 2 = 0
    · have hv : v.val % 2 ≠ 0 := by omega
      simp [hu, hv]
    · have hv : v.val % 2 = 0 := by omega
      simp [hu, hv]
  · rcases h3 with ⟨hu, _, hv⟩ | ⟨hv, _, hu⟩
    · have hpar : u.val % 2 ≠ v.val % 2 := by omega
      by_cases h0 : u.val % 2 = 0
      · have h1 : v.val % 2 ≠ 0 := by omega
        simp [h0, h1]
      · have h1 : v.val % 2 = 0 := by omega
        simp [h0, h1]
    · have hpar : u.val % 2 ≠ v.val % 2 := by omega
      by_cases h0 : u.val % 2 = 0
      · have h1 : v.val % 2 ≠ 0 := by omega
        simp [h0, h1]
      · have h1 : v.val % 2 = 0 := by omega
        simp [h0, h1]

lemma cycleAdj_parity_ne {k a b : ℕ} (heven : k % 2 = 0)
    (ha : a < k) (hb : b < k) (h : cycleAdj k a b) : a % 2 ≠ b % 2 := by
  unfold cycleAdj at h
  rcases h with h1 | h2
  · by_cases hlt : a + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have heq : a + 1 = k := by omega
      rw [heq, Nat.mod_self] at h1; omega
  · by_cases hlt : b + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have heq : b + 1 = k := by omega
      rw [heq, Nat.mod_self] at h2; omega

lemma valid_coloring_of_even {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (heven : k % 2 = 0) :
    ∃ f : Fin (r * k + 1) → ZMod 3, ∀ u v, (genMycielski k r).Adj u v → f u ≠ f v := by
  refine ⟨fun v => if v.val = r * k then 0 else if (v.val % k) % 2 = 0 then 1 else 2,
    fun u v huv => ?_⟩
  change genMycielskiAdj k r u v at huv
  unfold genMycielskiAdj at huv
  dsimp only
  rcases huv with ⟨_, h1 | h2 | h3⟩
  · rcases h1 with ⟨hu, hv, hadj⟩
    have hrk : k ≤ r * k := Nat.le_mul_of_pos_left k (by omega)
    have hu' : u.val ≠ r * k := by omega
    have hv' : v.val ≠ r * k := by omega
    have hpar := cycleAdj_parity_ne heven hu hv hadj
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
    simp only [hu', hv', ite_false]
    by_cases hp : u.val % 2 = 0
    · have hq : v.val % 2 ≠ 0 := by omega
      simp [hp, hq]; decide
    · have hq : v.val % 2 = 0 := by omega
      simp [hp, hq]; decide
  · rcases h2 with ⟨hu, hv, _, hadj⟩
    have hu' : u.val ≠ r * k := by omega
    have hv' : v.val ≠ r * k := by omega
    have hpar := cycleAdj_parity_ne heven (Nat.mod_lt u.val (by omega))
      (Nat.mod_lt v.val (by omega)) hadj
    simp only [hu', hv', ite_false]
    by_cases hp : (u.val % k) % 2 = 0
    · have hq : (v.val % k) % 2 ≠ 0 := by omega
      simp [hp, hq]; decide
    · have hq : (v.val % k) % 2 = 0 := by omega
      simp [hp, hq]; decide
  · rcases h3 with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
    · have hv' : v.val ≠ r * k := by omega
      simp only [hu, hv', ite_true, ite_false]
      split_ifs <;> decide
    · have hu' : u.val ≠ r * k := by omega
      simp only [hu', hv, ite_true, ite_false]
      split_ifs <;> decide

lemma non_colorable_params {r k : ℕ}
    (hno : ¬ ∃ f : Fin (r * k + 1) → ZMod 3, ∀ u v, (genMycielski k r).Adj u v → f u ≠ f v) :
    1 ≤ r ∧ 3 ≤ k ∧ k % 2 = 1 := by
  have hr : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst hr0
    exact hno (valid_coloring_of_r_zero k)
  have hk0 : k ≠ 0 := by
    intro h; subst h; exact hno (valid_coloring_of_k_zero r)
  have hk1 : k ≠ 1 := by
    intro h; subst h; exact hno (valid_coloring_of_k_one r)
  have hk2 : 2 ≤ k := by omega
  have hodd : k % 2 = 1 := by
    by_contra h
    have hev : k % 2 = 0 := by omega
    exact hno (valid_coloring_of_even hr hk2 hev)
  exact ⟨hr, by omega, hodd⟩

end NonColorableConstraints

section TransitionBipartition

def stepZ (a b : ZMod 3) : ℤ :=
  if b = a + 1 then 1 else if b = a + 2 then -1 else 0

lemma stepZ_skew : ∀ a b : ZMod 3, stepZ a b + stepZ b a = 0 := by decide

lemma stepZ_odd : ∀ a b : ZMod 3, a ≠ b → stepZ a b % 2 = 1 := by decide

lemma stepZ_four_cycle : ∀ a b c d : ZMod 3,
    a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    stepZ a b + stepZ b c + stepZ c d + stepZ d a = 0 := by decide

lemma zmod3_neg_of_ne : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → b = -a := by decide

lemma zmod3_ne_neg_self : ∀ x : ZMod 3, x ≠ 0 → x ≠ -1 * x := by decide

lemma zmod3_cases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

def colValid (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ZMod 3) : Prop :=
  a ⟨r - 1, by omega⟩ ≠ 0

def transAdj (r : ℕ) (hr : 1 ≤ r) (a b : Fin r → ZMod 3) : Prop :=
  colValid r hr a ∧ colValid r hr b ∧
  a ⟨0, by omega⟩ ≠ b ⟨0, by omega⟩ ∧
  ∀ t : ℕ, (ht : t + 1 < r) →
    a ⟨t, by omega⟩ ≠ b ⟨t + 1, ht⟩ ∧ a ⟨t + 1, ht⟩ ≠ b ⟨t, by omega⟩

def transGraph (r : ℕ) (hr : 1 ≤ r) : SimpleGraph (Fin r → ZMod 3) where
  Adj := transAdj r hr
  symm := ⟨fun _ _ ⟨hva, hvb, h0, hcross⟩ =>
    ⟨hvb, hva, h0.symm, fun t ht => ⟨(hcross t ht).2.symm, (hcross t ht).1.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨_, _, h0, _⟩ => h0 rfl⟩

lemma sum_stepZ_odd {L : ℕ} [NeZero L] (hL : L % 2 = 1) (f : ZMod L → ℤ)
    (hf : ∀ i : ZMod L, f i % 2 = 1) :
    (∑ i : ZMod L, f i) % 2 = 1 := by
  have hmod : ∀ s : Finset (ZMod L), (∑ i ∈ s, f i) % 2 = (s.card : ℤ) % 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
      have hfx := hf x
      push_cast
      omega
  rw [hmod Finset.univ, Finset.card_univ, ZMod.card L]
  omega

lemma no_odd_closed_walk (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ZMod 3)
    (p : (transGraph r hr).Walk a a) : p.length % 2 = 0 := by
  by_contra hnot
  have hodd : p.length % 2 = 1 := by omega
  set L := p.length
  have hLne1 : L ≠ 1 := by
    intro h1
    have hadj0 := p.adj_getVert_succ (by omega : 0 < L)
    have hg0 : p.getVert 0 = a := SimpleGraph.Walk.getVert_zero p
    have hg1 : p.getVert 1 = a := by rw [← h1]; exact SimpleGraph.Walk.getVert_length p
    rw [hg0, hg1] at hadj0
    exact (transGraph r hr).loopless.irrefl a hadj0
  have hLge2 : 2 ≤ L := by omega
  have : NeZero L := ⟨by omega⟩
  let s : ZMod L → Fin r → ZMod 3 := fun i => p.getVert i.val
  have hadj : ∀ i : ZMod L, (transGraph r hr).Adj (s i) (s (i + 1)) := by
    intro i
    have hi : i.val < L := ZMod.val_lt i
    have hstep := p.adj_getVert_succ hi
    have h1mod : (1 : ZMod L).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases hlast : i.val + 1 < L
    · have hval : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, h1mod, Nat.mod_eq_of_lt hlast]
      simpa [s, hval] using hstep
    · have heq : i.val + 1 = L := by omega
      have hval : (i + 1).val = 0 := by
        rw [ZMod.val_add, h1mod, heq, Nat.mod_self]
      have hgetL : p.getVert L = p.getVert 0 := by
        rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      have hstep' : (transGraph r hr).Adj (p.getVert i.val) (p.getVert 0) := by
        rw [heq, hgetL] at hstep; exact hstep
      simpa [s, hval] using hstep'
  by_cases hr1 : r = 1
  · subst hr1
    let z0 : Fin 1 := ⟨0, by omega⟩
    have hne0 : ∀ i : ZMod L, s i z0 ≠ 0 := fun i => (hadj i).1
    have hne : ∀ i : ZMod L, s i z0 ≠ s (i + 1) z0 := fun i => (hadj i).2.2.1
    have hneg : ∀ i : ZMod L, s (i + 1) z0 = -s i z0 := fun i =>
      zmod3_neg_of_ne (s i z0) (s (i + 1) z0) (hne0 i) (hne0 (i + 1)) (hne i)
    have hpow : ∀ n : ℕ, s (n : ZMod L) z0 = (-1 : ZMod 3) ^ n * s 0 z0 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, hneg, ih, pow_succ]
        ring
    have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
    have hfinal := hpow L
    rw [hL0] at hfinal
    have hneg1 : (-1 : ZMod 3) ^ L = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
    rw [hneg1] at hfinal
    exact zmod3_ne_neg_self (s 0 z0) (hne0 0) hfinal
  · have hr2 : 2 ≤ r := by omega
    let wBase : ℤ := ∑ i : ZMod L, stepZ (s i ⟨0, by omega⟩) (s (i + 1) ⟨0, by omega⟩)
    let wLev : (t : ℕ) → t + 1 < r → ℤ := fun t ht =>
      ∑ i : ZMod L,
        (stepZ (s i ⟨t, by omega⟩) (s (i + 1) ⟨t + 1, ht⟩) +
         stepZ (s (i + 1) ⟨t + 1, ht⟩) (s (i + 2) ⟨t, by omega⟩))
    have hwBase_odd : wBase % 2 = 1 :=
      sum_stepZ_odd hodd _ (fun i => stepZ_odd _ _ (hadj i).2.2.1)
    have hw0 : wLev 0 (by omega) = 2 * wBase := by
      have hterm : ∀ i : ZMod L,
          stepZ (s i ⟨0, by omega⟩) (s (i + 1) ⟨1, by omega⟩) +
          stepZ (s (i + 1) ⟨1, by omega⟩) (s (i + 2) ⟨0, by omega⟩) =
          stepZ (s i ⟨0, by omega⟩) (s (i + 1) ⟨0, by omega⟩) +
          stepZ (s (i + 1) ⟨0, by omega⟩) (s (i + 2) ⟨0, by omega⟩) := by
        intro i
        have h12 : i + 1 + 1 = i + 2 := by ring
        have he1 : s i ⟨0, by omega⟩ ≠ s (i + 1) ⟨0, by omega⟩ := (hadj i).2.2.1
        have he2 : s (i + 1) ⟨0, by omega⟩ ≠ s (i + 2) ⟨0, by omega⟩ := by
          rw [← h12]; exact (hadj (i + 1)).2.2.1
        have he3 : s (i + 2) ⟨0, by omega⟩ ≠ s (i + 1) ⟨1, by omega⟩ := by
          rw [← h12]; exact ((hadj (i + 1)).2.2.2 0 (by omega)).2.symm
        have he4 : s (i + 1) ⟨1, by omega⟩ ≠ s i ⟨0, by omega⟩ :=
          ((hadj i).2.2.2 0 (by omega)).1.symm
        have h4 := stepZ_four_cycle _ _ _ _ he1 he2 he3 he4
        have hs1 := stepZ_skew (s (i + 1) ⟨1, by omega⟩) (s (i + 2) ⟨0, by omega⟩)
        have hs2 := stepZ_skew (s i ⟨0, by omega⟩) (s (i + 1) ⟨1, by omega⟩)
        linarith
      calc wLev 0 (by omega)
          = ∑ i : ZMod L, (stepZ (s i ⟨0, by omega⟩) (s (i + 1) ⟨0, by omega⟩) +
              stepZ (s (i + 1) ⟨0, by omega⟩) (s (i + 2) ⟨0, by omega⟩)) := by
            refine Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (∑ i : ZMod L, stepZ (s i ⟨0, by omega⟩) (s (i + 1) ⟨0, by omega⟩)) +
            (∑ i : ZMod L, stepZ (s (i + 1) ⟨0, by omega⟩) (s (i + 2) ⟨0, by omega⟩)) :=
            Finset.sum_add_distrib
        _ = wBase + wBase := by
            congr 1
            have hshift := Equiv.sum_comp (Equiv.addRight (1 : ZMod L))
              (fun i : ZMod L => stepZ (s i ⟨0, by omega⟩) (s (i + 1) ⟨0, by omega⟩))
            simpa [add_assoc, show (1 : ZMod L) + 1 = 2 by ring] using hshift
        _ = 2 * wBase := by ring
    have hw_step : ∀ (t : ℕ) (ht : t + 2 < r),
        wLev t (by omega) = wLev (t + 1) ht := by
      intro t ht
      have hterm : ∀ i : ZMod L,
          stepZ (s (i + 1) ⟨t + 1, by omega⟩) (s (i + 2) ⟨t, by omega⟩) +
          stepZ (s (i + 2) ⟨t, by omega⟩) (s (i + 3) ⟨t + 1, by omega⟩) =
          stepZ (s (i + 1) ⟨t + 1, by omega⟩) (s (i + 2) ⟨t + 2, ht⟩) +
          stepZ (s (i + 2) ⟨t + 2, ht⟩) (s (i + 3) ⟨t + 1, by omega⟩) := by
        intro i
        have h12 : i + 1 + 1 = i + 2 := by ring
        have h23 : i + 2 + 1 = i + 3 := by ring
        have he1 : s (i + 1) ⟨t + 1, by omega⟩ ≠ s (i + 2) ⟨t, by omega⟩ := by
          rw [← h12]; exact ((hadj (i + 1)).2.2.2 t (by omega)).2
        have he2 : s (i + 2) ⟨t, by omega⟩ ≠ s (i + 3) ⟨t + 1, by omega⟩ := by
          rw [← h23]; exact ((hadj (i + 2)).2.2.2 t (by omega)).1
        have he3 : s (i + 3) ⟨t + 1, by omega⟩ ≠ s (i + 2) ⟨t + 2, ht⟩ := by
          rw [← h23]; exact ((hadj (i + 2)).2.2.2 (t + 1) ht).2.symm
        have he4 : s (i + 2) ⟨t + 2, ht⟩ ≠ s (i + 1) ⟨t + 1, by omega⟩ := by
          rw [← h12]; exact ((hadj (i + 1)).2.2.2 (t + 1) ht).1.symm
        have h4 := stepZ_four_cycle _ _ _ _ he1 he2 he3 he4
        have hs1 := stepZ_skew (s (i + 2) ⟨t + 2, ht⟩) (s (i + 3) ⟨t + 1, by omega⟩)
        have hs2 := stepZ_skew (s (i + 1) ⟨t + 1, by omega⟩) (s (i + 2) ⟨t + 2, ht⟩)
        linarith
      have hLHS : ∑ i : ZMod L,
          (stepZ (s (i + 1) ⟨t + 1, by omega⟩) (s (i + 2) ⟨t, by omega⟩) +
           stepZ (s (i + 2) ⟨t, by omega⟩) (s (i + 3) ⟨t + 1, by omega⟩)) = wLev t (by omega) := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ i : ZMod L, stepZ (s (i + 2) ⟨t, by omega⟩) (s (i + 3) ⟨t + 1, by omega⟩)) =
            ∑ i : ZMod L, stepZ (s i ⟨t, by omega⟩) (s (i + 1) ⟨t + 1, by omega⟩) := by
          have hs := Equiv.sum_comp (Equiv.addRight (2 : ZMod L))
            (fun i : ZMod L => stepZ (s i ⟨t, by omega⟩) (s (i + 1) ⟨t + 1, by omega⟩))
          simpa [add_assoc, show (2 : ZMod L) + 1 = 3 by ring] using hs
        rw [h1, add_comm, ← Finset.sum_add_distrib]
      have hRHS : ∑ i : ZMod L,
          (stepZ (s (i + 1) ⟨t + 1, by omega⟩) (s (i + 2) ⟨t + 2, ht⟩) +
           stepZ (s (i + 2) ⟨t + 2, ht⟩) (s (i + 3) ⟨t + 1, by omega⟩)) = wLev (t + 1) ht := by
        have hs := Equiv.sum_comp (Equiv.addRight (1 : ZMod L))
          (fun i : ZMod L =>
            stepZ (s i ⟨t + 1, by omega⟩) (s (i + 1) ⟨t + 2, ht⟩) +
            stepZ (s (i + 1) ⟨t + 2, ht⟩) (s (i + 2) ⟨t + 1, by omega⟩))
        simpa [add_assoc, show (1 : ZMod L) + 1 = 2 by ring,
               show (1 : ZMod L) + 2 = 3 by ring] using hs
      rw [← hLHS, ← hRHS]
      exact Finset.sum_congr rfl (fun i _ => hterm i)
    have hw_const : ∀ (t : ℕ) (ht : t + 1 < r), wLev t ht = wLev 0 (by omega) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [← hw_step m hm, ih (by omega)]
    have hw_top : wLev (r - 2) (by omega) = 0 := by
      have hr_eq : r - 2 + 1 = r - 1 := by omega
      have hterm : ∀ i : ZMod L,
          stepZ (s (i + 1) ⟨r - 2 + 1, by omega⟩) (s (i + 2) ⟨r - 2, by omega⟩) +
          stepZ (s (i + 2) ⟨r - 2, by omega⟩) (s (i + 3) ⟨r - 2 + 1, by omega⟩) =
          stepZ (s (i + 1) ⟨r - 2 + 1, by omega⟩) 0 +
          stepZ 0 (s (i + 3) ⟨r - 2 + 1, by omega⟩) := by
        intro i
        have h12 : i + 1 + 1 = i + 2 := by ring
        have h23 : i + 2 + 1 = i + 3 := by ring
        have hfin : (⟨r - 2 + 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hr_eq
        have he1 : s (i + 1) ⟨r - 2 + 1, by omega⟩ ≠ s (i + 2) ⟨r - 2, by omega⟩ := by
          rw [← h12]; exact ((hadj (i + 1)).2.2.2 (r - 2) (by omega)).2
        have he2 : s (i + 2) ⟨r - 2, by omega⟩ ≠ s (i + 3) ⟨r - 2 + 1, by omega⟩ := by
          rw [← h23]; exact ((hadj (i + 2)).2.2.2 (r - 2) (by omega)).1
        have he3 : s (i + 3) ⟨r - 2 + 1, by omega⟩ ≠ 0 := by
          rw [hfin]; exact (hadj (i + 3)).1
        have he4 : (0 : ZMod 3) ≠ s (i + 1) ⟨r - 2 + 1, by omega⟩ := by
          rw [hfin]; exact (hadj (i + 1)).1.symm
        have h4 := stepZ_four_cycle _ _ _ _ he1 he2 he3 he4
        have hs1 := stepZ_skew 0 (s (i + 3) ⟨r - 2 + 1, by omega⟩)
        have hs2 := stepZ_skew (s (i + 1) ⟨r - 2 + 1, by omega⟩) 0
        linarith
      have hLHS : ∑ i : ZMod L,
          (stepZ (s (i + 1) ⟨r - 2 + 1, by omega⟩) (s (i + 2) ⟨r - 2, by omega⟩) +
           stepZ (s (i + 2) ⟨r - 2, by omega⟩) (s (i + 3) ⟨r - 2 + 1, by omega⟩)) =
          wLev (r - 2) (by omega) := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ i : ZMod L, stepZ (s (i + 2) ⟨r - 2, by omega⟩) (s (i + 3) ⟨r - 2 + 1, by omega⟩)) =
            ∑ i : ZMod L, stepZ (s i ⟨r - 2, by omega⟩) (s (i + 1) ⟨r - 2 + 1, by omega⟩) := by
          have hs := Equiv.sum_comp (Equiv.addRight (2 : ZMod L))
            (fun i : ZMod L => stepZ (s i ⟨r - 2, by omega⟩) (s (i + 1) ⟨r - 2 + 1, by omega⟩))
          simpa [add_assoc, show (2 : ZMod L) + 1 = 3 by ring] using hs
        rw [h1, add_comm, ← Finset.sum_add_distrib]
      have hRHS : ∑ i : ZMod L,
          (stepZ (s (i + 1) ⟨r - 2 + 1, by omega⟩) 0 + stepZ 0 (s (i + 3) ⟨r - 2 + 1, by omega⟩)) = 0 := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ i : ZMod L, stepZ (s (i + 1) ⟨r - 2 + 1, by omega⟩) 0) =
            ∑ i : ZMod L, stepZ (s i ⟨r - 2 + 1, by omega⟩) 0 :=
          Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun i => stepZ (s i ⟨r - 2 + 1, by omega⟩) 0)
        have h2 : (∑ i : ZMod L, stepZ 0 (s (i + 3) ⟨r - 2 + 1, by omega⟩)) =
            ∑ i : ZMod L, stepZ 0 (s i ⟨r - 2 + 1, by omega⟩) :=
          Equiv.sum_comp (Equiv.addRight (3 : ZMod L)) (fun i => stepZ 0 (s i ⟨r - 2 + 1, by omega⟩))
        rw [h1, h2, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero (fun i _ => stepZ_skew _ _)
      rw [← hLHS, ← hRHS]
      exact Finset.sum_congr rfl (fun i _ => hterm i)
    have hzero : 2 * wBase = 0 := by
      rw [← hw0, ← hw_const (r - 2) (by omega), hw_top]
    omega

lemma exists_bipartition (r : ℕ) (hr : 1 ≤ r) :
    ∃ col : (Fin r → ZMod 3) → ZMod 3,
      (∀ a, col a = 1 ∨ col a = -1) ∧
      (∀ a b, (transGraph r hr).Adj a b → col a + col b = 0) := by
  let G := transGraph r hr
  let rep : (Fin r → ZMod 3) → (Fin r → ZMod 3) :=
    fun a => Quotient.out (Quotient.mk G.reachableSetoid a)
  have hrep_reach : ∀ a, G.Reachable (rep a) a := by
    intro a
    exact Quotient.exact (Quotient.out_eq (Quotient.mk G.reachableSetoid a))
  have hrep_eq : ∀ a b, G.Reachable a b → rep a = rep b := by
    intro a b hab
    change Quotient.out (Quotient.mk G.reachableSetoid a) =
      Quotient.out (Quotient.mk G.reachableSetoid b)
    congr 1
    exact Quotient.sound hab
  let walk : ∀ a, G.Walk (rep a) a := fun a => Classical.choice (hrep_reach a)
  refine ⟨fun a => if (walk a).length % 2 = 0 then 1 else -1, ?_, ?_⟩
  · intro a
    dsimp only
    split_ifs <;> simp
  · intro a b hab
    have hreq : rep a = rep b := hrep_eq a b hab.reachable
    let wb : G.Walk (rep a) b := (walk b).copy hreq.symm rfl
    have hlen_wb : wb.length = (walk b).length := SimpleGraph.Walk.length_copy _ _ _
    let loop : G.Walk (rep a) (rep a) :=
      ((walk a).append (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)).append wb.reverse
    have heven := no_odd_closed_walk r hr (rep a) loop
    have hlen : loop.length = (walk a).length + 1 + (walk b).length := by
      simp [loop, hlen_wb]
    rw [hlen] at heven
    by_cases ha : (walk a).length % 2 = 0
    · have hb : (walk b).length % 2 ≠ 0 := by omega
      simp [ha, hb]
    · have hb : (walk b).length % 2 = 0 := by omega
      simp [ha, hb]

end TransitionBipartition

section Indicators

variable {V : Type}

lemma char3_mv : (3 : MvPolynomial V (ZMod 3)) = 0 := by
  have hz : (3 : ZMod 3) = 0 := by decide
  rw [← map_ofNat C 3, hz, map_zero]

lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial V (ZMod 3)) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf x (Finset.mem_insert_self x s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma deg_X_sub_X (a b : V) :
    (X a - X b : MvPolynomial V (ZMod 3)).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X])

lemma deg_diff_sq (a b : V) :
    ((X a - X b : MvPolynomial V (ZMod 3)) ^ 2).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_pow _ _).trans (by have := deg_X_sub_X a b; omega)

lemma deg_edge_ax (a b : V) :
    ((X a - X b : MvPolynomial V (ZMod 3)) ^ 2 - 1).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_sub _ _).trans (by simp [deg_diff_sq])

lemma deg_diff_cube_sub (a b : V) :
    ((X a - X b : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X b)).totalDegree ≤ 3 := by
  have h3 : ((X a - X b : MvPolynomial V (ZMod 3)) ^ 3).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by have := deg_X_sub_X a b; omega)
  have h1 := deg_X_sub_X a b
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h3 (by omega))

lemma neg_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ} {p : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) : PC3Derivable F D (-p) := by
  have h : -p = (-1 : ZMod 3) • p := by simp
  rw [h]
  exact PC3Derivable.smul (-1 : ZMod 3) hp

lemma sub_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ} {p q : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) (hq : PC3Derivable F D q) : PC3Derivable F D (p - q) := by
  rw [sub_eq_add_neg]
  exact PC3Derivable.add hp (neg_der hq)

lemma finset_sum_der {ι : Type*} {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial V (ZMod 3))
    (hf : ∀ i ∈ s, PC3Derivable F D (f i)) :
    PC3Derivable F D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PC3Derivable.zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact PC3Derivable.add
      (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma mul_diff_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ}
    (a b : V) {p : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) (hdeg : p.totalDegree + 1 ≤ D) :
    PC3Derivable F D ((X a - X b) * p) := by
  have hmul : ∀ x : V, (X x * p).totalDegree ≤ D := fun x =>
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]; omega)
  rw [sub_mul]
  exact sub_der (PC3Derivable.mulX a hp (hmul a)) (PC3Derivable.mulX b hp (hmul b))

lemma domain_ax_der (G : SimpleGraph V) {D : ℕ} (hD : 3 ≤ D) (a : V) :
    PC3Derivable (color3System G) D (X a ^ 3 - X a) := by
  refine PC3Derivable.ax (Or.inl ⟨a, rfl⟩) ?_
  have h3 : ((X a : MvPolynomial V (ZMod 3)) ^ 3).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have h1 : (X a : MvPolynomial V (ZMod 3)).totalDegree ≤ 1 := by simp [MvPolynomial.totalDegree_X]
  exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)

lemma diff_cube_sub_der (G : SimpleGraph V) {D : ℕ} (hD : 3 ≤ D) (a z : V) :
    PC3Derivable (color3System G) D ((X a - X z) ^ 3 - (X a - X z)) := by
  have hid : (X a - X z : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X z) =
      (X a ^ 3 - X a) - (X z ^ 3 - X z) := by
    linear_combination -(X a ^ 2 * X z - X a * X z ^ 2) * (char3_mv (V := V))
  rw [hid]
  exact sub_der (domain_ax_der G hD a) (domain_ax_der G hD z)

lemma edge_ax_der (G : SimpleGraph V) {D : ℕ} (hD : 2 ≤ D) {a b : V} (hab : G.Adj a b) :
    PC3Derivable (color3System G) D ((X a - X b) ^ 2 - 1) :=
  PC3Derivable.ax (Or.inr ⟨a, b, hab, rfl⟩) ((deg_edge_ax a b).trans hD)

noncomputable def deltaP (c : ZMod 3) (x : MvPolynomial V (ZMod 3)) : MvPolynomial V (ZMod 3) :=
  if c = 0 then 1 - x ^ 2 else if c = 1 then -x - x ^ 2 else x - x ^ 2

lemma deltaP_zero (x : MvPolynomial V (ZMod 3)) : deltaP (0 : ZMod 3) x = 1 - x ^ 2 := by
  simp [deltaP]

lemma deltaP_one (x : MvPolynomial V (ZMod 3)) : deltaP (1 : ZMod 3) x = -x - x ^ 2 := by
  simp [deltaP]

lemma deltaP_two (x : MvPolynomial V (ZMod 3)) : deltaP (2 : ZMod 3) x = x - x ^ 2 := by
  unfold deltaP
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [h20, h21]

lemma deg_deltaP (c : ZMod 3) (a z : V) :
    (deltaP c (X a - X z : MvPolynomial V (ZMod 3))).totalDegree ≤ 2 := by
  have h1 := deg_X_sub_X a z
  have h2 := deg_diff_sq a z
  rcases zmod3_cases c with rfl | rfl | rfl
  · rw [deltaP_zero]; exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [h2])
  · rw [deltaP_one]
    have hneg : (-(X a - X z : MvPolynomial V (ZMod 3))).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_neg]; exact h1
    exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)
  · rw [deltaP_two]; exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)

lemma sum_deltaP (x : MvPolynomial V (ZMod 3)) :
    ∑ c : ZMod 3, deltaP c x = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv]
  have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
      deltaP_zero, deltaP_one, deltaP_two]
  linear_combination -(x ^ 2) * (char3_mv (V := V))

lemma mul_deltaP_der {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ}
    (c : ZMod 3) (a z : V) {p : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) (hdeg : p.totalDegree + 2 ≤ D) :
    PC3Derivable F D (deltaP c (X a - X z) * p) := by
  have hxp : PC3Derivable F D ((X a - X z) * p) := mul_diff_der a z hp (by omega)
  have hdeg1 : ((X a - X z) * p).totalDegree + 1 ≤ D := by
    have h1 := deg_X_sub_X a z
    have hm := MvPolynomial.totalDegree_mul (X a - X z : MvPolynomial V (ZMod 3)) p
    omega
  have hx2p : PC3Derivable F D ((X a - X z) ^ 2 * p) := by
    have heq : (X a - X z : MvPolynomial V (ZMod 3)) ^ 2 * p = (X a - X z) * ((X a - X z) * p) := by
      ring
    rw [heq]
    exact mul_diff_der a z hxp hdeg1
  rcases zmod3_cases c with rfl | rfl | rfl
  · rw [deltaP_zero, sub_mul, one_mul]; exact sub_der hp hx2p
  · rw [deltaP_one, sub_mul, neg_mul]; exact sub_der (neg_der hxp) hx2p
  · rw [deltaP_two, sub_mul]; exact sub_der hxp hx2p

lemma deltaP_mul_ne_der (G : SimpleGraph V) {D : ℕ} (hD : 4 ≤ D)
    (a z : V) {c d : ZMod 3} (hcd : c ≠ d) :
    PC3Derivable (color3System G) D (deltaP c (X a - X z) * deltaP d (X a - X z)) := by
  have hx3 : PC3Derivable (color3System G) D ((X a - X z) ^ 3 - (X a - X z)) :=
    diff_cube_sub_der G (by omega) a z
  have hdx3 : ((X a - X z : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X z)).totalDegree + 1 ≤ D := by
    have := deg_diff_cube_sub a z; omega
  have hxx3 : PC3Derivable (color3System G) D ((X a - X z) * ((X a - X z) ^ 3 - (X a - X z))) :=
    mul_diff_der a z hx3 hdx3
  rcases zmod3_cases c with rfl | rfl | rfl <;> rcases zmod3_cases d with rfl | rfl | rfl
  · exact (hcd rfl).elim
  · rw [deltaP_zero, deltaP_one]
    have hid : (1 - (X a - X z : MvPolynomial V (ZMod 3)) ^ 2) * (-(X a - X z) - (X a - X z) ^ 2) =
        (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) + ((X a - X z) ^ 3 - (X a - X z)) := by ring
    rw [hid]; exact PC3Derivable.add hxx3 hx3
  · rw [deltaP_zero, deltaP_two]
    have hid : (1 - (X a - X z : MvPolynomial V (ZMod 3)) ^ 2) * ((X a - X z) - (X a - X z) ^ 2) =
        (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) - ((X a - X z) ^ 3 - (X a - X z)) := by ring
    rw [hid]; exact sub_der hxx3 hx3
  · rw [deltaP_one, deltaP_zero]
    have hid : (-(X a - X z : MvPolynomial V (ZMod 3)) - (X a - X z) ^ 2) * (1 - (X a - X z) ^ 2) =
        (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) + ((X a - X z) ^ 3 - (X a - X z)) := by ring
    rw [hid]; exact PC3Derivable.add hxx3 hx3
  · exact (hcd rfl).elim
  · rw [deltaP_one, deltaP_two]
    have hid : (-(X a - X z : MvPolynomial V (ZMod 3)) - (X a - X z) ^ 2) * ((X a - X z) - (X a - X z) ^ 2) =
        (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) := by ring
    rw [hid]; exact hxx3
  · rw [deltaP_two, deltaP_zero]
    have hid : ((X a - X z : MvPolynomial V (ZMod 3)) - (X a - X z) ^ 2) * (1 - (X a - X z) ^ 2) =
        (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) - ((X a - X z) ^ 3 - (X a - X z)) := by ring
    rw [hid]; exact sub_der hxx3 hx3
  · rw [deltaP_two, deltaP_one]
    have hid : ((X a - X z : MvPolynomial V (ZMod 3)) - (X a - X z) ^ 2) * (-(X a - X z) - (X a - X z) ^ 2) =
        (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) := by ring
    rw [hid]; exact hxx3
  · exact (hcd rfl).elim

lemma deltaP_sq_sub_der (G : SimpleGraph V) {D : ℕ} (hD : 4 ≤ D)
    (a z : V) (c : ZMod 3) :
    PC3Derivable (color3System G) D
      (deltaP c (X a - X z) * deltaP c (X a - X z) - deltaP c (X a - X z)) := by
  have hx3 : PC3Derivable (color3System G) D ((X a - X z) ^ 3 - (X a - X z)) :=
    diff_cube_sub_der G (by omega) a z
  have hdx3 : ((X a - X z : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X z)).totalDegree + 1 ≤ D := by
    have := deg_diff_cube_sub a z; omega
  have hxx3 : PC3Derivable (color3System G) D ((X a - X z) * ((X a - X z) ^ 3 - (X a - X z))) :=
    mul_diff_der a z hx3 hdx3
  rcases zmod3_cases c with rfl | rfl | rfl
  · rw [deltaP_zero]
    have hid : (1 - (X a - X z : MvPolynomial V (ZMod 3)) ^ 2) * (1 - (X a - X z) ^ 2) -
        (1 - (X a - X z) ^ 2) = (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) := by ring
    rw [hid]; exact hxx3
  · rw [deltaP_one]
    have hid : (-(X a - X z : MvPolynomial V (ZMod 3)) - (X a - X z) ^ 2) *
        (-(X a - X z) - (X a - X z) ^ 2) - (-(X a - X z) - (X a - X z) ^ 2) =
        (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) - ((X a - X z) ^ 3 - (X a - X z)) := by
      linear_combination ((X a - X z) ^ 3 + (X a - X z) ^ 2) * (char3_mv (V := V))
    rw [hid]; exact sub_der hxx3 hx3
  · rw [deltaP_two]
    have hid : ((X a - X z : MvPolynomial V (ZMod 3)) - (X a - X z) ^ 2) *
        ((X a - X z) - (X a - X z) ^ 2) - ((X a - X z) - (X a - X z) ^ 2) =
        (X a - X z) * ((X a - X z) ^ 3 - (X a - X z)) + ((X a - X z) ^ 3 - (X a - X z)) := by
      linear_combination (-(X a - X z) ^ 3 + (X a - X z) ^ 2) * (char3_mv (V := V))
    rw [hid]; exact PC3Derivable.add hxx3 hx3

lemma deltaP_edge_same_der (G : SimpleGraph V) {D : ℕ} (hD : 6 ≤ D)
    {a b : V} (hab : G.Adj a b) (z : V) (c : ZMod 3) :
    PC3Derivable (color3System G) D (deltaP c (X a - X z) * deltaP c (X b - X z)) := by
  have hu3 : PC3Derivable (color3System G) D ((X a - X z) ^ 3 - (X a - X z)) :=
    diff_cube_sub_der G (by omega) a z
  have hv3 : PC3Derivable (color3System G) D ((X b - X z) ^ 3 - (X b - X z)) :=
    diff_cube_sub_der G (by omega) b z
  have he : PC3Derivable (color3System G) D ((X a - X b) ^ 2 - 1) :=
    edge_ax_der G (by omega) hab
  have hdu3 : ((X a - X z : MvPolynomial V (ZMod 3)) ^ 3 - (X a - X z)).totalDegree + 2 ≤ D := by
    have := deg_diff_cube_sub a z; omega
  have hdv3 : ((X b - X z : MvPolynomial V (ZMod 3)) ^ 3 - (X b - X z)).totalDegree + 2 ≤ D := by
    have := deg_diff_cube_sub b z; omega
  have hlin : (X a - X b : MvPolynomial V (ZMod 3)) *
      (deltaP c (X a - X z) * deltaP c (X b - X z)) =
      deltaP c (X a - X z) * ((X b - X z) ^ 3 - (X b - X z)) -
      deltaP c (X b - X z) * ((X a - X z) ^ 3 - (X a - X z)) := by
    rcases zmod3_cases c with rfl | rfl | rfl
    · rw [deltaP_zero, deltaP_zero]; ring
    · rw [deltaP_one, deltaP_one]; ring
    · rw [deltaP_two, deltaP_two]; ring
  have hlin_der : PC3Derivable (color3System G) D
      ((X a - X b) * (deltaP c (X a - X z) * deltaP c (X b - X z))) := by
    rw [hlin]
    exact sub_der (mul_deltaP_der c a z hv3 hdv3) (mul_deltaP_der c b z hu3 hdu3)
  have hdeg_lin : ((X a - X b : MvPolynomial V (ZMod 3)) *
      (deltaP c (X a - X z) * deltaP c (X b - X z))).totalDegree + 1 ≤ D := by
    have h1 := deg_X_sub_X a b
    have h2 := deg_deltaP c a z
    have h3 := deg_deltaP c b z
    have h23 : (deltaP c (X a - X z : MvPolynomial V (ZMod 3)) *
        deltaP c (X b - X z)).totalDegree ≤ 4 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have h123 : ((X a - X b : MvPolynomial V (ZMod 3)) *
        (deltaP c (X a - X z) * deltaP c (X b - X z))).totalDegree ≤ 5 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    omega
  have hsq_der : PC3Derivable (color3System G) D
      ((X a - X b) ^ 2 * (deltaP c (X a - X z) * deltaP c (X b - X z))) := by
    have heq : (X a - X b : MvPolynomial V (ZMod 3)) ^ 2 *
        (deltaP c (X a - X z) * deltaP c (X b - X z)) =
        (X a - X b) * ((X a - X b) * (deltaP c (X a - X z) * deltaP c (X b - X z))) := by ring
    rw [heq]
    exact mul_diff_der a b hlin_der hdeg_lin
  have hde : ((X a - X b : MvPolynomial V (ZMod 3)) ^ 2 - 1).totalDegree + 2 ≤ D := by
    have := deg_edge_ax a b; omega
  have hed1 : PC3Derivable (color3System G) D
      (deltaP c (X b - X z) * ((X a - X b) ^ 2 - 1)) :=
    mul_deltaP_der c b z he hde
  have hded1 : (deltaP c (X b - X z : MvPolynomial V (ZMod 3)) *
      ((X a - X b) ^ 2 - 1)).totalDegree + 2 ≤ D := by
    have h1 := deg_deltaP c b z
    have h2 := deg_edge_ax a b
    have hm := MvPolynomial.totalDegree_mul
      (deltaP c (X b - X z : MvPolynomial V (ZMod 3))) ((X a - X b) ^ 2 - 1)
    omega
  have hed2 : PC3Derivable (color3System G) D
      (deltaP c (X a - X z) * (deltaP c (X b - X z) * ((X a - X b) ^ 2 - 1))) :=
    mul_deltaP_der c a z hed1 hded1
  have hfinal : deltaP c (X a - X z : MvPolynomial V (ZMod 3)) * deltaP c (X b - X z) =
      (X a - X b) ^ 2 * (deltaP c (X a - X z) * deltaP c (X b - X z)) -
      deltaP c (X a - X z) * (deltaP c (X b - X z) * ((X a - X b) ^ 2 - 1)) := by ring
  rw [hfinal]
  exact sub_der hsq_der hed2

lemma deg_prod_deltaP {ι : Type*} (s : Finset ι) (c : ι → ZMod 3) (v : ι → V) (z : V) :
    (∏ i ∈ s, deltaP (c i) (X (v i) - X z : MvPolynomial V (ZMod 3))).totalDegree ≤ 2 * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := deg_deltaP (c x) (v x) z
    have hm := MvPolynomial.totalDegree_mul
      (deltaP (c x) (X (v x) - X z : MvPolynomial V (ZMod 3)))
      (∏ i ∈ s, deltaP (c i) (X (v i) - X z : MvPolynomial V (ZMod 3)))
    omega

lemma mul_prod_deltaP_der {ι : Type*} {F : Set (MvPolynomial V (ZMod 3))} {D : ℕ}
    (s : Finset ι) (c : ι → ZMod 3) (v : ι → V) (z : V) {p : MvPolynomial V (ZMod 3)}
    (hp : PC3Derivable F D p) (hdeg : p.totalDegree + 2 * s.card ≤ D) :
    PC3Derivable F D ((∏ i ∈ s, deltaP (c i) (X (v i) - X z)) * p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, mul_assoc]
    rw [Finset.card_insert_of_notMem hx] at hdeg
    have hih : PC3Derivable F D ((∏ i ∈ s, deltaP (c i) (X (v i) - X z)) * p) :=
      ih (by omega)
    have hds : (∏ i ∈ s, deltaP (c i) (X (v i) - X z : MvPolynomial V (ZMod 3))).totalDegree ≤ 2 * s.card :=
      deg_prod_deltaP s c v z
    have hdm : ((∏ i ∈ s, deltaP (c i) (X (v i) - X z : MvPolynomial V (ZMod 3))) * p).totalDegree + 2 ≤ D := by
      have hm := MvPolynomial.totalDegree_mul
        (∏ i ∈ s, deltaP (c i) (X (v i) - X z : MvPolynomial V (ZMod 3))) p
      omega
    exact mul_deltaP_der (c x) (v x) z hih hdm

lemma sum_prod_deltaP {r : ℕ} (v : Fin r → V) (z : V) :
    ∑ a : Fin r → ZMod 3, ∏ t : Fin r, deltaP (a t) (X (v t) - X z : MvPolynomial V (ZMod 3)) = 1 := by
  have h := Fintype.prod_sum (fun (t : Fin r) (c : ZMod 3) => deltaP c (X (v t) - X z : MvPolynomial V (ZMod 3)))
  rw [← h]
  simp [sum_deltaP]

end Indicators

section Refutation

variable (k r : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r)

def vx (t : Fin r) (i : ℕ) : Fin (r * k + 1) :=
  ⟨t.val * k + i % k, by
    have hi : i % k < k := Nat.mod_lt i (by omega)
    have ht : t.val + 1 ≤ r := t.isLt
    have hmul : (t.val + 1) * k ≤ r * k := Nat.mul_le_mul_right k ht
    nlinarith⟩

def az : Fin (r * k + 1) := ⟨r * k, by omega⟩

noncomputable def indCol (i : ℕ) (a : Fin r → ZMod 3) :
    MvPolynomial (Fin (r * k + 1)) (ZMod 3) :=
  ∏ t : Fin r, deltaP (a t) (X (vx k r hk t i) - X (az k r))

lemma deg_indCol (i : ℕ) (a : Fin r → ZMod 3) :
    (indCol k r hk i a).totalDegree ≤ 2 * r := by
  have h := deg_prod_deltaP (Finset.univ : Finset (Fin r)) a (fun t => vx k r hk t i) (az k r)
  simpa [indCol] using h

lemma sum_indCol (i : ℕ) :
    ∑ a : Fin r → ZMod 3, indCol k r hk i a = 1 :=
  sum_prod_deltaP (fun t => vx k r hk t i) (az k r)

lemma cycleAdj_step (i : ℕ) : cycleAdj k (i % k) ((i + 1) % k) := by
  unfold cycleAdj
  left
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma adj_base (i : ℕ) :
    (genMycielski k r).Adj (vx k r hk ⟨0, by omega⟩ i) (vx k r hk ⟨0, by omega⟩ (i + 1)) := by
  show genMycielskiAdj k r (vx k r hk ⟨0, by omega⟩ i) (vx k r hk ⟨0, by omega⟩ (i + 1))
  unfold genMycielskiAdj vx
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hne : i % k ≠ (i + 1) % k := by
    intro h
    have h1 : (i + 1) % k = (i % k + 1) % k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    rw [h1] at h
    by_cases hlt : i % k + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have heq : i % k + 1 = k := by omega
      rw [heq, Nat.mod_self] at h; omega
  refine ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega, ?_⟩
  left
  dsimp only
  simp only [zero_mul, zero_add]
  exact ⟨hi, hi1, cycleAdj_step k i⟩

lemma adj_cross_up (t : ℕ) (ht : t + 1 < r) (i : ℕ) :
    (genMycielski k r).Adj (vx k r hk ⟨t, by omega⟩ i) (vx k r hk ⟨t + 1, ht⟩ (i + 1)) := by
  show genMycielskiAdj k r (vx k r hk ⟨t, by omega⟩ i) (vx k r hk ⟨t + 1, ht⟩ (i + 1))
  unfold genMycielskiAdj vx
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hdiv1 : (t * k + i % k) / k = t := by
    rw [show t * k + i % k = i % k + k * t by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi, zero_add]
  have hdiv2 : ((t + 1) * k + (i + 1) % k) / k = t + 1 := by
    rw [show (t + 1) * k + (i + 1) % k = (i + 1) % k + k * (t + 1) by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi1, zero_add]
  have hmod1 : (t * k + i % k) % k = i % k := by
    rw [mul_comm t k, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hmod2 : ((t + 1) * k + (i + 1) % k) % k = (i + 1) % k := by
    rw [mul_comm (t + 1) k, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
  have hlt1 : t * k + i % k < r * k := by
    have : (t + 1) * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
    nlinarith
  have hlt2 : (t + 1) * k + (i + 1) % k < r * k := by
    have : (t + 2) * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
    nlinarith
  refine ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv
             have hd := congrArg (· / k) hv; rw [hdiv1, hdiv2] at hd; omega, ?_⟩
  right; left
  dsimp only
  refine ⟨hlt1, hlt2, Or.inl (by omega), ?_⟩
  rw [hmod1, hmod2]
  exact cycleAdj_step k i

lemma adj_cross_down (t : ℕ) (ht : t + 1 < r) (i : ℕ) :
    (genMycielski k r).Adj (vx k r hk ⟨t + 1, ht⟩ i) (vx k r hk ⟨t, by omega⟩ (i + 1)) := by
  show genMycielskiAdj k r (vx k r hk ⟨t + 1, ht⟩ i) (vx k r hk ⟨t, by omega⟩ (i + 1))
  unfold genMycielskiAdj vx
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hi1 : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
  have hdiv1 : ((t + 1) * k + i % k) / k = t + 1 := by
    rw [show (t + 1) * k + i % k = i % k + k * (t + 1) by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi, zero_add]
  have hdiv2 : (t * k + (i + 1) % k) / k = t := by
    rw [show t * k + (i + 1) % k = (i + 1) % k + k * t by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi1, zero_add]
  have hmod1 : ((t + 1) * k + i % k) % k = i % k := by
    rw [mul_comm (t + 1) k, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hmod2 : (t * k + (i + 1) % k) % k = (i + 1) % k := by
    rw [mul_comm t k, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
  have hlt1 : (t + 1) * k + i % k < r * k := by
    have : (t + 2) * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
    nlinarith
  have hlt2 : t * k + (i + 1) % k < r * k := by
    have : (t + 1) * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
    nlinarith
  refine ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv
             have hd := congrArg (· / k) hv; rw [hdiv1, hdiv2] at hd; omega, ?_⟩
  right; left
  dsimp only
  refine ⟨hlt1, hlt2, Or.inr (by omega), ?_⟩
  rw [hmod1, hmod2]
  exact cycleAdj_step k i

lemma adj_top_apex (i : ℕ) :
    (genMycielski k r).Adj (vx k r hk ⟨r - 1, by omega⟩ i) (az k r) := by
  show genMycielskiAdj k r (vx k r hk ⟨r - 1, by omega⟩ i) (az k r)
  unfold genMycielskiAdj vx az
  have hi : i % k < k := Nat.mod_lt i (by omega)
  have hdiv : ((r - 1) * k + i % k) / k = r - 1 := by
    rw [show (r - 1) * k + i % k = i % k + k * (r - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi, zero_add]
  have hlt : (r - 1) * k + i % k < r * k := by
    have hmul : (r - 1 + 1) * k = r * k := by congr 1; omega
    nlinarith
  refine ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega, ?_⟩
  right; right; right
  dsimp only
  exact ⟨rfl, hlt, by omega⟩

lemma indCol_invalid_der (i : ℕ) (a : Fin r → ZMod 3) (hinv : ¬ colValid r hr a) :
    PC3Derivable (color3System (genMycielski k r)) (6 * r) (indCol k r hk i a) := by
  unfold colValid at hinv
  push Not at hinv
  let tTop : Fin r := ⟨r - 1, by omega⟩
  have hax : PC3Derivable (color3System (genMycielski k r)) (6 * r)
      (deltaP (a tTop) (X (vx k r hk tTop i) - X (az k r))) := by
    rw [hinv, deltaP_zero]
    have hneg : (1 - (X (vx k r hk tTop i) - X (az k r) : MvPolynomial (Fin (r * k + 1)) (ZMod 3)) ^ 2) =
        -((X (vx k r hk tTop i) - X (az k r)) ^ 2 - 1) := by ring
    rw [hneg]
    exact neg_der (edge_ax_der (genMycielski k r) (by omega) (adj_top_apex k r hk hr i))
  have hsplit : indCol k r hk i a =
      (∏ t ∈ Finset.univ.erase tTop, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
      deltaP (a tTop) (X (vx k r hk tTop i) - X (az k r)) := by
    unfold indCol
    rw [← Finset.mul_prod_erase Finset.univ
      (fun t => deltaP (a t) (X (vx k r hk t i) - X (az k r))) (Finset.mem_univ tTop)]
    exact mul_comm _ _
  rw [hsplit]
  have hcard : (Finset.univ.erase tTop : Finset (Fin r)).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ tTop), Finset.card_univ, Fintype.card_fin]
  have hdeg : (deltaP (a tTop) (X (vx k r hk tTop i) - X (az k r))).totalDegree +
      2 * (Finset.univ.erase tTop : Finset (Fin r)).card ≤ 6 * r := by
    have h1 := deg_deltaP (a tTop) (vx k r hk tTop i) (az k r)
    omega
  exact mul_prod_deltaP_der (Finset.univ.erase tTop) a (fun t => vx k r hk t i) (az k r) hax hdeg

include hr in
lemma indCol_pair_bad_edge_der (i : ℕ) (a b : Fin r → ZMod 3)
    (t₁ t₂ : Fin r)
    (hadj : (genMycielski k r).Adj (vx k r hk t₁ i) (vx k r hk t₂ (i + 1)))
    (heq : a t₁ = b t₂) :
    PC3Derivable (color3System (genMycielski k r)) (6 * r)
      (indCol k r hk i a * indCol k r hk (i + 1) b) := by
  have hpair : PC3Derivable (color3System (genMycielski k r)) (6 * r)
      (deltaP (a t₁) (X (vx k r hk t₁ i) - X (az k r)) *
       deltaP (b t₂) (X (vx k r hk t₂ (i + 1)) - X (az k r))) := by
    rw [← heq]
    exact deltaP_edge_same_der (genMycielski k r) (by omega) hadj (az k r) (a t₁)
  have hdeg_pair :
      (deltaP (a t₁) (X (vx k r hk t₁ i) - X (az k r)) *
       deltaP (b t₂) (X (vx k r hk t₂ (i + 1)) - X (az k r))).totalDegree ≤ 4 := by
    have h1 := deg_deltaP (a t₁) (vx k r hk t₁ i) (az k r)
    have h2 := deg_deltaP (b t₂) (vx k r hk t₂ (i + 1)) (az k r)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h1 := mul_prod_deltaP_der (Finset.univ.erase t₁) a (fun t => vx k r hk t i) (az k r) hpair (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t₁), Finset.card_univ, Fintype.card_fin]; omega)
  have hdeg1 : ((∏ t ∈ Finset.univ.erase t₁, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
      (deltaP (a t₁) (X (vx k r hk t₁ i) - X (az k r)) *
       deltaP (b t₂) (X (vx k r hk t₂ (i + 1)) - X (az k r)))).totalDegree ≤ 2 * r + 2 := by
    have hs := deg_prod_deltaP (Finset.univ.erase t₁) a (fun t => vx k r hk t i) (az k r)
    rw [Finset.card_erase_of_mem (Finset.mem_univ t₁), Finset.card_univ, Fintype.card_fin] at hs
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h2 := mul_prod_deltaP_der (Finset.univ.erase t₂) b (fun t => vx k r hk t (i + 1)) (az k r) h1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t₂), Finset.card_univ, Fintype.card_fin]; omega)
  have hrew : indCol k r hk i a * indCol k r hk (i + 1) b =
      (∏ t ∈ Finset.univ.erase t₂, deltaP (b t) (X (vx k r hk t (i + 1)) - X (az k r))) *
      ((∏ t ∈ Finset.univ.erase t₁, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
       (deltaP (a t₁) (X (vx k r hk t₁ i) - X (az k r)) *
        deltaP (b t₂) (X (vx k r hk t₂ (i + 1)) - X (az k r)))) := by
    unfold indCol
    have ha := Finset.mul_prod_erase Finset.univ
      (fun t => deltaP (a t) (X (vx k r hk t i) - X (az k r))) (Finset.mem_univ t₁)
    have hb := Finset.mul_prod_erase Finset.univ
      (fun t => deltaP (b t) (X (vx k r hk t (i + 1)) - X (az k r))) (Finset.mem_univ t₂)
    rw [← ha, ← hb]
    ring
  rw [hrew]
  exact h2

lemma indCol_pair_nonadj_der (i : ℕ) (a b : Fin r → ZMod 3)
    (hnot : ¬ (transGraph r hr).Adj a b) :
    PC3Derivable (color3System (genMycielski k r)) (6 * r)
      (indCol k r hk i a * indCol k r hk (i + 1) b) := by
  by_cases hva : colValid r hr a
  · by_cases hvb : colValid r hr b
    · by_cases h0 : a ⟨0, by omega⟩ = b ⟨0, by omega⟩
      · exact indCol_pair_bad_edge_der k r hk hr i a b ⟨0, by omega⟩ ⟨0, by omega⟩
          (adj_base k r hk hr i) h0
      · have hcross : ¬ ∀ t : ℕ, (ht : t + 1 < r) →
            a ⟨t, by omega⟩ ≠ b ⟨t + 1, ht⟩ ∧ a ⟨t + 1, ht⟩ ≠ b ⟨t, by omega⟩ := by
          intro hc
          exact hnot ⟨hva, hvb, h0, hc⟩
        push Not at hcross
        rcases hcross with ⟨t, ht, hbad⟩
        by_cases hup : a ⟨t, by omega⟩ = b ⟨t + 1, ht⟩
        · exact indCol_pair_bad_edge_der k r hk hr i a b ⟨t, by omega⟩ ⟨t + 1, ht⟩
            (adj_cross_up k r hk t ht i) hup
        · have hdn : a ⟨t + 1, ht⟩ = b ⟨t, by omega⟩ := hbad hup
          exact indCol_pair_bad_edge_der k r hk hr i a b ⟨t + 1, ht⟩ ⟨t, by omega⟩
            (adj_cross_down k r hk t ht i) hdn
    · have hb_der := indCol_invalid_der k r hk hr (i + 1) b hvb
      have hdb := deg_indCol k r hk (i + 1) b
      exact mul_prod_deltaP_der (Finset.univ : Finset (Fin r)) a
        (fun t => vx k r hk t i) (az k r) hb_der (by
          rw [Finset.card_univ, Fintype.card_fin]; omega)
  · have ha_der := indCol_invalid_der k r hk hr i a hva
    have hda := deg_indCol k r hk i a
    have hmul := mul_prod_deltaP_der (Finset.univ : Finset (Fin r)) b
      (fun t => vx k r hk t (i + 1)) (az k r) ha_der (by
        rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hcomm : indCol k r hk i a * indCol k r hk (i + 1) b =
        indCol k r hk (i + 1) b * indCol k r hk i a := mul_comm _ _
    rw [hcomm]
    exact hmul

include hr in
lemma indCol_mul_ne_der (i : ℕ) {a b : Fin r → ZMod 3} (hab : a ≠ b) :
    PC3Derivable (color3System (genMycielski k r)) (6 * r)
      (indCol k r hk i a * indCol k r hk i b) := by
  have hex : ∃ t : Fin r, a t ≠ b t := by
    by_contra h
    push Not at h
    exact hab (funext h)
  rcases hex with ⟨t0, ht0⟩
  have hbase := deltaP_mul_ne_der (genMycielski k r) (by omega : 4 ≤ 6 * r)
    (vx k r hk t0 i) (az k r) ht0
  have hdeg_base : (deltaP (a t0) (X (vx k r hk t0 i) - X (az k r)) *
      deltaP (b t0) (X (vx k r hk t0 i) - X (az k r))).totalDegree ≤ 4 := by
    have h1 := deg_deltaP (a t0) (vx k r hk t0 i) (az k r)
    have h2 := deg_deltaP (b t0) (vx k r hk t0 i) (az k r)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h1 := mul_prod_deltaP_der (Finset.univ.erase t0) a (fun t => vx k r hk t i) (az k r) hbase (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin]; omega)
  have hdeg1 : ((∏ t ∈ Finset.univ.erase t0, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
      (deltaP (a t0) (X (vx k r hk t0 i) - X (az k r)) *
       deltaP (b t0) (X (vx k r hk t0 i) - X (az k r)))).totalDegree ≤ 2 * r + 2 := by
    have hs := deg_prod_deltaP (Finset.univ.erase t0) a (fun t => vx k r hk t i) (az k r)
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin] at hs
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h2 := mul_prod_deltaP_der (Finset.univ.erase t0) b (fun t => vx k r hk t i) (az k r) h1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin]; omega)
  have hrew : indCol k r hk i a * indCol k r hk i b =
      (∏ t ∈ Finset.univ.erase t0, deltaP (b t) (X (vx k r hk t i) - X (az k r))) *
      ((∏ t ∈ Finset.univ.erase t0, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
       (deltaP (a t0) (X (vx k r hk t0 i) - X (az k r)) *
        deltaP (b t0) (X (vx k r hk t0 i) - X (az k r)))) := by
    unfold indCol
    have ha := Finset.mul_prod_erase Finset.univ
      (fun t => deltaP (a t) (X (vx k r hk t i) - X (az k r))) (Finset.mem_univ t0)
    have hb := Finset.mul_prod_erase Finset.univ
      (fun t => deltaP (b t) (X (vx k r hk t i) - X (az k r))) (Finset.mem_univ t0)
    rw [← ha, ← hb]
    ring
  rw [hrew]
  exact h2

include hr in
lemma prod_deltaP_sq_sub_der (i : ℕ) (a : Fin r → ZMod 3) (s : Finset (Fin r)) :
    PC3Derivable (color3System (genMycielski k r)) (6 * r)
      ((∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
       (∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) -
       (∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r)))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [PC3Derivable.zero]
  | @insert x s hx ih =>
    have hcard : s.card + 1 ≤ r := by
      have hle : (insert x s).card ≤ r := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (insert x s)
      rwa [Finset.card_insert_of_notMem hx] at hle
    have hpx_sq : PC3Derivable (color3System (genMycielski k r)) (6 * r)
        (deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
         deltaP (a x) (X (vx k r hk x i) - X (az k r)) -
         deltaP (a x) (X (vx k r hk x i) - X (az k r))) :=
      deltaP_sq_sub_der (genMycielski k r) (by omega) (vx k r hk x i) (az k r) (a x)
    have hd_px_sq : (deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
        deltaP (a x) (X (vx k r hk x i) - X (az k r)) -
        deltaP (a x) (X (vx k r hk x i) - X (az k r))).totalDegree ≤ 4 := by
      have h1 := deg_deltaP (a x) (vx k r hk x i) (az k r)
      have h2 : (deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
          deltaP (a x) (X (vx k r hk x i) - X (az k r))).totalDegree ≤ 4 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)
    have ht1 := mul_prod_deltaP_der s a (fun t => vx k r hk t i) (az k r) hpx_sq (by omega)
    have hd_t1 : ((∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
        (deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
         deltaP (a x) (X (vx k r hk x i) - X (az k r)) -
         deltaP (a x) (X (vx k r hk x i) - X (az k r)))).totalDegree ≤ 2 * s.card + 4 := by
      have hs := deg_prod_deltaP s a (fun t => vx k r hk t i) (az k r)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have ht1' := mul_prod_deltaP_der s a (fun t => vx k r hk t i) (az k r) ht1 (by omega)
    have hd_ih : ((∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
        (∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) -
        (∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r)))).totalDegree ≤ 4 * s.card := by
      have hs := deg_prod_deltaP s a (fun t => vx k r hk t i) (az k r)
      have hsq : ((∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
          (∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r)))).totalDegree ≤ 4 * s.card :=
        (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      exact (MvPolynomial.totalDegree_sub _ _).trans (by omega)
    have ht2 := mul_deltaP_der (a x) (vx k r hk x i) (az k r) ih (by omega)
    rw [Finset.prod_insert hx]
    have hid : (deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
          ∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
        (deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
          ∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) -
        deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
          ∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r)) =
        (∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
          ((∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
            (deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
             deltaP (a x) (X (vx k r hk x i) - X (az k r)) -
             deltaP (a x) (X (vx k r hk x i) - X (az k r)))) +
        deltaP (a x) (X (vx k r hk x i) - X (az k r)) *
          ((∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) *
           (∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) -
           ∏ t ∈ s, deltaP (a t) (X (vx k r hk t i) - X (az k r))) := by ring
    rw [hid]
    exact PC3Derivable.add ht1' ht2

include hr in
lemma indCol_sq_sub_der (i : ℕ) (a : Fin r → ZMod 3) :
    PC3Derivable (color3System (genMycielski k r)) (6 * r)
      (indCol k r hk i a * indCol k r hk i a - indCol k r hk i a) :=
  prod_deltaP_sq_sub_der k r hk hr i a Finset.univ

lemma alt_sum_telescope {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (-1 : R) ^ i * (f i + f (i + 1)) =
      if n = 0 then 0 else f 0 + (-1 : R) ^ (n - 1) * f n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : (-1 : R) ^ (m' + 1) = -((-1 : R) ^ m') := by rw [pow_succ]; ring
      rw [hpow]
      ring

lemma indCol_mod_k (a : Fin r → ZMod 3) : indCol k r hk k a = indCol k r hk 0 a := by
  unfold indCol
  refine Finset.prod_congr rfl (fun t _ => ?_)
  have hv : vx k r hk t k = vx k r hk t 0 := by unfold vx; simp
  rw [hv]

include hk hr in
lemma refutable_general (hko : k % 2 = 1) :
    PC3Refutable (color3System (genMycielski k r)) (6 * r) := by
  classical
  set G := genMycielski k r
  set F := color3System G
  rcases exists_bipartition r hr with ⟨col, hcol_pm, hcol_adj⟩
  let h : ℕ → MvPolynomial (Fin (r * k + 1)) (ZMod 3) :=
    fun i => ∑ a : Fin r → ZMod 3, col a • indCol k r hk i a
  have hstep : ∀ i : ℕ, PC3Derivable F (6 * r) (h i + h (i + 1)) := by
    intro i
    have hexp : h i + h (i + 1) =
        ∑ a : Fin r → ZMod 3, ∑ b : Fin r → ZMod 3,
          (col a + col b) • (indCol k r hk i a * indCol k r hk (i + 1) b) := by
      have h1 : h i = ∑ a : Fin r → ZMod 3, ∑ b : Fin r → ZMod 3,
          col a • (indCol k r hk i a * indCol k r hk (i + 1) b) := by
        calc h i = h i * 1 := (mul_one _).symm
          _ = (∑ a, col a • indCol k r hk i a) * (∑ b, indCol k r hk (i + 1) b) := by
              rw [sum_indCol]
          _ = ∑ a, ∑ b, (col a • indCol k r hk i a) * indCol k r hk (i + 1) b := by
              rw [Finset.sum_mul_sum]
          _ = _ := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              rw [smul_mul_assoc]
      have h2 : h (i + 1) = ∑ a : Fin r → ZMod 3, ∑ b : Fin r → ZMod 3,
          col b • (indCol k r hk i a * indCol k r hk (i + 1) b) := by
        calc h (i + 1) = 1 * h (i + 1) := (one_mul _).symm
          _ = (∑ a, indCol k r hk i a) * (∑ b, col b • indCol k r hk (i + 1) b) := by
              rw [sum_indCol]
          _ = ∑ a, ∑ b, indCol k r hk i a * (col b • indCol k r hk (i + 1) b) := by
              rw [Finset.sum_mul_sum]
          _ = _ := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              rw [mul_smul_comm]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [add_smul]
    rw [hexp]
    refine finset_sum_der Finset.univ _ (fun a _ => finset_sum_der Finset.univ _ (fun b _ => ?_))
    by_cases hab : (transGraph r hr).Adj a b
    · rw [hcol_adj a b hab, zero_smul]
      exact PC3Derivable.zero
    · exact PC3Derivable.smul _ (indCol_pair_nonadj_der k r hk hr i a b hab)
  have hsum_der : PC3Derivable F (6 * r)
      (∑ i ∈ Finset.range k, ((-1 : ZMod 3) ^ i) • (h i + h (i + 1))) :=
    finset_sum_der (Finset.range k) _ (fun i _ => PC3Derivable.smul _ (hstep i))
  have hsmul_eq : ∀ i, ((-1 : ZMod 3) ^ i) • (h i + h (i + 1)) =
      (-1 : MvPolynomial (Fin (r * k + 1)) (ZMod 3)) ^ i * (h i + h (i + 1)) := by
    intro i; rw [Algebra.smul_def, map_pow, map_neg, map_one]
  simp_rw [hsmul_eq] at hsum_der
  have hsum := alt_sum_telescope h k
  have hk0 : k ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h => (hk0 h).elim)] at hsum
  have heven : Even (k - 1) := ⟨(k - 1) / 2, by omega⟩
  have hhk : h k = h 0 := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [indCol_mod_k]
  rw [heven.neg_one_pow, one_mul, hhk] at hsum
  rw [hsum] at hsum_der
  have hh0 : PC3Derivable F (6 * r) (h 0) := by
    have h2 : h 0 = (2 : ZMod 3) • (h 0 + h 0) := by
      rw [← two_smul (ZMod 3), smul_smul]
      have h4 : (2 : ZMod 3) * 2 = 1 := by decide
      rw [h4, one_smul]
    rw [h2]
    exact PC3Derivable.smul (2 : ZMod 3) hsum_der
  have hdh0 : (h 0).totalDegree ≤ 2 * r :=
    totalDegree_finset_sum_le Finset.univ _ (2 * r) (fun a _ =>
      (MvPolynomial.totalDegree_smul_le _ _).trans (deg_indCol k r hk 0 a))
  have hind_der : ∀ a : Fin r → ZMod 3, PC3Derivable F (6 * r) (indCol k r hk 0 a) := by
    intro a
    have hmul : PC3Derivable F (6 * r) (indCol k r hk 0 a * h 0) :=
      mul_prod_deltaP_der Finset.univ a (fun t => vx k r hk t 0) (az k r) hh0 (by
        rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hdiff : indCol k r hk 0 a * h 0 - col a • indCol k r hk 0 a =
        col a • (indCol k r hk 0 a * indCol k r hk 0 a - indCol k r hk 0 a) +
        ∑ b ∈ Finset.univ.erase a, col b • (indCol k r hk 0 a * indCol k r hk 0 b) := by
      have hexp : indCol k r hk 0 a * h 0 =
          col a • (indCol k r hk 0 a * indCol k r hk 0 a) +
          ∑ b ∈ Finset.univ.erase a, col b • (indCol k r hk 0 a * indCol k r hk 0 b) := by
        change indCol k r hk 0 a * (∑ b, col b • indCol k r hk 0 b) = _
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [mul_smul_comm]
      rw [hexp, smul_sub]
      abel
    have hdiff_der : PC3Derivable F (6 * r)
        (indCol k r hk 0 a * h 0 - col a • indCol k r hk 0 a) := by
      rw [hdiff]
      refine PC3Derivable.add
        (PC3Derivable.smul (col a) (indCol_sq_sub_der k r hk hr 0 a))
        (finset_sum_der (Finset.univ.erase a) _ (fun b hb =>
          PC3Derivable.smul (col b) (indCol_mul_ne_der k r hk hr 0 (Finset.ne_of_mem_erase hb).symm)))
    have hca : PC3Derivable F (6 * r) (col a • indCol k r hk 0 a) := by
      have heq : col a • indCol k r hk 0 a =
          indCol k r hk 0 a * h 0 - (indCol k r hk 0 a * h 0 - col a • indCol k r hk 0 a) := by
        abel
      rw [heq]
      exact sub_der hmul hdiff_der
    have hinv : col a * col a = 1 := by
      rcases hcol_pm a with h | h <;> rw [h] <;> decide
    have h1 : indCol k r hk 0 a = col a • (col a • indCol k r hk 0 a) := by
      rw [smul_smul, hinv, one_smul]
    rw [h1]
    exact PC3Derivable.smul (col a) hca
  have h1 : PC3Derivable F (6 * r) (1 : MvPolynomial (Fin (r * k + 1)) (ZMod 3)) := by
    rw [← sum_indCol k r hk 0]
    exact finset_sum_der Finset.univ _ (fun a _ => hind_der a)
  exact h1

end Refutation

end PEqualNP.Outside.L_pcx_765

theorem PEqualNP.Outside.L_pcx_765 :
  ∃ c : ℕ, ∀ r k : ℕ, (¬ ∃ f : Fin (r * k + 1) → ZMod 3, ∀ u v, (PEqualNP.ProofComplexity.genMycielski k r).Adj u v → f u ≠ f v) → PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski k r)) (c * r) := by
  refine ⟨6, fun r k hno => ?_⟩
  rcases PEqualNP.Outside.L_pcx_765.non_colorable_params hno with ⟨hr, hk, hodd⟩
  exact PEqualNP.Outside.L_pcx_765.refutable_general k r hk hr hodd
