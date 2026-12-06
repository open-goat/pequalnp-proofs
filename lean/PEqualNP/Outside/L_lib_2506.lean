import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2506_aux
open PEqualNP.CircuitLowerBounds

def stepF (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma fold_len (gs : List Gate) (w0 : List Bool) :
    (gs.foldl stepF w0).length = w0.length + gs.length := by
  induction gs generalizing w0 with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, stepF]; omega

lemma fold_lt (gs : List Gate) (w0 : List Bool) (i : ℕ) (hi : i < w0.length) :
    (gs.foldl stepF w0).getD i false = w0.getD i false := by
  induction gs generalizing w0 with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [stepF]; omega)]
    simp [stepF, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma fold_ge (gs : List Gate) (w0 : List Bool) (i : ℕ) (hi : w0.length + gs.length ≤ i) :
    (gs.foldl stepF w0).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [fold_len]; omega)]; rfl

lemma fold_gate (gs : List Gate) (w0 : List Bool) (j : ℕ) (hj : j < gs.length)
    (hin : ∀ i ∈ (gs[j]).inputs, i < w0.length + j) :
    (gs.foldl stepF w0).getD (w0.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (gs.foldl stepF w0).getD i false) := by
  induction gs generalizing w0 j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hin ⊢
      rw [List.foldl_cons, fold_lt _ _ _ (by simp [stepF])]
      have e1 : (stepF w0 g).getD (w0.length + 0) false =
          g.op.eval (g.inputs.map fun i => w0.getD i false) := by
        simp [stepF, List.getD_eq_getElem?_getD]
      rw [e1]; congr 1
      apply List.map_congr_left
      intro i hi
      rw [fold_lt _ _ _ (by simp [stepF]; have := hin i hi; omega)]
      have := hin i hi
      simp [stepF, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < w0.length by omega)]
    | succ j =>
      simp only [List.getElem_cons_succ] at hin ⊢
      rw [List.foldl_cons]
      have hl : (stepF w0 g).length = w0.length + 1 := by simp [stepF]
      have := ih (stepF w0 g) j (by simpa using hj) (by intro i hi; have := hin i hi; omega)
      rw [hl] at this
      rw [show w0.length + (j+1) = w0.length + 1 + j by omega, this]

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepF x := rfl

inductive Fm (N : ℕ) where
  | var (i : Fin N)
  | cst (b : Bool)
  | and (p q : Fm N)
  | or (p q : Fm N)

namespace Fm
variable {N : ℕ}

def ev (z : Fin N → Bool) : Fm N → Bool
  | var i => z i
  | cst b => b
  | and p q => ev z p && ev z q
  | or p q => ev z p || ev z q

def wc (lw : Fin N → ℕ) : Fm N → ℕ
  | var j => lw j
  | cst _ => 0
  | and p q => wc lw p + wc lw q
  | or p q => wc lw p + wc lw q

def vc (i : Fin N) (f : Fm N) : ℕ := wc (fun j => if j = i then 1 else 0) f

lemma ev_mono (z z' : Fin N → Bool) : ∀ f : Fm N, (∀ i, vc i f ≠ 0 → z i = true → z' i = true) →
    ev z f = true → ev z' f = true
  | var j, h, e => h j (by simp [vc, wc]) e
  | cst b, _, e => e
  | and p q, h, e => by
      simp only [ev, Bool.and_eq_true] at e ⊢
      exact ⟨ev_mono z z' p (fun i hi => h i (by simp only [vc, wc] at hi ⊢; omega)) e.1,
        ev_mono z z' q (fun i hi => h i (by simp only [vc, wc] at hi ⊢; omega)) e.2⟩
  | or p q, h, e => by
      simp only [ev, Bool.or_eq_true] at e ⊢
      rcases e with e | e
      · exact Or.inl (ev_mono z z' p (fun i hi => h i (by simp only [vc, wc] at hi ⊢; omega)) e)
      · exact Or.inr (ev_mono z z' q (fun i hi => h i (by simp only [vc, wc] at hi ⊢; omega)) e)

lemma wc_mono (lw mw : Fin N → ℕ) (h : ∀ j, lw j ≤ mw j) : ∀ f : Fm N, wc lw f ≤ wc mw f
  | var j => h j
  | cst _ => le_refl _
  | and p q => Nat.add_le_add (wc_mono lw mw h p) (wc_mono lw mw h q)
  | or p q => Nat.add_le_add (wc_mono lw mw h p) (wc_mono lw mw h q)

lemma wc_add (lw mw : Fin N → ℕ) : ∀ f : Fm N, wc (fun j => lw j + mw j) f = wc lw f + wc mw f
  | var j => rfl
  | cst _ => rfl
  | and p q => by simp only [wc, wc_add lw mw p, wc_add lw mw q]; ring
  | or p q => by simp only [wc, wc_add lw mw p, wc_add lw mw q]; ring

lemma vc_le_wc (lw : Fin N → ℕ) (i : Fin N) (hi : 1 ≤ lw i) (f : Fm N) : vc i f ≤ wc lw f := by
  apply wc_mono
  intro j; split_ifs with h
  · subst h; exact hi
  · exact Nat.zero_le _

lemma exists_var (z z' : Fin N → Bool) (f : Fm N) (h0 : ev z f = false) (h1 : ev z' f = true) :
    ∃ i, vc i f ≠ 0 ∧ z' i = true ∧ z i = false := by
  by_contra hne
  push Not at hne
  have := ev_mono z' z f (fun i hi hz => by
    by_contra hc
    exact absurd (hne i hi hz) (by simpa using hc)) h1
  rw [h0] at this; exact absurd this (by simp)

def lift {n : ℕ} (π : Fin N → Fin n) (T : Finset (Fin n)) : Fin N → Bool := fun w => decide (π w ∈ T)

def ncnt {n : ℕ} (π : Fin N → Fin n) (i : Fin n) (f : Fm N) : ℕ :=
  wc (fun w => if π w = i then 1 else 0) f

lemma lift_mono {n : ℕ} (π : Fin N → Fin n) (T T' : Finset (Fin n)) (h : T ⊆ T') (f : Fm N) :
    ev (lift π T) f = true → ev (lift π T') f = true :=
  ev_mono _ _ f (fun i _ hz => by simp only [lift, decide_eq_true_eq] at hz ⊢; exact h hz)

lemma lift_mono' {n : ℕ} (π : Fin N → Fin n) (T T' : Finset (Fin n)) (h : T ⊆ T') (f : Fm N) :
    ev (lift π T') f = false → ev (lift π T) f = false := by
  intro h'
  by_contra hc
  have := lift_mono π T T' h f (by simpa using hc)
  rw [h'] at this; exact absurd this (by simp)

lemma ncnt_pos {n : ℕ} (π : Fin N → Fin n) (i : Fin n) (f : Fm N)
    (h0 : ev (lift π ∅) f = false) (h1 : ev (lift π {i}) f = true) : 1 ≤ ncnt π i f := by
  obtain ⟨w, hw, h1', _⟩ := exists_var _ _ f h0 h1
  have hπ : π w = i := by simpa [lift] using h1'
  have := vc_le_wc (fun w => if π w = i then 1 else 0) w (by simp [hπ]) f
  unfold ncnt; omega

lemma half_le (m k : ℕ) (h : m ≤ k) : (1/2 : ℝ)^k ≤ (1/2)^m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma half_ineq (a b : ℕ) : (1/2 : ℝ)^(a+b) ≤ 1/2 * (1/2)^a + 1/2 * (1/2)^b := by
  have hpa : (0:ℝ) ≤ (1/2)^a := by positivity
  have hpb : (0:ℝ) ≤ (1/2)^b := by positivity
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have : (1/2 : ℝ)^b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [zero_add, pow_zero]; linarith
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have : (1/2 : ℝ)^a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [add_zero, pow_zero]; linarith
  have : (1/2 : ℝ)^(a+b) ≤ (1/2)^(a+1) := half_le _ _ (by omega)
  rw [pow_succ] at this
  linarith

theorem kraft {n : ℕ} (π : Fin N → Fin n) : ∀ (f : Fm N) (y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
    ∃ T : Finset (Fin n), (T = ∅ ∨ ev (lift π T) f = false) ∧
      ∑ i, (if ev (lift π {i}) f = false then (1/2 : ℝ)^(ncnt π i f) * y i else 0) ≤
        ∑ i, (if i ∈ T then y i else 0)
  | var w, y, hy => by
      refine ⟨Finset.univ.filter (fun i => i ≠ π w), Or.inr (by simp [ev, lift]), ?_⟩
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : π w = i
      · subst h; simp [ev, lift]
      · have h' : i ≠ π w := fun e => h e.symm
        simp [ev, lift, ncnt, wc, h, h']
  | cst b, y, hy => by
      cases b
      · refine ⟨Finset.univ, Or.inr rfl, le_of_eq ?_⟩
        apply Finset.sum_congr rfl; intro i _; simp [ev, ncnt, wc]
      · refine ⟨∅, Or.inl rfl, le_of_eq ?_⟩
        apply Finset.sum_congr rfl; intro i _; simp [ev]
  | or p q, y, hy => by
      obtain ⟨Tp, hTp, hsp⟩ := kraft π p
        (fun i => if ev (lift π {i}) q = false then (1/2 : ℝ)^(ncnt π i q) * y i else 0)
        (fun i => by split_ifs <;> [exact mul_nonneg (by positivity) (hy i); exact le_refl _])
      obtain ⟨Tq, hTq, hsq⟩ := kraft π q (fun i => if i ∈ Tp then y i else 0)
        (fun i => by split_ifs <;> [exact hy i; exact le_refl _])
      refine ⟨Tp ∩ Tq, ?_, ?_⟩
      · rcases hTp with h | h
        · left; simp [h]
        rcases hTq with h' | h'
        · left; simp [h']
        right
        simp only [ev, Bool.or_eq_false_iff]
        exact ⟨lift_mono' π _ _ Finset.inter_subset_left p h,
          lift_mono' π _ _ Finset.inter_subset_right q h'⟩
      · have e1 : ∑ i, (if ev (lift π {i}) (or p q) = false then (1/2 : ℝ)^(ncnt π i (or p q)) * y i else 0)
            = ∑ i, (if ev (lift π {i}) p = false then (1/2 : ℝ)^(ncnt π i p) *
                (if ev (lift π {i}) q = false then (1/2 : ℝ)^(ncnt π i q) * y i else 0) else 0) := by
          apply Finset.sum_congr rfl; intro i _
          simp only [ev, Bool.or_eq_false_iff, ncnt, wc, pow_add]
          split_ifs <;> simp_all <;> ring
        have e2 : ∑ i, (if i ∈ Tp then
              (if ev (lift π {i}) q = false then (1/2 : ℝ)^(ncnt π i q) * y i else 0) else 0)
            = ∑ i, (if ev (lift π {i}) q = false then (1/2 : ℝ)^(ncnt π i q) *
                (if i ∈ Tp then y i else 0) else 0) := by
          apply Finset.sum_congr rfl; intro i _
          split_ifs <;> simp
        have e3 : ∑ i, (if i ∈ Tq then (if i ∈ Tp then y i else 0) else 0)
            = ∑ i, (if i ∈ Tp ∩ Tq then y i else 0) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases h1 : i ∈ Tp <;> by_cases h2 : i ∈ Tq <;> simp [h1, h2]
        rw [e1, ← e3]
        calc _ ≤ _ := hsp
          _ = _ := e2
          _ ≤ _ := hsq
  | and p q, y, hy => by
      have hterm0 : ∀ (a b : ℕ) (u : ℝ), 0 ≤ u → (1/2 : ℝ)^(a+b) * u ≤ (1/2 : ℝ)^b * u :=
        fun a b u hu => mul_le_mul_of_nonneg_right (half_le _ _ (by omega)) hu
      by_cases hp0 : ev (lift π ∅) p = true
      · obtain ⟨Tq, hTq, hsq⟩ := kraft π q y hy
        refine ⟨Tq, ?_, le_trans ?_ hsq⟩
        · rcases hTq with h | h
          · exact Or.inl h
          · right; simp [ev, h]
        · apply Finset.sum_le_sum; intro i _
          have hpi : ev (lift π {i}) p = true := lift_mono π _ _ (Finset.empty_subset _) p hp0
          simp only [ev, hpi, Bool.true_and, ncnt, wc]
          split_ifs
          · exact hterm0 _ _ _ (hy i)
          · exact le_refl _
      by_cases hq0 : ev (lift π ∅) q = true
      · obtain ⟨Tp, hTp, hsp⟩ := kraft π p y hy
        refine ⟨Tp, ?_, le_trans ?_ hsp⟩
        · rcases hTp with h | h
          · exact Or.inl h
          · right; simp [ev, h]
        · apply Finset.sum_le_sum; intro i _
          have hqi : ev (lift π {i}) q = true := lift_mono π _ _ (Finset.empty_subset _) q hq0
          simp only [ev, hqi, Bool.and_true, ncnt, wc]
          split_ifs
          · rw [add_comm]; exact hterm0 _ _ _ (hy i)
          · exact le_refl _
      simp only [Bool.not_eq_true] at hp0 hq0
      obtain ⟨Tp, hTp, hsp⟩ := kraft π p y hy
      obtain ⟨Tq, hTq, hsq⟩ := kraft π q y hy
      have hmain : ∑ i, (if ev (lift π {i}) (and p q) = false then (1/2 : ℝ)^(ncnt π i (and p q)) * y i else 0)
          ≤ 1/2 * ∑ i, (if ev (lift π {i}) p = false then (1/2 : ℝ)^(ncnt π i p) * y i else 0)
            + 1/2 * ∑ i, (if ev (lift π {i}) q = false then (1/2 : ℝ)^(ncnt π i q) * y i else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro i _
        have hyi := hy i
        have ncand : ncnt π i (and p q) = ncnt π i p + ncnt π i q := rfl
        rw [ncand]
        by_cases e1 : ev (lift π {i}) p = false <;> by_cases e2 : ev (lift π {i}) q = false
        · simp only [ev, e1, e2, Bool.false_and, ite_true]
          have := half_ineq (ncnt π i p) (ncnt π i q)
          nlinarith
        · have e2' : ev (lift π {i}) q = true := by simpa using e2
          have hb := ncnt_pos π i q hq0 e2'
          simp only [ev, e1, e2', Bool.false_and, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero]
          have : (1/2 : ℝ)^(ncnt π i p + ncnt π i q) ≤ (1/2)^(ncnt π i p + 1) := half_le _ _ (by omega)
          rw [pow_succ] at this
          nlinarith
        · have e1' : ev (lift π {i}) p = true := by simpa using e1
          have hb := ncnt_pos π i p hp0 e1'
          simp only [ev, e1', e2, Bool.and_false, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add]
          have : (1/2 : ℝ)^(ncnt π i p + ncnt π i q) ≤ (1/2)^(ncnt π i q + 1) := half_le _ _ (by omega)
          rw [pow_succ] at this
          nlinarith
        · have e1' : ev (lift π {i}) p = true := by simpa using e1
          have e2' : ev (lift π {i}) q = true := by simpa using e2
          simp only [ev, e1', e2', Bool.and_self, e1, e2]
          simp
      by_cases hc : ∑ i, (if i ∈ Tq then y i else 0) ≤ ∑ i, (if i ∈ Tp then y i else 0)
      · refine ⟨Tp, ?_, ?_⟩
        · rcases hTp with h | h
          · exact Or.inl h
          · right; simp [ev, h]
        · linarith
      · refine ⟨Tq, ?_, ?_⟩
        · rcases hTq with h | h
          · exact Or.inl h
          · right; simp [ev, h]
        · linarith

theorem kraft_card {n : ℕ} (π : Fin N → Fin n) (f : Fm N) (B : Finset (Fin n)) (r : ℕ)
    (h1 : ∀ i ∈ B, ev (lift π {i}) f = false)
    (h2 : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ev (lift π {i, j}) f = true)
    (h3 : ∀ i ∈ B, ncnt π i f ≤ r) : B.card ≤ 2^r := by
  obtain ⟨T, hT, hs⟩ := kraft π f (fun i => if i ∈ B then 1 else 0)
    (fun i => by split_ifs <;> norm_num)
  have hR : ∑ i, (if i ∈ T then (if i ∈ B then (1:ℝ) else 0) else 0) = ((T ∩ B).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ T ∩ B)]
    have : ∑ x ∈ Finset.univ.filter (fun i => ¬ i ∈ T ∩ B), (if x ∈ T then (if x ∈ B then (1:ℝ) else 0) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, not_and] at hi
      by_cases h : i ∈ T
      · simp [h, hi h]
      · simp [h]
    rw [this, add_zero]
    have e : Finset.univ.filter (fun i => i ∈ T ∩ B) = T ∩ B := by ext; simp
    rw [e]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_inter] at hi; simp [hi.1, hi.2]
  have hTB : (T ∩ B).card ≤ 1 := by
    rcases hT with h | h
    · simp [h]
    by_contra hc
    push Not at hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    rw [Finset.mem_inter] at ha hb
    have := lift_mono' π {a, b} T (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha.1
      · exact hb.1) f h
    rw [h2 a ha.2 b hb.2 hab] at this; exact absurd this (by simp)
  have hL : (B.card : ℝ) * (1/2)^r ≤
      ∑ i, (if ev (lift π {i}) f = false then (1/2 : ℝ)^(ncnt π i f) * (if i ∈ B then 1 else 0) else 0) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ B)]
    have e : Finset.univ.filter (fun i => i ∈ B) = B := by ext; simp
    rw [e]
    have hnn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun i => ¬ i ∈ B),
        (if ev (lift π {x}) f = false then (1/2 : ℝ)^(ncnt π x f) * (if x ∈ B then 1 else 0) else 0) := by
      apply Finset.sum_nonneg; intro i _; split_ifs <;> positivity
    have : ∑ x ∈ B, ((1:ℕ):ℝ) * (1/2:ℝ)^r ≤ ∑ x ∈ B,
        (if ev (lift π {x}) f = false then (1/2 : ℝ)^(ncnt π x f) * (if x ∈ B then 1 else 0) else 0) := by
      apply Finset.sum_le_sum; intro i hi
      rw [if_pos (h1 i hi), if_pos hi]
      simpa using half_le _ _ (h3 i hi)
    linarith
  have hfin : (B.card : ℝ) * (1/2)^r ≤ 1 := by
    have := hR ▸ hs
    have h' : ((T ∩ B).card : ℝ) ≤ 1 := by exact_mod_cast hTB
    linarith
  have h2r : (B.card : ℝ) ≤ 2^r := by
    have hp : (0:ℝ) < 2^r := by positivity
    have : (B.card : ℝ) * (1/2)^r * 2^r ≤ 2^r := by nlinarith
    rwa [mul_assoc, ← mul_pow, show (1/2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one] at this
  exact_mod_cast h2r

end Fm

section crown
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def opd (C : Circuit) (j k : ℕ) : ℕ := (gateAt C j).inputs.getD k 0

def mk {N : ℕ} (op : GateOp) (p q : Fm N) : Fm N := match op with
  | GateOp.and => Fm.and p q
  | _ => Fm.or p q

def opv (op : GateOp) (p q : Bool) : Bool := match op with
  | GateOp.and => p && q
  | _ => p || q

lemma mk_ev {N : ℕ} (z : Fin N → Bool) (op : GateOp) (p q : Fm N) :
    (mk op p q).ev z = opv op (p.ev z) (q.ev z) := by
  cases op <;> rfl

lemma mk_wc {N : ℕ} (lw : Fin N → ℕ) (op : GateOp) (p q : Fm N) :
    (mk op p q).wc lw = p.wc lw + q.wc lw := by
  cases op <;> rfl

def inLeaf (n w : ℕ) : Fm (n + n) := if h : w < n + n then Fm.var ⟨w, h⟩ else Fm.cst false

def tr (n : ℕ) (C : Circuit) (cut : ℕ → Option Bool) (w : ℕ) : Fm (n + n) :=
  if w < n + n then inLeaf n w else
  match cut (w - (n + n)) with
  | some b => Fm.cst b
  | none => mk (gateAt C (w - (n + n))).op
      (if h : opd C (w - (n + n)) 0 < w then tr n C cut (opd C (w - (n + n)) 0) else Fm.cst false)
      (if h : opd C (w - (n + n)) 1 < w then tr n C cut (opd C (w - (n + n)) 1) else Fm.cst false)
termination_by w

def ex (n : ℕ) (C : Circuit) (cut : ℕ → Option Bool) (w : ℕ) : Fm (n + n) :=
  mk (gateAt C (w - (n + n))).op
      (if opd C (w - (n + n)) 0 < w then tr n C cut (opd C (w - (n + n)) 0) else Fm.cst false)
      (if opd C (w - (n + n)) 1 < w then tr n C cut (opd C (w - (n + n)) 1) else Fm.cst false)

variable {n : ℕ}

lemma tr_eq (C : Circuit) (cut : ℕ → Option Bool) (w : ℕ) :
    tr n C cut w = if w < n + n then inLeaf n w else
      match cut (w - (n + n)) with
      | some b => Fm.cst b
      | none => ex n C cut w := by
  rw [tr]; simp only [ex, dite_eq_ite]

lemma inputs_two (l : List ℕ) (h : l.length = 2) : l = [l.getD 0 0, l.getD 1 0] := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h; rfl

lemma gateAt_mem (C : Circuit) (j : ℕ) (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  unfold gateAt; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

lemma opd_lt (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (j k : ℕ) (hj : j < C.gates.length)
    (hk : k < 2) : opd C j k < n + n + j := by
  have h2 := hC.2.2 _ (gateAt_mem C j hj)
  apply hC.2.1 j hj
  unfold opd
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

lemma wval (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (x : List Bool)
    (hx : x.length = n + n) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (n + n + j) false =
      opv (gateAt C j).op ((C.wires x).getD (opd C j 0) false) ((C.wires x).getD (opd C j 1) false) := by
  have hg : gateAt C j = C.gates[j] := by unfold gateAt; rw [List.getD_eq_getElem _ _ hj]
  have h2 := hC.2.2 _ (gateAt_mem C j hj)
  have hin : ∀ i ∈ (C.gates[j]).inputs, i < x.length + j := by
    intro i hi; rw [hx]; rw [← hg] at hi; exact hC.2.1 j hj i hi
  rw [wires_eq, ← hx, fold_gate _ _ _ hj hin, ← hg, inputs_two _ h2]
  rcases hC.1 _ (gateAt_mem C j hj) with h | h <;> simp [opv, h, GateOp.eval, opd]

lemma mono (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (x y : List Bool)
    (hx : x.length = n + n) (hy : y.length = n + n)
    (hxy : ∀ k, x.getD k false = true → y.getD k false = true) :
    ∀ w, (C.wires x).getD w false = true → (C.wires y).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h1 : w < n + n
    · rw [wires_eq, fold_lt _ _ _ (by omega)] at hw ⊢; exact hxy w hw
    by_cases h2 : w < n + n + C.gates.length
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
      have hj : j < C.gates.length := by omega
      rw [wval C hC x hx j hj] at hw
      rw [wval C hC y hy j hj]
      have a0 := ih _ (opd_lt C hC j 0 hj (by omega))
      have a1 := ih _ (opd_lt C hC j 1 hj (by omega))
      generalize (gateAt C j).op = op at *
      cases op <;> simp_all [opv] <;> tauto
    · rw [wires_eq, fold_ge _ _ _ (by omega)] at hw; exact absurd hw (by simp)

def zx (n : ℕ) (x : List Bool) : Fin (n + n) → Bool := fun w => x.getD w.val false

lemma inLeaf_ev (x : List Bool) (w : ℕ) (hw : w < n + n) :
    (inLeaf n w).ev (zx n x) = x.getD w false := by
  simp [inLeaf, hw, Fm.ev, zx]

lemma inLeaf_wc (lw : Fin (n + n) → ℕ) (w : ℕ) (hw : w < n + n) :
    (inLeaf n w).wc lw = lw ⟨w, hw⟩ := by
  simp [inLeaf, hw, Fm.wc]

variable (C : Circuit) (cut : ℕ → Option Bool)

lemma ex_eq (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (j : ℕ) (hj : j < C.gates.length) :
    ex n C cut (n + n + j) = mk (gateAt C j).op (tr n C cut (opd C j 0)) (tr n C cut (opd C j 1)) := by
  unfold ex
  simp only [show n + n + j - (n + n) = j by omega, if_pos (opd_lt C hC j 0 hj (by omega)),
    if_pos (opd_lt C hC j 1 hj (by omega))]

lemma evex_of (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (x : List Bool) (hx : x.length = n + n)
    (j : ℕ) (hj : j < C.gates.length)
    (ih : ∀ a < n + n + j, (tr n C cut a).ev (zx n x) = (C.wires x).getD a false) :
    (ex n C cut (n + n + j)).ev (zx n x) = (C.wires x).getD (n + n + j) false := by
  rw [ex_eq C cut hC j hj, mk_ev, wval C hC _ hx j hj,
    ih _ (opd_lt C hC j 0 hj (by omega)), ih _ (opd_lt C hC j 1 hj (by omega))]

lemma evtr (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (x : List Bool) (hx : x.length = n + n) (w0 : ℕ)
    (H : ∀ j b, cut j = some b → n + n + j < w0 → (C.wires x).getD (n + n + j) false = b) :
    ∀ w, w < w0 → w < n + n + C.gates.length →
      (tr n C cut w).ev (zx n x) = (C.wires x).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw0 hws
    rw [tr_eq]
    by_cases h1 : w < n + n
    · rw [if_pos h1, inLeaf_ev x w h1, wires_eq, fold_lt _ _ _ (by rw [hx]; exact h1)]
    rw [if_neg h1]
    obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
    simp only [show n + n + j - (n + n) = j by omega]
    cases hc : cut j with
    | some b => simp only [Fm.ev]; exact (H j b hc hw0).symm
    | none =>
      simp only
      exact evex_of C cut hC x hx j (by omega) (fun a ha => ih a ha (by omega) (by omega))

lemma evex_le (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (x : List Bool) (hx : x.length = n + n)
    (j : ℕ) (hj : j < C.gates.length)
    (ih : ∀ a < n + n + j, (C.wires x).getD a false = true → (tr n C cut a).ev (zx n x) = true) :
    (C.wires x).getD (n + n + j) false = true → (ex n C cut (n + n + j)).ev (zx n x) = true := by
  rw [ex_eq C cut hC j hj, mk_ev, wval C hC _ hx j hj]
  have a0 := ih _ (opd_lt C hC j 0 hj (by omega))
  have a1 := ih _ (opd_lt C hC j 1 hj (by omega))
  revert a0 a1
  generalize (C.wires x).getD (opd C j 0) false = b0
  generalize (C.wires x).getD (opd C j 1) false = b1
  generalize (tr n C cut (opd C j 0)).ev (zx n x) = c0
  generalize (tr n C cut (opd C j 1)).ev (zx n x) = c1
  generalize (gateAt C j).op = op
  cases op <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> simp [opv]

lemma evtr_le (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (x : List Bool) (hx : x.length = n + n) (w0 : ℕ)
    (H : ∀ j b, cut j = some b → n + n + j < w0 → (C.wires x).getD (n + n + j) false = true → b = true) :
    ∀ w, w < w0 → (C.wires x).getD w false = true → (tr n C cut w).ev (zx n x) = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw0 hv
    rw [tr_eq]
    by_cases h1 : w < n + n
    · rw [if_pos h1, inLeaf_ev x w h1]
      rwa [wires_eq, fold_lt _ _ _ (by rw [hx]; exact h1)] at hv
    rw [if_neg h1]
    obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
    simp only [show n + n + j - (n + n) = j by omega]
    by_cases hj : j < C.gates.length
    swap
    · rw [wires_eq, fold_ge _ _ _ (by rw [hx]; omega)] at hv; exact absurd hv (by simp)
    cases hc : cut j with
    | some b => simp only [Fm.ev]; exact H j b hc hw0 hv
    | none =>
      simp only
      exact evex_le C cut hC x hx j hj (fun a ha => ih a ha (by omega)) hv

lemma tr_congr (cut' : ℕ → Option Bool) :
    ∀ w, (∀ j, n + n + j ≤ w → cut j = cut' j) → tr n C cut w = tr n C cut' w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro h
    rw [tr_eq, tr_eq]
    by_cases h1 : w < n + n
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1, h (w - (n + n)) (by omega)]
    cases cut' (w - (n + n)) with
    | some b => rfl
    | none =>
      simp only [ex]
      congr 1
      · split_ifs with ha
        · exact ih _ ha (fun j hj => h j (by omega))
        · rfl
      · split_ifs with ha
        · exact ih _ ha (fun j hj => h j (by omega))
        · rfl

lemma ex_congr (cut' : ℕ → Option Bool) (w : ℕ) (h : ∀ j, n + n + j < w → cut j = cut' j) :
    ex n C cut w = ex n C cut' w := by
  simp only [ex]
  congr 1
  · split_ifs with ha
    · exact tr_congr C cut cut' _ (fun j hj => h j (by omega))
    · rfl
  · split_ifs with ha
    · exact tr_congr C cut cut' _ (fun j hj => h j (by omega))
    · rfl

lemma tr_shape (cut' : ℕ → Option Bool) (lw : Fin (n + n) → ℕ)
    (h : ∀ j, (cut j = none ↔ cut' j = none)) :
    ∀ w, (tr n C cut w).wc lw = (tr n C cut' w).wc lw := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rw [tr_eq, tr_eq]
    by_cases h1 : w < n + n
    · rw [if_pos h1, if_pos h1]
    rw [if_neg h1, if_neg h1]
    have hj := h (w - (n + n))
    cases hc : cut (w - (n + n)) with
    | some b =>
      cases hc' : cut' (w - (n + n)) with
      | some b' => rfl
      | none => rw [hc, hc'] at hj; simp at hj
    | none =>
      cases hc' : cut' (w - (n + n)) with
      | some b' => rw [hc, hc'] at hj; simp at hj
      | none =>
        simp only [ex, mk_wc]
        congr 1
        · split_ifs with ha
          · exact ih _ ha
          · rfl
        · split_ifs with ha
          · exact ih _ ha
          · rfl

lemma ex_shape (cut' : ℕ → Option Bool) (lw : Fin (n + n) → ℕ)
    (h : ∀ j, (cut j = none ↔ cut' j = none)) (w : ℕ) :
    (ex n C cut w).wc lw = (ex n C cut' w).wc lw := by
  simp only [ex, mk_wc]
  congr 1
  · split_ifs with ha
    · exact tr_shape C cut cut' lw h _
    · rfl
  · split_ifs with ha
    · exact tr_shape C cut cut' lw h _
    · rfl

lemma sum_count (L : List ℕ) (M : ℕ) (hL : ∀ a ∈ L, a < M) (φ : ℕ → ℕ) :
    (L.map φ).sum = ∑ u ∈ Finset.range M, φ u * L.count u := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun b hb => hL b (List.mem_cons_of_mem a hb))]
    simp only [List.count_cons, mul_add, Finset.sum_add_distrib, beq_iff_eq]
    have ha : a ∈ Finset.range M := Finset.mem_range.mpr (hL a List.mem_cons_self)
    simp [ha, add_comm]

lemma sum_flatMap (gs : List Gate) (φ : ℕ → ℕ) :
    ((gs.flatMap (fun g => g.inputs)).map φ).sum =
      ∑ j ∈ Finset.range gs.length, ((gs.getD j ⟨GateOp.or, []⟩).inputs.map φ).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons,
      Finset.sum_range_succ']
    simp [add_comm]

lemma key (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (lw : Fin (n + n) → ℕ)
    (htrim : ∀ j < C.gates.length,
      0 < (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))
    (hcut : ∀ j < C.gates.length,
      (cut j = none ↔ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j) < 2)) :
    ∑ j ∈ Finset.range C.gates.length,
      (if cut j ≠ none ∨ C.output = n + n + j then (ex n C cut (n + n + j)).wc lw else 0) =
      ∑ u ∈ Finset.range (n + n), (inLeaf n u).wc lw * (C.gates.flatMap (fun g => g.inputs)).count u := by
  set L := C.gates.flatMap (fun g => g.inputs) with hLdef
  set φ : ℕ → ℕ := fun u => (tr n C cut u).wc lw with hφ
  have hL : ∀ a ∈ L, a < n + n + C.gates.length := by
    intro a ha
    rw [hLdef, List.mem_flatMap] at ha
    obtain ⟨g, hg, ha⟩ := ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have : gateAt C j = C.gates[j] := by unfold gateAt; rw [List.getD_eq_getElem _ _ hj]
    have := hC.2.1 j hj a (by rw [this]; exact ha)
    omega
  have h1 := sum_count L _ hL φ
  have h2 := sum_flatMap C.gates φ
  rw [← hLdef] at h2
  have h3 : ∀ j ∈ Finset.range C.gates.length,
      ((C.gates.getD j ⟨GateOp.or, []⟩).inputs.map φ).sum = (ex n C cut (n + n + j)).wc lw := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2' := hC.2.2 _ (gateAt_mem C j hj)
    rw [ex_eq C cut hC j hj, mk_wc]
    change ((gateAt C j).inputs.map φ).sum = _
    rw [inputs_two _ h2']
    simp [φ, opd]
  rw [Finset.sum_congr rfl h3] at h2
  rw [Finset.sum_range_add] at h1
  have h5 : ∑ u ∈ Finset.range (n + n), φ u * L.count u =
      ∑ u ∈ Finset.range (n + n), (inLeaf n u).wc lw * L.count u := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_range] at hu
    simp only [φ]
    rw [tr_eq, if_pos hu]
  have h6 : ∀ j ∈ Finset.range C.gates.length, (ex n C cut (n + n + j)).wc lw =
      φ (n + n + j) * L.count (n + n + j) +
        (if cut j ≠ none ∨ C.output = n + n + j then (ex n C cut (n + n + j)).wc lw else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have ht := htrim j hj
    have hc := hcut j hj
    rw [List.count_append] at ht hc
    simp only [φ]
    rw [tr_eq, if_neg (by omega), show n + n + j - (n + n) = j by omega]
    cases hcj : cut j with
    | some b => simp [Fm.wc]
    | none =>
      simp only [hcj, true_iff] at hc
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hc ht
      by_cases ho : C.output = n + n + j
      · rw [if_pos ho] at hc ht
        rw [if_pos (Or.inr ho)]
        have : L.count (n + n + j) = 0 := by omega
        rw [this]; simp
      · rw [if_neg ho] at hc ht
        rw [if_neg (by simp [ho])]
        have : L.count (n + n + j) = 1 := by omega
        rw [this]; simp
  rw [Finset.sum_congr rfl h6, Finset.sum_add_distrib] at h2
  omega

end crown

def orL {N : ℕ} : List (Fm N) → Fm N
  | [] => Fm.cst false
  | f :: L => Fm.or f (orL L)

lemma orL_ev {N : ℕ} (z : Fin N → Bool) : ∀ L : List (Fm N), (orL L).ev z = L.any (fun f => f.ev z)
  | [] => rfl
  | f :: L => by simp [orL, Fm.ev, orL_ev z L]

lemma orL_wc {N : ℕ} (lw : Fin N → ℕ) : ∀ L : List (Fm N), (orL L).wc lw = (L.map (Fm.wc lw)).sum
  | [] => rfl
  | f :: L => by simp [orL, Fm.wc, orL_wc lw L]

lemma sum_filter_range (p : ℕ → Bool) (h : ℕ → ℕ) : ∀ m,
    (((List.range m).filter p).map h).sum = ∑ j ∈ Finset.range m, if p j = true then h j else 0
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
        sum_filter_range p h m, Finset.sum_range_succ]
      by_cases hp : p m <;> simp [hp]

lemma oneEach_lo {n : ℕ} (u v : Fin n) (w : ℕ) (hw : w < n) :
    (PEqualNP.Represents.oneEach u v).getD w false = decide (w = u.val) := by
  unfold PEqualNP.Represents.oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hw)]
  simp [hw, Fin.ext_iff]

lemma oneEach_hi {n : ℕ} (u v : Fin n) (w : ℕ) (hw : n ≤ w) (hw2 : w < n + n) :
    (PEqualNP.Represents.oneEach u v).getD w false = decide (w - n = v.val) := by
  unfold PEqualNP.Represents.oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; exact hw)]
  simp [show w - n < n by omega, Fin.ext_iff]

lemma oneEach_len {n : ℕ} (u v : Fin n) : (PEqualNP.Represents.oneEach u v).length = n + n := by
  simp [PEqualNP.Represents.oneEach]

def dbl (n : ℕ) (T : Finset (Fin n)) : List Bool :=
  List.ofFn (fun k : Fin n => decide (k ∈ T)) ++ List.ofFn (fun k : Fin n => decide (k ∈ T))

lemma dbl_len {n : ℕ} (T : Finset (Fin n)) : (dbl n T).length = n + n := by simp [dbl]

lemma dbl_lo {n : ℕ} (T : Finset (Fin n)) (w : ℕ) (hw : w < n) :
    (dbl n T).getD w false = decide ((⟨w, hw⟩ : Fin n) ∈ T) := by
  unfold dbl
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hw)]
  simp [hw]

lemma dbl_hi {n : ℕ} (T : Finset (Fin n)) (w : ℕ) (hw : n ≤ w) (hw2 : w - n < n) :
    (dbl n T).getD w false = decide ((⟨w - n, hw2⟩ : Fin n) ∈ T) := by
  unfold dbl
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; exact hw)]
  simp [hw2]

lemma dbl_single {n : ℕ} (i : Fin n) : dbl n {i} = PEqualNP.Represents.oneEach i i := by
  simp [dbl, PEqualNP.Represents.oneEach]

def pi (n : ℕ) : Fin (n + n) → Fin n := fun w =>
  if h : w.val < n then ⟨w.val, h⟩ else ⟨w.val - n, by omega⟩

lemma pi_lo {n : ℕ} (w : Fin (n + n)) (h : w.val < n) : pi n w = ⟨w.val, h⟩ := by simp [pi, h]

lemma pi_hi {n : ℕ} (w : Fin (n + n)) (h : ¬ w.val < n) : pi n w = ⟨w.val - n, by omega⟩ := by
  simp [pi, h]

lemma lift_dbl {n : ℕ} (T : Finset (Fin n)) : Fm.lift (pi n) T = zx n (dbl n T) := by
  funext w
  simp only [Fm.lift, zx]
  by_cases h : w.val < n
  · rw [dbl_lo T w.val h]; simp [pi_lo w h]
  · rw [dbl_hi T w.val (by omega) (by omega)]; simp [pi_hi w h]

lemma lift_empty {N n : ℕ} (π : Fin N → Fin n) : Fm.lift π ∅ = fun _ => false := by
  funext w; simp [Fm.lift]

section crown2
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership
variable {n : ℕ}

def pinsOf (C : Circuit) : List ℕ := C.gates.flatMap (fun g => g.inputs) ++ [C.output]

def LOf (C : Circuit) : List ℕ := C.gates.flatMap (fun g => g.inputs)

def forksOf (n : ℕ) (C : Circuit) : Finset ℕ :=
  (Finset.range C.gates.length).filter (fun j => 2 ≤ (pinsOf C).count (n + n + j))

def sigx (n : ℕ) (C : Circuit) (x : List Bool) : Finset ℕ :=
  (forksOf n C).filter (fun j => (C.wires x).getD (n + n + j) false = true)

def cutS (n : ℕ) (C : Circuit) (S : Finset ℕ) : ℕ → Option Bool := fun j =>
  if j ∈ forksOf n C then some (decide (j ∈ S)) else none

def XS (n : ℕ) (C : Circuit) (S : Finset ℕ) (j : ℕ) : Fm (n + n) := ex n C (cutS n C S) (n + n + j)

def excS (n : ℕ) (C : Circuit) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun j => (XS n C S j).ev (fun _ => false) = false)

def sig (n : ℕ) (C : Circuit) (i : Fin n) : Finset ℕ := sigx n C (PEqualNP.Represents.oneEach i i)

def exc (n : ℕ) (C : Circuit) (i : Fin n) : Finset ℕ := excS n C (sig n C i)

def hd (n : ℕ) (C : Circuit) (j : ℕ) : Prop := j ∈ forksOf n C ∨ C.output = n + n + j

instance (C : Circuit) (j : ℕ) : Decidable (hd n C j) := by unfold hd; infer_instance

def nmW (n : ℕ) (i : Fin n) : Fin (n + n) → ℕ := fun w => if pi n w = i then 1 else 0

def inW {N : ℕ} (u : Fin N) : Fin N → ℕ := fun w => if w = u then 1 else 0

def xw (i : Fin n) : Fin (n + n) := ⟨i.val, by omega⟩
def yw (i : Fin n) : Fin (n + n) := ⟨n + i.val, by omega⟩

lemma forks_lt (C : Circuit) (j : ℕ) (h : j ∈ forksOf n C) : j < C.gates.length := by
  simp only [forksOf, Finset.mem_filter, Finset.mem_range] at h; exact h.1

lemma sigx_sub (C : Circuit) (x : List Bool) : sigx n C x ⊆ forksOf n C := Finset.filter_subset _ _

lemma exc_sub (C : Circuit) (i : Fin n) : exc n C i ⊆ sig n C i := Finset.filter_subset _ _

lemma mem_sigx (C : Circuit) (x : List Bool) (j : ℕ) :
    j ∈ sigx n C x ↔ j ∈ forksOf n C ∧ (C.wires x).getD (n + n + j) false = true := by
  simp [sigx]

lemma cutS_none (C : Circuit) (S : Finset ℕ) (j : ℕ) : cutS n C S j = none ↔ j ∉ forksOf n C := by
  unfold cutS; split_ifs with h <;> simp [h]

lemma hcutS (C : Circuit) (S : Finset ℕ) : ∀ j < C.gates.length,
    (cutS n C S j = none ↔ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j) < 2) := by
  intro j hj
  rw [cutS_none, forksOf, Finset.mem_filter, Finset.mem_range]
  unfold pinsOf
  constructor
  · intro h; by_contra h'; exact h ⟨hj, by omega⟩
  · intro h h'; omega

variable (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)

include hC in
lemma XS_exact (x : List Bool) (hx : x.length = n + n) (j : ℕ) (hj : j < C.gates.length) :
    (XS n C (sigx n C x) j).ev (zx n x) = (C.wires x).getD (n + n + j) false := by
  unfold XS
  apply evex_of C _ hC x hx j hj
  intro a ha
  apply evtr C _ hC x hx (n + n + j) _ a ha (by omega)
  intro j' b hb _
  unfold cutS at hb
  split_ifs at hb with hf
  · simp only [Option.some.injEq] at hb
    rw [← hb]
    simp [mem_sigx, hf]

lemma XS_congr (S S' : Finset ℕ) (j : ℕ) (h : ∀ j' < j, (j' ∈ S ↔ j' ∈ S')) :
    XS n C S j = XS n C S' j := by
  unfold XS
  apply ex_congr
  intro j' hj'
  unfold cutS
  split_ifs
  · simp only [h j' (by omega)]
  · rfl

lemma XS_shape (S S' : Finset ℕ) (lw : Fin (n + n) → ℕ) (j : ℕ) :
    (XS n C S j).wc lw = (XS n C S' j).wc lw := by
  unfold XS
  apply ex_shape
  intro j'; rw [cutS_none, cutS_none]

include hC in
lemma mem_sig_iff (i : Fin n) (j : ℕ) :
    j ∈ sig n C i ↔ j ∈ forksOf n C ∧ (j ∈ exc n C i ∨ (XS n C (sig n C i) j).ev (fun _ => false) = true) := by
  constructor
  · intro h
    refine ⟨sigx_sub C _ h, ?_⟩
    by_cases he : (XS n C (sig n C i) j).ev (fun _ => false) = true
    · exact Or.inr he
    · left; simp only [exc, excS, Finset.mem_filter]; exact ⟨h, by simpa using he⟩
  · rintro ⟨hf, he | he⟩
    · exact exc_sub C i he
    · have hj := forks_lt C j hf
      have e2 := Fm.ev_mono (fun _ => false) (zx n (PEqualNP.Represents.oneEach i i)) _
        (fun _ _ h => absurd h (by simp)) he
      unfold sig at e2 ⊢
      rw [XS_exact C hC _ (oneEach_len i i) j hj] at e2
      rw [mem_sigx]; exact ⟨hf, e2⟩

include hC in
lemma recon (i k : Fin n) (h : exc n C i = exc n C k) : sig n C i = sig n C k := by
  have : ∀ j, (j ∈ sig n C i ↔ j ∈ sig n C k) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rw [mem_sig_iff C hC i j, mem_sig_iff C hC k j, h, XS_congr C _ _ j ih]
  exact Finset.ext this

end crown2

section crown3
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership
variable {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
  (htrim : ∀ j < C.gates.length, 0 < (pinsOf C).count (n + n + j))
  (hrep : ∀ u v : Fin n, C.eval (PEqualNP.Represents.oneEach u v) = decide (u ≠ v))
  (hout : C.output < n + n + C.gates.length)

include hrep in
lemma out_ge : n + n ≤ C.output := by
  by_contra h
  push Not at h
  have e := hrep (pi n ⟨C.output, h⟩) (pi n ⟨C.output, h⟩)
  simp only [ne_eq, not_true_eq_false, decide_false] at e
  unfold Circuit.eval at e
  rw [wires_eq, fold_lt _ _ _ (by rw [oneEach_len]; exact h)] at e
  by_cases h' : C.output < n
  · rw [oneEach_lo _ _ _ h'] at e; simp [pi_lo ⟨C.output, h⟩ h'] at e
  · rw [oneEach_hi _ _ _ (by omega) h] at e; simp [pi_hi ⟨C.output, h⟩ h'] at e

lemma cutS_ne (S : Finset ℕ) (j : ℕ) : (cutS n C S j ≠ none ∨ C.output = n + n + j) ↔ hd n C j := by
  rw [Ne, cutS_none]; simp [hd]

include hC htrim in
lemma key_gen (S : Finset ℕ) (lw : Fin (n + n) → ℕ) :
    ∑ j ∈ Finset.range C.gates.length, (if hd n C j then (XS n C S j).wc lw else 0) =
      ∑ u ∈ Finset.range (n + n), (inLeaf n u).wc lw * (LOf C).count u := by
  have := key C (cutS n C S) hC lw htrim (hcutS C S)
  unfold LOf
  rw [← this]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : hd n C j
  · rw [if_pos h, if_pos ((cutS_ne C S j).mpr h)]; rfl
  · rw [if_neg h, if_neg (mt (cutS_ne C S j).mp h)]

lemma lsum_name (i : Fin n) (L : List ℕ) :
    ∑ u ∈ Finset.range (n + n), (inLeaf n u).wc (nmW n i) * L.count u = L.count i.val + L.count (n + i.val) := by
  have e : ∀ u ∈ Finset.range (n + n), (inLeaf n u).wc (nmW n i) * L.count u =
      (if i.val = u then L.count u else 0) + (if n + i.val = u then L.count u else 0) := by
    intro u hu
    rw [Finset.mem_range] at hu
    rw [inLeaf_wc _ u hu]
    simp only [nmW]
    by_cases h : u < n
    · rw [pi_lo ⟨u, hu⟩ h]; simp only [Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
    · rw [pi_hi ⟨u, hu⟩ h]; simp only [Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have := i.isLt
  simp only [Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega)]

lemma lsum_wire (ws : Fin (n + n)) (L : List ℕ) :
    ∑ u ∈ Finset.range (n + n), (inLeaf n u).wc (inW ws) * L.count u = L.count ws.val := by
  have e : ∀ u ∈ Finset.range (n + n), (inLeaf n u).wc (inW ws) * L.count u =
      (if ws.val = u then L.count u else 0) := by
    intro u hu
    rw [Finset.mem_range] at hu
    rw [inLeaf_wc _ u hu]
    simp only [inW]
    by_cases e : u = ws.val
    · subst e; simp
    · rw [if_neg (fun h => e (by rw [← h])), if_neg (Ne.symm e)]; simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  simp

lemma nm_split (i : Fin n) (f : Fm (n + n)) :
    f.wc (nmW n i) = f.wc (inW (xw i)) + f.wc (inW (yw i)) := by
  rw [← Fm.wc_add]
  congr 1
  funext w
  simp only [nmW, inW, xw, yw]
  have := i.isLt
  by_cases h : w.val < n
  · rw [pi_lo w h]; simp only [Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  · rw [pi_hi w h]; simp only [Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega

lemma L_le_pins (u : ℕ) : (LOf C).count u ≤ (pinsOf C).count u := by
  unfold LOf pinsOf; rw [List.count_append]; omega

include hC in
lemma XS_agree (S : Finset ℕ) (x : List Bool) (hx : x.length = n + n) (j : ℕ) (hj : j < C.gates.length)
    (H : ∀ j' < j, j' ∈ forksOf n C → (C.wires x).getD (n + n + j') false = decide (j' ∈ S)) :
    (XS n C S j).ev (zx n x) = (C.wires x).getD (n + n + j) false := by
  unfold XS
  apply evex_of C _ hC x hx j hj
  intro a ha
  apply evtr C _ hC x hx (n + n + j) _ a ha (by omega)
  intro j' b hb hlt
  unfold cutS at hb
  split_ifs at hb with hf
  simp only [Option.some.injEq] at hb
  rw [← hb]; exact H j' (by omega) hf

include hC in
lemma XS_le (S : Finset ℕ) (x : List Bool) (hx : x.length = n + n) (j : ℕ) (hj : j < C.gates.length)
    (H : ∀ j' < j, j' ∈ forksOf n C → (C.wires x).getD (n + n + j') false = true → j' ∈ S) :
    (C.wires x).getD (n + n + j) false = true → (XS n C S j).ev (zx n x) = true := by
  unfold XS
  apply evex_le C _ hC x hx j hj
  intro a ha hva
  apply evtr_le C _ hC x hx (n + n + j) _ a ha hva
  intro j' b hb hlt hvj
  unfold cutS at hb
  split_ifs at hb with hf
  simp only [Option.some.injEq] at hb
  rw [← hb]; simpa using H j' (by omega) hf hvj

include hC hrep hout in
lemma noread (v : Fin n) (ws : Fin (n + n)) (P : List Bool) (hP : P.length = n + n)
    (hPle : ∀ w < n + n, P.getD w false = true →
      (PEqualNP.Represents.oneEach v v).getD w false = true ∨ w = ws.val)
    (hvc : ∀ j < C.gates.length, hd n C j → j ∉ sig n C v → (XS n C (sig n C v) j).wc (inW ws) = 0) :
    C.eval P = false := by
  have hDlen := oneEach_len v v
  have trans : ∀ j < C.gates.length, hd n C j → j ∉ sig n C v →
      (XS n C (sig n C v) j).ev (zx n P) = true →
      (C.wires (PEqualNP.Represents.oneEach v v)).getD (n + n + j) false = true := by
    intro j hj hh hns e1
    have e2 := Fm.ev_mono (zx n P) (zx n (PEqualNP.Represents.oneEach v v)) _ (fun w hw hz => by
      rcases hPle w.val w.isLt hz with h | h
      · exact h
      · exfalso; apply hw; rw [show w = ws from Fin.ext h]; exact hvc j hj hh hns) e1
    unfold sig at e2
    rwa [XS_exact C hC _ hDlen j hj] at e2
  have claim : ∀ j, j ∈ forksOf n C → j ∉ sig n C v → (C.wires P).getD (n + n + j) false = false := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hf hns
      by_contra hv
      have hv' : (C.wires P).getD (n + n + j) false = true := by simpa using hv
      have hj := forks_lt C j hf
      have e1 := XS_le C hC (sig n C v) P hP j hj (fun j' hj' hf' hvj => by
        by_contra hc; rw [ih j' hj' hf' hc] at hvj; exact absurd hvj (by simp)) hv'
      have := trans j hj (Or.inl hf) hns e1
      exact hns (by unfold sig; rw [mem_sigx]; exact ⟨hf, this⟩)
  have hge := out_ge C hrep
  obtain ⟨jo, hjo⟩ : ∃ jo, C.output = n + n + jo := ⟨C.output - (n + n), by omega⟩
  have hjoG : jo < C.gates.length := by omega
  have hDv : (C.wires (PEqualNP.Represents.oneEach v v)).getD (n + n + jo) false = false := by
    have := hrep v v; unfold Circuit.eval at this; rw [hjo] at this; simpa using this
  unfold Circuit.eval; rw [hjo]
  by_contra hPv
  have hPv' : (C.wires P).getD (n + n + jo) false = true := by simpa using hPv
  by_cases hf : jo ∈ forksOf n C
  · by_cases hs : jo ∈ sig n C v
    · unfold sig at hs; rw [mem_sigx] at hs; rw [hs.2] at hDv; exact absurd hDv (by simp)
    · rw [claim jo hf hs] at hPv'; exact absurd hPv' (by simp)
  · have hns : jo ∉ sig n C v := fun h => hf (sigx_sub C _ h)
    have e1 := XS_le C hC (sig n C v) P hP jo hjoG (fun j' hj' hf' hvj => by
        by_contra hc; rw [claim j' hf' hc] at hvj; exact absurd hvj (by simp)) hPv'
    have := trans jo hjoG (Or.inr hjo) hns e1
    rw [hDv] at this; exact absurd this (by simp)

include hC hrep hout in
lemma Kx (i v : Fin n) (hiv : i ≠ v)
    (h : ∀ j < C.gates.length, hd n C j → j ∉ sig n C v → (XS n C (sig n C v) j).wc (inW (xw i)) = 0) :
    False := by
  have := noread C hC hrep hout v (xw i) (PEqualNP.Represents.oneEach i v) (oneEach_len i v) ?_ h
  · rw [hrep i v] at this; simp [hiv] at this
  · intro w hw hP
    by_cases hlo : w < n
    · rw [oneEach_lo i v w hlo] at hP; right; simp at hP; simp [xw, hP]
    · rw [oneEach_hi i v w (by omega) hw] at hP; left; rw [oneEach_hi v v w (by omega) hw]; exact hP

include hC hrep hout in
lemma Ky (i v : Fin n) (hiv : i ≠ v)
    (h : ∀ j < C.gates.length, hd n C j → j ∉ sig n C v → (XS n C (sig n C v) j).wc (inW (yw i)) = 0) :
    False := by
  have := noread C hC hrep hout v (yw i) (PEqualNP.Represents.oneEach v i) (oneEach_len v i) ?_ h
  · rw [hrep v i] at this; simp [Ne.symm hiv] at this
  · intro w hw hP
    by_cases hlo : w < n
    · rw [oneEach_lo v i w hlo] at hP; left; rw [oneEach_lo v v w hlo]; exact hP
    · rw [oneEach_hi v i w (by omega) hw] at hP; right; simp at hP; simp [yw]; omega

lemma exists_ne (hn : 2 ≤ n) (i : Fin n) : ∃ v : Fin n, i ≠ v := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

include hC htrim hrep hout in
lemma reads_pos (hn : 2 ≤ n) (i : Fin n) : 1 ≤ (LOf C).count i.val ∧ 1 ≤ (LOf C).count (n + i.val) := by
  obtain ⟨v, hiv⟩ := exists_ne hn i
  constructor
  · by_contra h0
    apply Kx C hC hrep hout i v hiv
    intro j hj hh _
    have hk := key_gen C hC htrim (sig n C v) (inW (xw i))
    rw [lsum_wire] at hk
    have h0' : (LOf C).count (xw i).val = 0 := by simp only [xw]; omega
    rw [h0'] at hk
    have := (Finset.sum_eq_zero_iff.mp hk) j (Finset.mem_range.mpr hj)
    rwa [if_pos hh] at this
  · by_contra h0
    apply Ky C hC hrep hout i v hiv
    intro j hj hh _
    have hk := key_gen C hC htrim (sig n C v) (inW (yw i))
    rw [lsum_wire] at hk
    have h0' : (LOf C).count (yw i).val = 0 := by simp only [yw]; omega
    rw [h0'] at hk
    have := (Finset.sum_eq_zero_iff.mp hk) j (Finset.mem_range.mpr hj)
    rwa [if_pos hh] at this

def rootb (n : ℕ) (C : Circuit) (S : Finset ℕ) (j : ℕ) : Bool :=
  decide ((j ∈ forksOf n C ∧ j ∉ S) ∨ (j ∉ forksOf n C ∧ C.output = n + n + j))

def Phi (n : ℕ) (C : Circuit) (S : Finset ℕ) : Fm (n + n) :=
  orL (((List.range C.gates.length).filter (rootb n C S)).map (XS n C S))

lemma Phi_wc (S : Finset ℕ) (lw : Fin (n + n) → ℕ) :
    (Phi n C S).wc lw = ∑ j ∈ Finset.range C.gates.length,
      (if rootb n C S j = true then (XS n C S j).wc lw else 0) := by
  unfold Phi; rw [orL_wc, List.map_map]; exact sum_filter_range _ _ _

lemma Phi_ev (S : Finset ℕ) (z : Fin (n + n) → Bool) :
    (Phi n C S).ev z = true ↔ ∃ j < C.gates.length, rootb n C S j = true ∧ (XS n C S j).ev z = true := by
  unfold Phi
  rw [orL_ev, List.any_eq_true]
  constructor
  · rintro ⟨f, hf, he⟩
    rw [List.mem_map] at hf
    obtain ⟨j, hj, rfl⟩ := hf
    rw [List.mem_filter, List.mem_range] at hj
    exact ⟨j, hj.1, hj.2, he⟩
  · rintro ⟨j, hj, hr, he⟩
    exact ⟨XS n C S j, List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, hr⟩, rfl⟩, he⟩

include hC in
lemma exc_pos (i : Fin n) (j : ℕ) (h : j ∈ exc n C i) : 1 ≤ (XS n C (sig n C i) j).wc (nmW n i) := by
  have hs := exc_sub C i h
  have hf := sigx_sub C _ hs
  have hj := forks_lt C j hf
  have h0 : (XS n C (sig n C i) j).ev (fun _ => false) = false := (Finset.mem_filter.mp h).2
  have h1 : (XS n C (sig n C i) j).ev (zx n (PEqualNP.Represents.oneEach i i)) = true := by
    have hs' := hs
    unfold sig at hs' ⊢
    rw [XS_exact C hC _ (oneEach_len i i) j hj]; exact ((mem_sigx C _ j).mp hs').2
  exact Fm.ncnt_pos (pi n) i _ (by rw [lift_empty]; exact h0) (by rw [lift_dbl, dbl_single]; exact h1)

lemma exc_hd (i : Fin n) (j : ℕ) (h : j ∈ exc n C i) : hd n C j :=
  Or.inl (sigx_sub C _ (exc_sub C i h))

include hC htrim in
lemma budget2 (i : Fin n) :
    (Phi n C (sig n C i)).wc (nmW n i) + (exc n C i).card ≤ (LOf C).count i.val + (LOf C).count (n + i.val) := by
  have hcard : ∑ j ∈ Finset.range C.gates.length, (if j ∈ exc n C i then 1 else 0) = (exc n C i).card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
    intro j hj; exact Finset.mem_range.mpr (forks_lt C j (sigx_sub C _ (exc_sub C i hj)))
  rw [Phi_wc, ← hcard, ← Finset.sum_add_distrib, ← lsum_name i (LOf C), ← key_gen C hC htrim (sig n C i)]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : j ∈ exc n C i
  · have hs := exc_sub C i he
    have hr : rootb n C (sig n C i) j = false := by
      simp only [rootb, decide_eq_false_iff_not, not_or, not_and, not_not]
      exact ⟨fun _ => hs, fun h => absurd (sigx_sub C _ hs) h⟩
    rw [if_pos he, if_pos (exc_hd C i j he)]
    simp only [hr, Bool.false_eq_true, ↓reduceIte, zero_add]
    exact exc_pos C hC i j he
  · rw [if_neg he, add_zero]
    by_cases hr : rootb n C (sig n C i) j = true
    · have hh : hd n C j := by
        simp only [rootb, decide_eq_true_eq] at hr
        rcases hr with h | h
        · exact Or.inl h.1
        · exact Or.inr h.2
      rw [if_pos hr, if_pos hh]
    · rw [if_neg hr]; exact Nat.zero_le _

include hC htrim in
lemma allexc (i : Fin n) (hq : (LOf C).count i.val + (LOf C).count (n + i.val) ≤ (exc n C i).card) :
    ∀ j < C.gates.length, (if hd n C j then (XS n C (sig n C i) j).wc (nmW n i) else 0) =
      (if j ∈ exc n C i then 1 else 0) := by
  have hle : ∀ j ∈ Finset.range C.gates.length, (if j ∈ exc n C i then 1 else 0) ≤
      (if hd n C j then (XS n C (sig n C i) j).wc (nmW n i) else 0) := by
    intro j _
    by_cases he : j ∈ exc n C i
    · rw [if_pos he, if_pos (exc_hd C i j he)]; exact exc_pos C hC i j he
    · rw [if_neg he]; exact Nat.zero_le _
  have hcard : ∑ j ∈ Finset.range C.gates.length, (if j ∈ exc n C i then 1 else 0) = (exc n C i).card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
    intro j hj; exact Finset.mem_range.mpr (forks_lt C j (sigx_sub C _ (exc_sub C i hj)))
  have hsum := key_gen C hC htrim (sig n C i) (nmW n i)
  rw [lsum_name] at hsum
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) (by omega))
  intro j hj
  exact (heq j (Finset.mem_range.mpr hj)).symm

def Ex (n : ℕ) (C : Circuit) (i : Fin n) : Finset ℕ :=
  (exc n C i).filter (fun j => 1 ≤ (XS n C (sig n C i) j).wc (inW (xw i)))

def Ey (n : ℕ) (C : Circuit) (i : Fin n) : Finset ℕ :=
  (exc n C i).filter (fun j => 1 ≤ (XS n C (sig n C i) j).wc (inW (yw i)))

def mI (n : ℕ) (C : Circuit) (i : Fin n) : Finset ℕ :=
  if (Ex n C i).card ≤ (Ey n C i).card then Ex n C i else Ey n C i

include hC htrim in
lemma ae_zero_x (i : Fin n) (hq : (LOf C).count i.val + (LOf C).count (n + i.val) ≤ (exc n C i).card)
    (S' : Finset ℕ) : ∀ j < C.gates.length, hd n C j → j ∉ Ex n C i →
      (XS n C S' j).wc (inW (xw i)) = 0 := by
  intro j hj hh hE
  rw [XS_shape C S' (sig n C i)]
  have := allexc C hC htrim i hq j hj
  rw [if_pos hh, nm_split] at this
  by_cases he : j ∈ exc n C i
  · rw [if_pos he] at this
    have : ¬ 1 ≤ (XS n C (sig n C i) j).wc (inW (xw i)) := fun h1 =>
      hE (Finset.mem_filter.mpr ⟨he, h1⟩)
    omega
  · rw [if_neg he] at this; omega

include hC htrim in
lemma ae_zero_y (i : Fin n) (hq : (LOf C).count i.val + (LOf C).count (n + i.val) ≤ (exc n C i).card)
    (S' : Finset ℕ) : ∀ j < C.gates.length, hd n C j → j ∉ Ey n C i →
      (XS n C S' j).wc (inW (yw i)) = 0 := by
  intro j hj hh hE
  rw [XS_shape C S' (sig n C i)]
  have := allexc C hC htrim i hq j hj
  rw [if_pos hh, nm_split] at this
  by_cases he : j ∈ exc n C i
  · rw [if_pos he] at this
    have : ¬ 1 ≤ (XS n C (sig n C i) j).wc (inW (yw i)) := fun h1 =>
      hE (Finset.mem_filter.mpr ⟨he, h1⟩)
    omega
  · rw [if_neg he] at this; omega

include hC htrim in
lemma ae_card (i : Fin n) (hq : (LOf C).count i.val + (LOf C).count (n + i.val) ≤ (exc n C i).card) :
    (Ex n C i).card + (Ey n C i).card = (exc n C i).card := by
  have e : Ey n C i = (exc n C i).filter (fun j => ¬ 1 ≤ (XS n C (sig n C i) j).wc (inW (xw i))) := by
    unfold Ey
    apply Finset.filter_congr
    intro j he
    have := allexc C hC htrim i hq j (forks_lt C j (sigx_sub C _ (exc_sub C i he)))
    rw [if_pos (exc_hd C i j he), if_pos he, nm_split] at this
    omega
  rw [e]
  exact Finset.card_filter_add_card_filter_not _

include hC htrim hrep hout in
lemma ae_pos (hn : 2 ≤ n) (i : Fin n)
    (hq : (LOf C).count i.val + (LOf C).count (n + i.val) ≤ (exc n C i).card) :
    1 ≤ (Ex n C i).card ∧ 1 ≤ (Ey n C i).card := by
  obtain ⟨v, hiv⟩ := exists_ne hn i
  constructor
  · by_contra h0
    have hE : Ex n C i = ∅ := Finset.card_eq_zero.mp (by omega)
    apply Kx C hC hrep hout i v hiv
    intro j hj hh _
    exact ae_zero_x C hC htrim i hq (sig n C v) j hj hh (by rw [hE]; simp)
  · by_contra h0
    have hE : Ey n C i = ∅ := Finset.card_eq_zero.mp (by omega)
    apply Ky C hC hrep hout i v hiv
    intro j hj hh _
    exact ae_zero_y C hC htrim i hq (sig n C v) j hj hh (by rw [hE]; simp)

lemma mI_sub (i : Fin n) : mI n C i ⊆ exc n C i := by
  unfold mI; split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.filter_subset _ _

include hC htrim hrep hout in
lemma mI_card (hn : 2 ≤ n) (i : Fin n)
    (hq : (LOf C).count i.val + (LOf C).count (n + i.val) ≤ (exc n C i).card) :
    1 ≤ (mI n C i).card ∧ 2 * (mI n C i).card ≤ (exc n C i).card := by
  have h1 := ae_card C hC htrim i hq
  have h2 := ae_pos C hC htrim hrep hout hn i hq
  unfold mI; split_ifs <;> omega

include hC htrim hrep hout in
lemma mI_inj (u v : Fin n)
    (hqu : (LOf C).count u.val + (LOf C).count (n + u.val) ≤ (exc n C u).card)
    (h : mI n C u = mI n C v) : u = v := by
  by_contra huv
  have hsub : mI n C v ⊆ sig n C v := (mI_sub C v).trans (exc_sub C v)
  by_cases hc : (Ex n C u).card ≤ (Ey n C u).card
  · have hm : mI n C u = Ex n C u := by unfold mI; rw [if_pos hc]
    apply Kx C hC hrep hout u v huv
    intro j hj hh hns
    apply ae_zero_x C hC htrim u hqu (sig n C v) j hj hh
    intro hjE; apply hns; apply hsub; rw [← h, hm]; exact hjE
  · have hm : mI n C u = Ey n C u := by unfold mI; rw [if_neg hc]
    apply Ky C hC hrep hout u v huv
    intro j hj hh hns
    apply ae_zero_y C hC htrim u hqu (sig n C v) j hj hh
    intro hjE; apply hns; apply hsub; rw [← h, hm]; exact hjE

omit hout in
include hC hrep in
lemma Phi_diag (i : Fin n) (S : Finset ℕ) (hS : sig n C i = S) :
    (Phi n C S).ev (zx n (PEqualNP.Represents.oneEach i i)) = false := by
  by_contra h
  have h' : (Phi n C S).ev (zx n (PEqualNP.Represents.oneEach i i)) = true := by simpa using h
  obtain ⟨j, hj, hr, he⟩ := (Phi_ev C S _).mp h'
  subst hS
  have he' := he
  unfold sig at he'
  rw [XS_exact C hC _ (oneEach_len i i) j hj] at he'
  simp only [rootb, decide_eq_true_eq] at hr
  rcases hr with ⟨hf, hns⟩ | ⟨_, ho⟩
  · exact hns (by unfold sig; rw [mem_sigx]; exact ⟨hf, he'⟩)
  · have := hrep i i
    unfold Circuit.eval at this
    rw [ho, he'] at this; simp at this

include hC hrep hout in
lemma Phi_pair (u v : Fin n) (huv : u ≠ v) (S : Finset ℕ) (hS : sig n C u = S) :
    (Phi n C S).ev (zx n (dbl n {u, v})) = true := by
  set P := dbl n {u, v} with hPdef
  have hP : P.length = n + n := dbl_len _
  have hge1 : ∀ k, (PEqualNP.Represents.oneEach u v).getD k false = true → P.getD k false = true := by
    intro k hk
    by_cases hlo : k < n
    · rw [oneEach_lo u v k hlo] at hk
      rw [hPdef, dbl_lo _ k hlo]; simp at hk ⊢; left; exact Fin.ext hk
    · by_cases hhi : k < n + n
      · rw [oneEach_hi u v k (by omega) hhi] at hk
        rw [hPdef, dbl_hi _ k (by omega) (by omega)]; simp at hk ⊢; right; exact Fin.ext hk
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [oneEach_len]; omega)] at hk
        simp at hk
  have hge2 : ∀ k, (PEqualNP.Represents.oneEach u u).getD k false = true → P.getD k false = true := by
    intro k hk
    by_cases hlo : k < n
    · rw [oneEach_lo u u k hlo] at hk
      rw [hPdef, dbl_lo _ k hlo]; simp at hk ⊢; left; exact Fin.ext hk
    · by_cases hhi : k < n + n
      · rw [oneEach_hi u u k (by omega) hhi] at hk
        rw [hPdef, dbl_hi _ k (by omega) (by omega)]; simp at hk ⊢; left; exact Fin.ext hk
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [oneEach_len]; omega)] at hk
        simp at hk
  have hPeval : C.eval P = true := by
    have := hrep u v; rw [decide_eq_true huv] at this
    exact mono C hC _ _ (oneEach_len u v) hP hge1 _ this
  have hSsub : ∀ j ∈ S, (C.wires P).getD (n + n + j) false = true := by
    intro j hj
    rw [← hS] at hj; unfold sig at hj; rw [mem_sigx] at hj
    exact mono C hC _ _ (oneEach_len u u) hP hge2 _ hj.2
  rw [Phi_ev]
  by_cases hA : ∃ j, j ∈ forksOf n C ∧ j ∉ S ∧ (C.wires P).getD (n + n + j) false = true
  · classical
    have hspec := Nat.find_spec hA
    have hj := forks_lt C _ hspec.1
    refine ⟨Nat.find hA, hj, ?_, ?_⟩
    · simp only [rootb, decide_eq_true_eq]; exact Or.inl ⟨hspec.1, hspec.2.1⟩
    · rw [XS_agree C hC S P hP _ hj]
      · exact hspec.2.2
      · intro j' hj' hf'
        by_cases hs : j' ∈ S
        · rw [hSsub j' hs]; simp [hs]
        · have := Nat.find_min hA hj'
          simp only [not_and] at this
          have := this hf' hs
          simp [hs] at this ⊢; exact this
  · push Not at hA
    have hge := out_ge C hrep
    obtain ⟨jo, hjo⟩ : ∃ jo, C.output = n + n + jo := ⟨C.output - (n + n), by omega⟩
    have hjoG : jo < C.gates.length := by omega
    have hPo : (C.wires P).getD (n + n + jo) false = true := by
      unfold Circuit.eval at hPeval; rwa [hjo] at hPeval
    by_cases hf : jo ∈ forksOf n C
    · exfalso
      by_cases hs : jo ∈ S
      · rw [← hS] at hs; unfold sig at hs; rw [mem_sigx] at hs
        have := hrep u u; unfold Circuit.eval at this; rw [hjo, hs.2] at this; simp at this
      · have := hA jo hf hs; rw [hPo] at this; simp at this
    · refine ⟨jo, hjoG, ?_, ?_⟩
      · simp only [rootb, decide_eq_true_eq]; exact Or.inr ⟨hf, hjo⟩
      · rw [XS_agree C hC S P hP _ hjoG]
        · exact hPo
        · intro j' _ hf'
          by_cases hs : j' ∈ S
          · rw [hSsub j' hs]; simp [hs]
          · have := hA j' hf' hs; simp [hs] at this ⊢; exact this

include hC htrim hrep hout in
lemma class_bound (t : ℕ) (E : Finset ℕ) (B : Finset (Fin n))
    (hB : ∀ i ∈ B, exc n C i = E ∧ (pinsOf C).count i.val + (pinsOf C).count (n + i.val) ≤ t) :
    B.card ≤ 2 ^ (t - E.card) := by
  rcases B.eq_empty_or_nonempty with h | ⟨i0, hi0⟩
  · simp [h]
  have hsig : ∀ i ∈ B, sig n C i = sig n C i0 := fun i hi =>
    recon C hC i i0 ((hB i hi).1.trans (hB i0 hi0).1.symm)
  apply Fm.kraft_card (pi n) (Phi n C (sig n C i0)) B (t - E.card)
  · intro i hi; rw [lift_dbl, dbl_single]; exact Phi_diag C hC hrep i _ (hsig i hi)
  · intro i hi j hj hij; rw [lift_dbl]; exact Phi_pair C hC hrep hout i j hij _ (hsig i hi)
  · intro i hi
    have hb := budget2 C hC htrim i
    rw [hsig i hi, (hB i hi).1] at hb
    have hq := (hB i hi).2
    have h1 := L_le_pins C i.val
    have h2 := L_le_pins C (n + i.val)
    show (Phi n C (sig n C i0)).wc (nmW n i) ≤ t - E.card
    omega

include hC htrim hrep hout in
theorem countN (hn : 2 ≤ n) (t : ℕ) :
    (Finset.univ.filter (fun i : Fin n => (pinsOf C).count i.val + (pinsOf C).count (n + i.val) ≤ t)).card ≤
      (∑ j ∈ Finset.range t, (forksOf n C).card.choose j * 2 ^ (t - j)) +
      (∑ a ∈ Finset.Icc 1 (t / 2), (forksOf n C).card.choose a) := by
  set N := Finset.univ.filter (fun i : Fin n => (pinsOf C).count i.val + (pinsOf C).count (n + i.val) ≤ t)
    with hN
  set F := forksOf n C with hF
  have hexcF : ∀ i, exc n C i ⊆ F := fun i => (exc_sub C i).trans (sigx_sub C _)
  rw [← Finset.card_filter_add_card_filter_not (s := N) (fun i => (exc n C i).card < t)]
  apply Nat.add_le_add
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (exc n C i).card) (t := Finset.range t)
      (by intro i hi; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.card_eq_sum_card_fiberwise (f := fun i => exc n C i) (t := F.powersetCard j)
      (by intro i hi; exact Finset.mem_coe.mpr
            (Finset.mem_powersetCard.mpr ⟨hexcF i, (Finset.mem_filter.mp hi).2⟩))]
    calc _ ≤ ∑ E ∈ F.powersetCard j, 2 ^ (t - j) := by
          apply Finset.sum_le_sum
          intro E hE
          have hEc := (Finset.mem_powersetCard.mp hE).2
          rw [← hEc]
          apply class_bound C hC htrim hrep hout t E
          intro i hi
          simp only [Finset.mem_filter] at hi
          refine ⟨hi.2, ?_⟩
          have := hi.1.1.1
          rw [hN, Finset.mem_filter] at this; exact this.2
      _ = F.card.choose j * 2 ^ (t - j) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  · set N2 := N.filter (fun i => ¬ (exc n C i).card < t) with hN2
    have hq : ∀ i ∈ N2, (LOf C).count i.val + (LOf C).count (n + i.val) ≤ (exc n C i).card ∧
        (exc n C i).card = t := by
      intro i hi
      rw [hN2, Finset.mem_filter, hN, Finset.mem_filter] at hi
      have hb := budget2 C hC htrim i
      have h1 := L_le_pins C i.val
      have h2 := L_le_pins C (n + i.val)
      omega
    calc N2.card ≤ ((Finset.Icc 1 (t / 2)).biUnion (fun a => F.powersetCard a)).card := by
          apply Finset.card_le_card_of_injOn (mI n C)
          · intro i hi
            have hi' : i ∈ N2 := Finset.mem_coe.mp hi
            have := hq i hi'
            have hc := mI_card C hC htrim hrep hout hn i this.1
            apply Finset.mem_coe.mpr
            rw [Finset.mem_biUnion]
            refine ⟨(mI n C i).card, Finset.mem_Icc.mpr ⟨hc.1, ?_⟩,
              Finset.mem_powersetCard.mpr ⟨(mI_sub C i).trans (hexcF i), rfl⟩⟩
            have := Nat.le_div_iff_mul_le (show 0 < 2 by norm_num) |>.mpr (show (mI n C i).card * 2 ≤ t by omega)
            exact this
          · intro u hu v _ huv
            exact mI_inj C hC htrim hrep hout u v (hq u (Finset.mem_coe.mp hu)).1 huv
      _ ≤ ∑ a ∈ Finset.Icc 1 (t / 2), (F.powersetCard a).card := Finset.card_biUnion_le
      _ = _ := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.card_powersetCard]

lemma L_len (gs : List Gate) (h : ∀ g ∈ gs, g.inputs.length = 2) :
    (gs.flatMap (fun g => g.inputs)).length = 2 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      h g List.mem_cons_self, List.length_cons]
    ring

include hC hout in
lemma pins_sum : ∑ u ∈ Finset.range (n + n + C.gates.length), (pinsOf C).count u = 2 * C.gates.length + 1 := by
  have hall : ∀ a ∈ pinsOf C, a < n + n + C.gates.length := by
    intro a ha
    unfold pinsOf at ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · rw [List.mem_flatMap] at ha
      obtain ⟨g, hg, ha⟩ := ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      have : gateAt C j = C.gates[j] := by unfold gateAt; rw [List.getD_eq_getElem _ _ hj]
      have := hC.2.1 j hj a (by rw [this]; exact ha)
      omega
    · simp at ha; omega
  have := sum_count (pinsOf C) _ hall (fun _ => 1)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, one_mul] at this
  rw [← this]
  unfold pinsOf
  rw [List.length_append, L_len C.gates hC.2.2]
  simp

include hC hout htrim in
lemma q_sum : (∑ i : Fin n, ((pinsOf C).count i.val + (pinsOf C).count (n + i.val))) + C.gates.length +
    (forksOf n C).card ≤ 2 * C.gates.length + 1 := by
  have h := pins_sum C hC hout
  rw [Finset.sum_range_add, Finset.sum_range_add] at h
  have e1 : (∑ i : Fin n, ((pinsOf C).count i.val + (pinsOf C).count (n + i.val))) =
      ∑ k ∈ Finset.range n, (pinsOf C).count k + ∑ k ∈ Finset.range n, (pinsOf C).count (n + k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (pinsOf C).count k + (pinsOf C).count (n + k)) n,
      Finset.sum_add_distrib]
  have e2 : C.gates.length + (forksOf n C).card ≤
      ∑ k ∈ Finset.range C.gates.length, (pinsOf C).count (n + n + k) := by
    have : ∑ k ∈ Finset.range C.gates.length, (1 + if 2 ≤ (pinsOf C).count (n + n + k) then 1 else 0) =
        C.gates.length + (forksOf n C).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ← Finset.card_filter]
      rfl
    rw [← this]
    apply Finset.sum_le_sum
    intro k hk
    have := htrim k (Finset.mem_range.mp hk)
    split_ifs <;> omega
  omega

end crown3

theorem main (n : ℕ) (C : Circuit) (hn : 2 ≤ n) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (htrim : ∀ j : Fin C.size, 0 < (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j.val))
    (hrep : PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C) :
    (∀ t : ℕ, 2 ≤ t →
      (Finset.univ.filter (fun i : Fin n =>
          (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count i.val +
          (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + i.val) ≤ t)).card ≤
        ((∑ j ∈ Finset.range t, ((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card.choose j * 2^(t-j)) +
          (∑ a ∈ Finset.Icc 1 (t/2), ((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card.choose a)) ∧
      (t+1)*n + ((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card ≤
        C.size + 1 + (t-1) * ((∑ j ∈ Finset.range t, ((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card.choose j * 2^(t-j)) +
          (∑ a ∈ Finset.Icc 1 (t/2), ((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card.choose a))) ∧
    (C.size < 4*n → n + ((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card ≤
      48 + 27 * ((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card +
      15 * (((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card).choose 2 +
      6 * (((Finset.range C.size).filter (fun j =>
            2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))).card).choose 3) := by
  have htrim' : ∀ j < C.gates.length, 0 < (pinsOf C).count (n + n + j) := fun j hj => htrim ⟨j, hj⟩
  have hrep' : ∀ u v : Fin n, C.eval (PEqualNP.Represents.oneEach u v) = decide (u ≠ v) := hrep
  have hout' : C.output < n + n + C.gates.length := hout
  change (∀ t : ℕ, 2 ≤ t →
      (Finset.univ.filter (fun i : Fin n => (pinsOf C).count i.val + (pinsOf C).count (n + i.val) ≤ t)).card ≤
        ((∑ j ∈ Finset.range t, (forksOf n C).card.choose j * 2^(t-j)) +
          (∑ a ∈ Finset.Icc 1 (t/2), (forksOf n C).card.choose a)) ∧
      (t+1)*n + (forksOf n C).card ≤ C.gates.length + 1 + (t-1) *
        ((∑ j ∈ Finset.range t, (forksOf n C).card.choose j * 2^(t-j)) +
          (∑ a ∈ Finset.Icc 1 (t/2), (forksOf n C).card.choose a))) ∧
    (C.gates.length < 4*n → n + (forksOf n C).card ≤ 48 + 27 * (forksOf n C).card +
      15 * ((forksOf n C).card).choose 2 + 6 * ((forksOf n C).card).choose 3)
  have partB : ∀ t : ℕ,
      (t+1)*n + (forksOf n C).card ≤ C.gates.length + 1 + (t-1) *
        ((∑ j ∈ Finset.range t, (forksOf n C).card.choose j * 2^(t-j)) +
          (∑ a ∈ Finset.Icc 1 (t/2), (forksOf n C).card.choose a)) := by
    intro t
    have hN := countN C hC htrim' hrep' hout' hn t
    have hqs := q_sum C hC htrim' hout'
    have hq2 : ∀ i : Fin n, 2 ≤ (pinsOf C).count i.val + (pinsOf C).count (n + i.val) := by
      intro i
      have := reads_pos C hC htrim' hrep' hout' hn i
      have h1 := L_le_pins C i.val
      have h2 := L_le_pins C (n + i.val)
      omega
    have h1 : ∑ i : Fin n, (t + 1) ≤ ∑ i : Fin n, (((pinsOf C).count i.val + (pinsOf C).count (n + i.val)) +
        (t - 1) * (if (pinsOf C).count i.val + (pinsOf C).count (n + i.val) ≤ t then 1 else 0)) := by
      apply Finset.sum_le_sum; intro i _
      have := hq2 i
      split_ifs with h <;> omega
    have e1 : ∑ i : Fin n, (t + 1) = n * (t + 1) := by simp
    have e2 : ∑ i : Fin n, (((pinsOf C).count i.val + (pinsOf C).count (n + i.val)) +
        (t - 1) * (if (pinsOf C).count i.val + (pinsOf C).count (n + i.val) ≤ t then 1 else 0)) =
        ∑ i : Fin n, ((pinsOf C).count i.val + (pinsOf C).count (n + i.val)) +
        (t - 1) * (Finset.univ.filter (fun i : Fin n =>
          (pinsOf C).count i.val + (pinsOf C).count (n + i.val) ≤ t)).card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]
    rw [e1, e2] at h1
    have h3 := Nat.mul_le_mul_left (t - 1) hN
    nlinarith
  refine ⟨fun t _ => ⟨countN C hC htrim' hrep' hout' hn t, partB t⟩, ?_⟩
  intro hsz
  have := partB 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show (4:ℕ)/2 = 2 by rfl,
    show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_insert (show (1:ℕ) ∉ ({2} : Finset ℕ) by simp),
    Finset.sum_singleton, Nat.choose_zero_right, Nat.choose_one_right] at this
  norm_num at this
  omega

end PEqualNP.Outside.L_lib_2506_aux

theorem PEqualNP.Outside.L_lib_2506 :
(
let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let q := fun (i : Fin n) => (pins C).count i.val + (pins C).count (n+i.val)
  let f := forks.card
  (∀ t : ℕ, 2 ≤ t →
    let U := (∑ j ∈ Finset.range t, f.choose j * 2^(t-j)) +
      (∑ a ∈ Finset.Icc 1 (t/2), f.choose a)
    (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤ U ∧
      (t+1)*n + f ≤ C.size + 1 + (t-1)*U) ∧
  (C.size < 4*n → n+f ≤ 48 + 27*f + 15*f.choose 2 + 6*f.choose 3)
) := by
  intro pins n C hn hC hout htrim hrep forks q f
  exact PEqualNP.Outside.L_lib_2506_aux.main n C hn hC hout htrim hrep
