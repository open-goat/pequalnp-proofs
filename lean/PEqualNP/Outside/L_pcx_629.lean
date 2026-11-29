import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PEqualNP.Outside.L_pcx_629_aux

def col (h : ℤ) : Fin 3 := Fin.ofNat 3 ((h % 3).toNat)

lemma col_val (h : ℤ) : (col h).val = (h % 3).toNat := by
  have h1 : 0 ≤ h % 3 := Int.emod_nonneg h (by decide)
  have h2 : h % 3 < 3 := Int.emod_lt_of_pos h (by decide)
  have h3 : (h % 3).toNat < 3 := by omega
  simp [col, Fin.ofNat, Nat.mod_eq_of_lt h3]

lemma col_eq_iff (a b : ℤ) : col a = col b ↔ a % 3 = b % 3 := by
  have ha1 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have ha2 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hb1 : 0 ≤ b % 3 := Int.emod_nonneg b (by decide)
  have hb2 : b % 3 < 3 := Int.emod_lt_of_pos b (by decide)
  constructor
  · intro h; have hv := congrArg Fin.val h; rw [col_val, col_val] at hv; omega
  · intro h; apply Fin.ext; rw [col_val, col_val, h]

lemma col_ne_of_abs_one (a b : ℤ) (h : |a - b| = 1) : col a ≠ col b := by
  intro heq; rw [col_eq_iff] at heq
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1 <;> omega

lemma eq_of_abs_one_col_eq (a b c : ℤ) (ha : |a - c| = 1) (hb : |b - c| = 1) (hcol : col a = col b) :
    a = b := by
  rw [col_eq_iff] at hcol
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha with h1 | h1 <;>
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hb with h2 | h2 <;> omega

lemma exists_step_two (a : ℤ) (c : Fin 3) (hne : c ≠ col a) :
    ∃ δ : ℤ, (δ = 2 ∨ δ = -2) ∧ col (a + δ) = c := by
  have h1 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have h2 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hc : c.val < 3 := c.isLt
  have hne' : c.val ≠ (a % 3).toNat := fun h => hne (Fin.ext (by rw [col_val]; exact h))
  by_cases hplus : ((a + 2) % 3).toNat = c.val
  · refine ⟨2, Or.inl rfl, Fin.ext ?_⟩; rw [col_val]; exact hplus
  · refine ⟨-2, Or.inr rfl, Fin.ext ?_⟩; rw [col_val]; omega

def flipCol (c : Fin 3) : Fin 3 := Fin.ofNat 3 ((3 - c.val) % 3)

lemma flipCol_invol (c : Fin 3) : flipCol (flipCol c) = c := by
  fin_cases c <;> decide

lemma flipCol_inj : Function.Injective flipCol := by
  intro a b h; have := congrArg flipCol h; rw [flipCol_invol, flipCol_invol] at this; exact this

lemma flipCol_col_neg (h : ℤ) : flipCol (col h) = col (-h) := by
  have h1 : 0 ≤ h % 3 := Int.emod_nonneg h (by decide)
  have h2 : h % 3 < 3 := Int.emod_lt_of_pos h (by decide)
  have h3 : 0 ≤ (-h) % 3 := Int.emod_nonneg (-h) (by decide)
  have h4 : (-h) % 3 < 3 := Int.emod_lt_of_pos (-h) (by decide)
  apply Fin.ext
  rw [col_val]
  simp only [flipCol, Fin.ofNat, col_val]
  omega

lemma walk_height_bound {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → ℤ}
    (hf : ∀ u v, G.Adj u v → |f u - f v| = 1) {u v : Fin n} (p : G.Walk u v) :
    |f u - f v| ≤ (p.length : ℤ) ∧ (f u - f v - (p.length : ℤ)) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hab := hf a b hadj
    rcases ih with ⟨h1, h2⟩
    have hlen : ((SimpleGraph.Walk.cons hadj p).length : ℤ) = (p.length : ℤ) + 1 := by simp
    rw [hlen]
    have hcases : f a - f b = 1 ∨ f a - f b = -1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hab with h | h
      · exact Or.inl h
      · exact Or.inr h
    constructor
    · have htri : |f a - f c| ≤ |f a - f b| + |f b - f c| := by
        have : f a - f c = (f a - f b) + (f b - f c) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    · rcases hcases with h | h <;> omega

lemma dist_height_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {f : Fin n → ℤ} (hf : ∀ u v, G.Adj u v → |f u - f v| = 1) (u v : Fin n) :
    |f u - f v| ≤ (G.dist u v : ℤ) ∧ (f u - f v - (G.dist u v : ℤ)) % 2 = 0 := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  have h := walk_height_bound hf p
  rw [hp] at h; exact h

lemma dist_self_zero {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : G.dist u u = 0 :=
  Nat.eq_zero_of_le_zero (SimpleGraph.dist_le SimpleGraph.Walk.nil)

lemma dist_symm_eq {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (u v : Fin n) :
    G.dist u v = G.dist v u := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hconn v u).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse, hp] at hle; exact hle
  · obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le p.reverse
    rw [SimpleGraph.Walk.length_reverse, hp] at hle; exact hle

lemma dist_tri_le {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (u v w : Fin n) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn v w).exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at hle; exact hle

lemma dist_adj_diff {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (x u v : Fin n) (hadj : G.Adj u v) :
    |(G.dist x u : ℤ) - (G.dist x v : ℤ)| ≤ 1 := by
  have h1 : G.dist x v ≤ G.dist x u + 1 := by
    have hle := dist_tri_le hconn x u v
    have huv : G.dist u v ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    omega
  have h2 : G.dist x u ≤ G.dist x v + 1 := by
    have hle := dist_tri_le hconn x v u
    have hvu : G.dist v u ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
    omega
  rw [abs_le]; omega

lemma dist_pos_of_ne {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (u v : Fin n) (hne : u ≠ v) :
    1 ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => simp at hp; omega

noncomputable def slack (n k : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n) (H : Fin n → ℤ)
    (up : Bool) (i : Fin (k + 1)) (v : Fin n) : ℕ :=
  (((G.dist (p i) v : ℤ) + (if up then H v - H (p i) else H (p i) - H v)) / 2).toNat

lemma two_slack_up {n k : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (p : Fin (k + 1) → Fin n) (i : Fin (k + 1)) (v : Fin n) :
    2 * (slack n k G p H true i v : ℤ) = (G.dist (p i) v : ℤ) + H v - H (p i) := by
  have hb := dist_height_bound hconn hH (p i) v
  have h1 := hb.1; rw [abs_le] at h1
  have h2 := hb.2
  dsimp only [slack]
  simp only [↓reduceIte]
  omega

lemma two_slack_dn {n k : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (p : Fin (k + 1) → Fin n) (i : Fin (k + 1)) (v : Fin n) :
    2 * (slack n k G p H false i v : ℤ) = (G.dist (p i) v : ℤ) + H (p i) - H v := by
  have hb := dist_height_bound hconn hH (p i) v
  have h1 := hb.1; rw [abs_le] at h1
  have h2 := hb.2
  dsimp only [slack]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

lemma slack_self_zero {n k : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (p : Fin (k + 1) → Fin n) (up : Bool) (i : Fin (k + 1)) :
    slack n k G p H up i (p i) = 0 := by
  cases up
  · have := two_slack_dn hconn hH p i (p i); rw [dist_self_zero] at this; omega
  · have := two_slack_up hconn hH p i (p i); rw [dist_self_zero] at this; omega

lemma slack_tri_up {n k : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (p : Fin (k + 1) → Fin n) (i j : Fin (k + 1)) (v : Fin n) :
    slack n k G p H true i v ≤ slack n k G p H true i (p j) + slack n k G p H true j v := by
  have h1 := two_slack_up hconn hH p i v
  have h2 := two_slack_up hconn hH p i (p j)
  have h3 := two_slack_up hconn hH p j v
  have htri := dist_tri_le hconn (p i) (p j) v
  omega

lemma slack_tri_dn {n k : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (p : Fin (k + 1) → Fin n) (i j : Fin (k + 1)) (v : Fin n) :
    slack n k G p H false i v ≤ slack n k G p H false i (p j) + slack n k G p H false j v := by
  have h1 := two_slack_dn hconn hH p i v
  have h2 := two_slack_dn hconn hH p i (p j)
  have h3 := two_slack_dn hconn hH p j v
  have htri := dist_tri_le hconn (p i) (p j) v
  omega

lemma slack_neg_H {n k : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n) (H : Fin n → ℤ)
    (i : Fin (k + 1)) (v : Fin n) :
    slack n k G p (fun u => -H u) true i v = slack n k G p H false i v := by
  unfold slack
  simp only [↓reduceIte, Bool.false_eq_true]
  congr 1; congr 1; ring

noncomputable def hist (n k : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n)
    (H : Fin n → ℤ) (up : Bool) (z : Fin (k + 1) → ℕ) : ℕ :=
  (List.finRange n).countP (fun v => decide (∀ i, slack n k G p H up i v = z i))

lemma hist_eq_card (n k : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n)
    (H : Fin n → ℤ) (up : Bool) (z : Fin (k + 1) → ℕ) :
    hist n k G p H up z = (Finset.univ.filter (fun v : Fin n => ∀ i, slack n k G p H up i v = z i)).card := by
  unfold hist
  have h1 : ∀ (L : List (Fin n)) (P : Fin n → Prop) [DecidablePred P],
      L.Nodup → L.countP (fun v => decide (P v)) = (L.toFinset.filter P).card := by
    intro L P _ hnd
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
      by_cases hx : P x
      · have hnot : x ∉ xs.toFinset.filter P := by simp [hnd.1]
        rw [if_pos hx, Finset.card_insert_of_notMem hnot, ih hnd.2]
        simp [hx]
      · rw [if_neg hx, ih hnd.2]
        simp [hx]
  rw [h1 (List.finRange n) _ (List.nodup_finRange n)]
  simp [List.toFinset_finRange]

def testProp (n k : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n)
    (H : Fin n → ℤ) (m : ℕ) (E : SimpleGraph (Sum (Fin (k + 1)) (Fin m)))
    (start goal : Sum (Fin (k + 1)) (Fin m) → Fin 3) (B : ℕ) : Prop :=
  let port : Sum (Fin (k + 1)) (Fin m) → Sum (Fin n) (Fin m) :=
    Sum.elim (fun i => Sum.inl (p i)) Sum.inr
  ∃ t ≤ B, ∃ f : ℕ → Sum (Fin n) (Fin m) → Fin 3,
    (∀ v, f 0 (.inl v) = col (H v)) ∧
    (∀ i, f 0 (port i) = start i ∧ f t (port i) = goal i) ∧
    (∀ s ≤ t, (∀ v w, G.Adj v w → f s (.inl v) ≠ f s (.inl w)) ∧
      ∀ i j, E.Adj i j → f s (port i) ≠ f s (port j)) ∧
    ∀ s < t, ∃ v, f s v ≠ f (s + 1) v ∧ ∀ w, w ≠ v → f s w = f (s + 1) w

lemma testProp_neg_H (n k : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n)
    (H : Fin n → ℤ) (m : ℕ) (E : SimpleGraph (Sum (Fin (k + 1)) (Fin m)))
    (start goal : Sum (Fin (k + 1)) (Fin m) → Fin 3) (B : ℕ) :
    testProp n k G p (fun v => -H v) m E (fun a => flipCol (start a)) (fun a => flipCol (goal a)) B ↔
      testProp n k G p H m E start goal B := by
  constructor
  · rintro ⟨t, htB, f, hf0, hsg, hgood, hstep⟩
    refine ⟨t, htB, fun s x => flipCol (f s x), ?_, ?_, ?_, ?_⟩
    · intro v; dsimp only []; rw [hf0 v, ← flipCol_col_neg, flipCol_invol]
    · intro a; constructor
      · dsimp only []; rw [(hsg a).1, flipCol_invol]
      · dsimp only []; rw [(hsg a).2, flipCol_invol]
    · intro s hs; constructor
      · intro v w hvw h; exact (hgood s hs).1 v w hvw (flipCol_inj h)
      · intro i j hij h; exact (hgood s hs).2 i j hij (flipCol_inj h)
    · intro s hs
      obtain ⟨v, hvne, hveq⟩ := hstep s hs
      exact ⟨v, fun h => hvne (flipCol_inj h), fun w hw => congrArg flipCol (hveq w hw)⟩
  · rintro ⟨t, htB, f, hf0, hsg, hgood, hstep⟩
    refine ⟨t, htB, fun s x => flipCol (f s x), ?_, ?_, ?_, ?_⟩
    · intro v; dsimp only []; rw [hf0 v, flipCol_col_neg]
    · intro a; constructor
      · dsimp only []; rw [(hsg a).1]
      · dsimp only []; rw [(hsg a).2]
    · intro s hs; constructor
      · intro v w hvw h; exact (hgood s hs).1 v w hvw (flipCol_inj h)
      · intro i j hij h; exact (hgood s hs).2 i j hij (flipCol_inj h)
    · intro s hs
      obtain ⟨v, hvne, hveq⟩ := hstep s hs
      exact ⟨v, fun h => hvne (flipCol_inj h), fun w hw => congrArg flipCol (hveq w hw)⟩

lemma sum_sub_fin_eq (M r : ℕ) (hr : r ≤ M) :
    ∑ z : Fin M, (r - (z.val + 1)) = r * (r - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ M := Nat.le_of_succ_le hr
    have hih := ih hr'
    have hstep : ∑ z : Fin M, ((r + 1) - (z.val + 1)) =
        ∑ z : Fin M, ((r - (z.val + 1)) + if z.val < r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z.val < r <;> simp [hz] <;> omega
    rw [hstep, Finset.sum_add_distrib, hih]
    have hcnt : ∑ z : Fin M, (if z.val < r then (1 : ℕ) else 0) = r := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter (fun z : Fin M => z.val < r)).card = (Finset.range r).card := by
        apply Finset.card_bij (fun z _ => z.val)
        · intro z hz; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hz).2
        · intro z1 _ z2 _ he; exact Fin.ext he
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcnt]
    have heven : 2 ∣ r * (r - 1) := by
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨m * (r - 1), ?_⟩; rw [hm]; ring
      · cases m with
        | zero => simp [hm]
        | succ m' =>
          refine ⟨(2 * (m' + 1) + 1) * (m' + 1), ?_⟩
          have hr1 : r - 1 = 2 * (m' + 1) := by omega
          rw [hr1, hm]; ring
    have heven2 : 2 ∣ (r + 1) * r := by
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨(r + 1) * m, ?_⟩; rw [hm]; ring
      · refine ⟨(m + 1) * r, ?_⟩
        have hr1 : r + 1 = 2 * (m + 1) := by omega
        rw [hr1]; ring
    have h1 := Nat.mul_div_cancel' heven
    have h2 := Nat.mul_div_cancel' heven2
    cases r with
    | zero => simp
    | succ r' =>
      have hmul : (r' + 1) * r' + 2 * (r' + 1) = (r' + 1 + 1) * (r' + 1) := by ring
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      omega

lemma multi_step_up {α : Type} [Fintype α] [DecidableEq α] (Adj : α → α → Prop)
    (hirr : ∀ x, ¬ Adj x x)
    (h1 h2 : α → ℤ)
    (hadj1 : ∀ x y, Adj x y → |h1 x - h1 y| = 1)
    (hadj2 : ∀ x y, Adj x y → |h2 x - h2 y| = 1)
    (hle : ∀ x, h1 x ≤ h2 x)
    (hpar : ∀ x, (h2 x - h1 x) % 2 = 0) :
    let D := ∑ x : α, (h2 x - h1 x).natAbs / 2
    ∃ L : ℕ → α → ℤ,
      L 0 = h1 ∧ L D = h2 ∧
      (∀ s ≤ D, ∀ x y, Adj x y → |L s x - L s y| = 1) ∧
      (∀ s ≤ D, ∀ x, h1 x = h2 x → L s x = h1 x) ∧
      (∀ s < D, ∃ v, L (s + 1) v = L s v + 2 ∧ ∀ w, w ≠ v → L (s + 1) w = L s w) := by
  intro D
  suffices hgen : ∀ (d : ℕ) (h1 : α → ℤ),
      (∀ x y, Adj x y → |h1 x - h1 y| = 1) →
      (∀ x, h1 x ≤ h2 x) → (∀ x, (h2 x - h1 x) % 2 = 0) →
      (∑ x : α, (h2 x - h1 x).natAbs / 2) = d →
      ∃ L : ℕ → α → ℤ,
        L 0 = h1 ∧ L d = h2 ∧
        (∀ s ≤ d, ∀ x y, Adj x y → |L s x - L s y| = 1) ∧
        (∀ s ≤ d, ∀ x, h1 x = h2 x → L s x = h1 x) ∧
        (∀ s < d, ∃ v, L (s + 1) v = L s v + 2 ∧ ∀ w, w ≠ v → L (s + 1) w = L s w) from
    hgen D h1 hadj1 hle hpar rfl
  intro d
  induction d with
  | zero =>
    intro h1 hadj1 hle hpar hsum
    have heq : h1 = h2 := by
      funext x
      have hle_sum : (h2 x - h1 x).natAbs / 2 ≤ ∑ y : α, (h2 y - h1 y).natAbs / 2 :=
        Finset.single_le_sum (f := fun y : α => (h2 y - h1 y).natAbs / 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      have hx1 := hle x; have hx2 := hpar x; omega
    refine ⟨fun _ => h1, rfl, heq, fun _ _ x y hxy => hadj1 x y hxy, fun _ _ _ _ => rfl, fun s hs => by omega⟩
  | succ d ih =>
    intro h1 hadj1 hle hpar hsum
    set S := Finset.univ.filter (fun x : α => h1 x < h2 x)
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∑ x : α, (h2 x - h1 x).natAbs / 2 = 0 := by
        apply Finset.sum_eq_zero; intro x _
        have hnx : ¬ (h1 x < h2 x) := fun hlt => by
          have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
          rw [hempty] at this; exact Finset.notMem_empty x this
        have := hle x; have : h1 x = h2 x := (by omega); simp [this]
      omega
    obtain ⟨v0, hv0S, hv0min⟩ := Finset.exists_min_image S h1 hne
    have hv0lt : h1 v0 < h2 v0 := (Finset.mem_filter.mp hv0S).2
    let h1' : α → ℤ := fun x => if x = v0 then h1 x + 2 else h1 x
    have hle' : ∀ x, h1' x ≤ h2 x := by
      intro x; by_cases hx : x = v0
      · subst hx; simp only [h1', ↓reduceIte]; have := hpar x; omega
      · simp only [h1', hx, ↓reduceIte]; exact hle x
    have hpar' : ∀ x, (h2 x - h1' x) % 2 = 0 := by
      intro x; by_cases hx : x = v0
      · subst hx; simp only [h1', ↓reduceIte]; have := hpar x; omega
      · simp only [h1', hx, ↓reduceIte]; exact hpar x
    have hadj1' : ∀ x y, Adj x y → |h1' x - h1' y| = 1 := by
      intro x y hxy
      have h1xy := hadj1 x y hxy; have h2xy := hadj2 x y hxy
      by_cases hx : x = v0
      · have hy : y ≠ v0 := by intro he; rw [hx, he] at hxy; exact hirr v0 hxy
        simp only [h1', hx, hy, ↓reduceIte]
        have hdiff : h1 y = h1 v0 + 1 := by
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hx ▸ h1xy) with h | h
          · exfalso
            by_cases hyS : y ∈ S
            · have := hv0min y hyS; omega
            · have hy_eq : h2 y = h1 y := by
                have hny : ¬ (h1 y < h2 y) := fun hlt => hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩)
                have := hle y; omega
              have hv0p := hpar v0; rw [hx] at h2xy
              rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2xy with h' | h' <;> omega
          · omega
        rw [hdiff]; norm_num
      · by_cases hy : y = v0
        · simp only [h1', hx, hy, ↓reduceIte]
          have hdiff : h1 x = h1 v0 + 1 := by
            rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hy ▸ h1xy) with h | h
            · omega
            · exfalso
              by_cases hxS : x ∈ S
              · have := hv0min x hxS; omega
              · have hx_eq : h2 x = h1 x := by
                  have hnx : ¬ (h1 x < h2 x) := fun hlt => hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
                  have := hle x; omega
                have hv0p := hpar v0; rw [hy] at h2xy
                rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2xy with h' | h' <;> omega
          rw [hdiff]; norm_num
        · simp only [h1', hx, hy, ↓reduceIte]; exact h1xy
    have hsum' : (∑ x : α, (h2 x - h1' x).natAbs / 2) = d := by
      have hsplit : ∑ x : α, (h2 x - h1 x).natAbs / 2 =
          (h2 v0 - h1 v0).natAbs / 2 + ∑ x ∈ Finset.univ.erase v0, (h2 x - h1 x).natAbs / 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)).symm
      have hsplit' : ∑ x : α, (h2 x - h1' x).natAbs / 2 =
          (h2 v0 - h1' v0).natAbs / 2 + ∑ x ∈ Finset.univ.erase v0, (h2 x - h1' x).natAbs / 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)).symm
      have herase : ∑ x ∈ Finset.univ.erase v0, (h2 x - h1' x).natAbs / 2 =
          ∑ x ∈ Finset.univ.erase v0, (h2 x - h1 x).natAbs / 2 := by
        apply Finset.sum_congr rfl; intro x hx
        have hne_x : x ≠ v0 := (Finset.mem_erase.mp hx).1; simp [h1', hne_x]
      have hv0drop : (h2 v0 - h1 v0).natAbs / 2 = (h2 v0 - h1' v0).natAbs / 2 + 1 := by
        simp only [h1', ↓reduceIte]; have := hpar v0; omega
      omega
    obtain ⟨L', hL'0, hL'd, hL'adj, hL'fix, hL'step⟩ := ih h1' hadj1' hle' hpar' hsum'
    let L : ℕ → α → ℤ := fun s => match s with | 0 => h1 | s' + 1 => L' s'
    refine ⟨L, rfl, hL'd, ?_, ?_, ?_⟩
    · intro s hs x y hxy; cases s with
      | zero => exact hadj1 x y hxy
      | succ s' => exact hL'adj s' (Nat.le_of_succ_le_succ hs) x y hxy
    · intro s hs x hfix; cases s with
      | zero => rfl
      | succ s' =>
        have hne_x : x ≠ v0 := by intro he; subst he; omega
        have hx1' : h1' x = h1 x := by simp [h1', hne_x]
        exact (hL'fix s' (Nat.le_of_succ_le_succ hs) x (hx1'.trans hfix)).trans hx1'
    · intro s hs; cases s with
      | zero =>
        refine ⟨v0, ?_, ?_⟩
        · dsimp only [L]; rw [hL'0]; simp [h1']
        · intro w hw; dsimp only [L]; rw [hL'0]; simp [h1', hw]
      | succ s' => exact hL'step s' (Nat.lt_of_succ_lt_succ hs)

lemma col_add_col_val (a b : ℤ) : col (((col a).val : ℤ) + b) = col (a + b) := by
  rw [col_eq_iff, col_val]
  have h1 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have h2 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  omega

def bridgeEnc (k M : ℕ) : Sum (Fin (k + 1) × Fin M) (Fin 3) ≃ Fin ((k + 1) * M + 3) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 3))).trans finSumFinEquiv

def bridgeE (k M : ℕ) (hM : 0 < M) (c0 : Fin (k + 1) → Fin 3) :
    SimpleGraph (Sum (Fin (k + 1)) (Fin ((k + 1) * M + 3))) :=
  let P := Fin (k + 1)
  let enc := bridgeEnc k M
  SimpleGraph.fromRel (fun x y : Sum P (Fin ((k + 1) * M + 3)) =>
    (∃ (i : P), x = .inl i ∧ y = .inr (enc (.inl (i, ⟨0, hM⟩)))) ∨
    (∃ (i : P) (z : Fin M) (hz : z.val + 1 < M),
      x = .inr (enc (.inl (i, z))) ∧ y = .inr (enc (.inl (i, ⟨z.val + 1, hz⟩)))) ∨
    (∃ (c d : Fin 3), c ≠ d ∧ x = .inr (enc (.inr c)) ∧ y = .inr (enc (.inr d))) ∨
    (∃ (i : P) (c : Fin 3), c ≠ col (((c0 i).val : ℤ) + M) ∧
      x = .inr (enc (.inl (i, ⟨M - 1, by omega⟩))) ∧ y = .inr (enc (.inr c))))

def bridgeStart (k M : ℕ) (c0 : Fin (k + 1) → Fin 3) :
    Sum (Fin (k + 1)) (Fin ((k + 1) * M + 3)) → Fin 3 := fun x => match x with
  | .inl i => c0 i
  | .inr r => match (bridgeEnc k M).symm r with
    | .inl (i, z) => col (((c0 i).val : ℤ) + (z.val + 1 : ℤ))
    | .inr c => c

def bridgeGoal (k M : ℕ) (c0 : Fin (k + 1) → Fin 3) (s : Fin (k + 1) → ℕ) :
    Sum (Fin (k + 1)) (Fin ((k + 1) * M + 3)) → Fin 3 := fun x => match x with
  | .inl i => col (((c0 i).val : ℤ) + 2 * (s i : ℤ))
  | .inr r => match (bridgeEnc k M).symm r with
    | .inl (i, z) => col (((c0 i).val : ℤ) + (z.val + 1 : ℤ) + 2 * ((s i - (z.val + 1) : ℕ) : ℤ))
    | .inr c => c

lemma pcx627_bridge (n k M : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n) (H : Fin n → ℤ)
    (hM : 0 < M) (hconn : G.Connected)
    (hH : ∀ v w, G.Adj v w → |H v - H w| = 1)
    (s : Fin (k + 1) → ℕ) (hsM : ∀ i, s i ≤ M) (B : ℕ) :
    testProp n k G p H ((k + 1) * M + 3)
      (bridgeE k M hM (fun i => col (H (p i))))
      (bridgeStart k M (fun i => col (H (p i))))
      (bridgeGoal k M (fun i => col (H (p i))) s) B ↔
      (∀ i j, |(H (p i) + 2 * (s i : ℤ)) - (H (p j) + 2 * (s j : ℤ))| ≤ (G.dist (p i) (p j) : ℤ)) ∧
      (∑ v : Fin n, (Finset.univ : Finset (Fin (k + 1))).sup (fun i => s i - slack n k G p H true i v)) +
        (∑ i : Fin (k + 1), s i * (s i - 1) / 2) ≤ B := by
  let P := Fin (k + 1)
  let m := (k + 1) * M + 3
  let enc := bridgeEnc k M
  let Eext := bridgeE k M hM (fun i => col (H (p i)))
  let start := bridgeStart k M (fun i => col (H (p i)))
  let goal := bridgeGoal k M (fun i => col (H (p i))) s
  change testProp n k G p H m Eext start goal B ↔ _
  let V := Sum (Fin n) (Fin m)
  let site : P → Fin (M + 1) → V := fun i j =>
    Fin.cases (motive := fun _ => V) (.inl (p i)) (fun z => .inr (enc (.inl (i, z)))) j
  let pal : Fin 3 → V := fun c => .inr (enc (.inr c))
  let E := Sum (Fin n) (P × Fin M)
  let emb : E → V := fun x => match x with | .inl v => .inl v | .inr iz => .inr (enc (.inl iz))
  have hemb_inj : Function.Injective emb := by
    intro x y h
    cases x with
    | inl v => cases y with
      | inl w => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr iz => simp [emb] at h
    | inr iz => cases y with
      | inl w => simp [emb] at h
      | inr jw => exact congrArg Sum.inr (Sum.inl.inj (enc.injective (Sum.inr.inj h)))
  let siteE : P → Fin (M + 1) → E := fun i j =>
    Fin.cases (motive := fun _ => E) (.inl (p i)) (fun z => .inr (i, z)) j
  have hemb_site : ∀ i j, emb (siteE i j) = site i j := by
    intro i j; cases j using Fin.cases <;> rfl
  let AdjE : E → E → Prop := fun x y =>
    (∃ v w, x = .inl v ∧ y = .inl w ∧ G.Adj v w) ∨
    (∃ (i : P) (j : Fin M), (x = siteE i j.castSucc ∧ y = siteE i j.succ) ∨
      (x = siteE i j.succ ∧ y = siteE i j.castSucc))
  let H0 : E → ℤ := fun x => match x with
    | .inl v => H v
    | .inr (i, z) => H (p i) + (z.val + 1 : ℤ)
  have hH0_site : ∀ i (j : Fin (M + 1)), H0 (siteE i j) = H (p i) + (j.val : ℤ) := by
    intro i j; cases j using Fin.cases with
    | zero => simp [siteE, H0]
    | succ z => simp [siteE, H0]
  have hAdjE_irr : ∀ x, ¬ AdjE x x := by
    intro x h
    rcases h with ⟨v, w, h1, h2, huv⟩ | ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have : v = w := Sum.inl.inj (h1.symm.trans h2); subst this; exact huv.ne rfl
    · have hEq := congrArg H0 (h1.symm.trans h2); rw [hH0_site, hH0_site] at hEq; simp at hEq
    · have hEq := congrArg H0 (h1.symm.trans h2); rw [hH0_site, hH0_site] at hEq; simp at hEq
  have hH0_adj : ∀ x y, AdjE x y → |H0 x - H0 y| = 1 := by
    intro x y h
    rcases h with ⟨v, w, rfl, rfl, huv⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hH v w huv
    · rw [hH0_site, hH0_site]; simp
    · rw [hH0_site, hH0_site]; simp
  let port : Sum P (Fin m) → V := Sum.elim (fun i => Sum.inl (p i)) Sum.inr
  have hE_adj_step : ∀ (i : P) (j : Fin M),
      Eext.Adj (Fin.cases (motive := fun _ => Sum P (Fin m)) (.inl i) (fun z => .inr (enc (.inl (i, z)))) j.castSucc)
               (Fin.cases (motive := fun _ => Sum P (Fin m)) (.inl i) (fun z => .inr (enc (.inl (i, z)))) j.succ) := by
    intro i j
    cases hj : j.val with
    | zero =>
      have hj0 : j = ⟨0, hM⟩ := Fin.ext hj
      subst hj0
      refine ⟨by simp, Or.inl (Or.inl ⟨i, rfl, rfl⟩)⟩
    | succ z' =>
      have hzlt : z' < M := by omega
      have hzp : z' + 1 < M := by omega
      have hjc : j.castSucc = (⟨z', hzlt⟩ : Fin M).succ := Fin.ext (by simp [hj])
      have hjs : j.succ = (⟨z' + 1, hzp⟩ : Fin M).succ := Fin.ext (by simp [hj])
      rw [hjc, hjs]
      refine ⟨?_, Or.inl (Or.inr (Or.inl ⟨i, ⟨z', hzlt⟩, hzp, rfl, rfl⟩))⟩
      intro he
      have h1 := Sum.inl.inj (enc.injective (Sum.inr.inj he))
      have h2 := congrArg (fun q : P × Fin M => q.2.val) h1
      simp at h2
  have hE_adj_pal : ∀ c d : Fin 3, c ≠ d → Eext.Adj (.inr (enc (.inr c))) (.inr (enc (.inr d))) := by
    intro c d hcd
    refine ⟨?_, Or.inl (Or.inr (Or.inr (Or.inl ⟨c, d, hcd, rfl, rfl⟩)))⟩
    intro he; exact hcd (Sum.inr.inj (enc.injective (Sum.inr.inj he)))
  have hE_adj_pin : ∀ (i : P) (c : Fin 3), c ≠ col (H (p i) + M) →
      Eext.Adj (.inr (enc (.inl (i, ⟨M - 1, by omega⟩)))) (.inr (enc (.inr c))) := by
    intro i c hc
    have hc' : c ≠ col (((col (H (p i))).val : ℤ) + M) := by rwa [col_add_col_val]
    refine ⟨?_, Or.inl (Or.inr (Or.inr (Or.inr ⟨i, c, hc', rfl, rfl⟩)))⟩
    intro he; have := enc.injective (Sum.inr.inj he); simp at this
  have hlast_site : ∀ i, site i (Fin.last M) = .inr (enc (.inl (i, ⟨M - 1, by omega⟩))) := by
    intro i
    have hfl : (Fin.last M : Fin (M + 1)) = (⟨M - 1, by omega⟩ : Fin M).succ := Fin.ext (by simp; omega)
    rw [hfl]; rfl
  have hport_site : ∀ (i : P) (j : Fin (M + 1)),
      port (Fin.cases (motive := fun _ => Sum P (Fin m)) (.inl i) (fun z => .inr (enc (.inl (i, z)))) j) = site i j := by
    intro i j; cases j using Fin.cases <;> rfl
  have hcost_sum :
      (∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v)) +
        (∑ i : P, s i * (s i - 1) / 2) =
      (∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v)) +
        (∑ i : P, ∑ z : Fin M, (s i - (z.val + 1))) := by
    congr 1; apply Finset.sum_congr rfl; intro i _; exact (sum_sub_fin_eq M (s i) (hsM i)).symm
  constructor
  · rintro ⟨t, htB, f, hf0, hsg, hgood, hstep⟩
    have hpal_all : ∀ h ≤ t, ∀ c, f h (pal c) = c := by
      intro h
      induction h with
      | zero =>
        intro _ c
        have h0 := (hsg (.inr (enc (.inr c)))).1
        simpa [port, pal, start, bridgeStart, enc] using h0
      | succ h ih =>
        intro hh c
        have hprev := ih (Nat.le_of_succ_le hh)
        obtain ⟨v0, hv0ne, hv0eq⟩ := hstep h (Nat.lt_of_succ_le hh)
        by_cases hcv : pal c = v0
        · exfalso
          have hne_other : ∀ d : Fin 3, d ≠ c → f (h + 1) (pal c) ≠ d := by
            intro d hdc
            have hpd_ne : pal d ≠ v0 := by
              rw [← hcv]; intro he; exact hdc (Sum.inr.inj (enc.injective (Sum.inr.inj he)))
            have hpd := (hv0eq (pal d) hpd_ne).symm.trans (hprev d)
            rw [← hpd]
            exact (hgood (h + 1) hh).2 _ _ (hE_adj_pal c d hdc.symm)
          have hval_eq : f (h + 1) (pal c) = c := by
            by_contra hne_c; exact hne_other (f (h + 1) (pal c)) hne_c rfl
          rw [← hcv, hprev c] at hv0ne; exact hv0ne hval_eq.symm
        · exact (hv0eq (pal c) hcv).symm.trans (hprev c)
    have hend_all : ∀ h ≤ t, ∀ i, f h (site i (Fin.last M)) = col (H (p i) + M) := by
      intro h hh i
      by_contra hne
      have hbad := (hgood h hh).2 _ _ (hE_adj_pin i (f h (site i (Fin.last M))) hne)
      dsimp only [Sum.elim] at hbad
      rw [← hlast_site] at hbad
      change f h (site i (Fin.last M)) ≠ f h (pal (f h (site i (Fin.last M)))) at hbad
      rw [hpal_all h hh] at hbad; exact hbad rfl
    have hf0E : ∀ x : E, f 0 (emb x) = col (H0 x) := by
      intro x; cases x with
      | inl v => exact hf0 v
      | inr iz =>
        rcases iz with ⟨i, z⟩
        have h0 := (hsg (.inr (enc (.inl (i, z))))).1
        simpa [port, emb, start, bridgeStart, enc, H0, col_add_col_val] using h0
    have hgoodE : ∀ h ≤ t, ∀ x y : E, AdjE x y → f h (emb x) ≠ f h (emb y) := by
      intro h hh x y hxy
      rcases hxy with ⟨v, w, rfl, rfl, huv⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hgood h hh).1 v w huv
      · rw [hemb_site, hemb_site, ← hport_site, ← hport_site]
        exact (hgood h hh).2 _ _ (hE_adj_step i j)
      · rw [hemb_site, hemb_site, ← hport_site, ← hport_site]
        exact ((hgood h hh).2 _ _ (hE_adj_step i j)).symm
    have hlift : ∀ h ≤ t,
        ∃ L : E → ℤ, (∀ x, f h (emb x) = col (L x)) ∧
          (∀ x y, AdjE x y → |L x - L y| = 1) ∧
          (∀ i, L (siteE i (Fin.last M)) = H (p i) + M) ∧
          (∑ x : E, (L x - H0 x).natAbs) ≤ 2 * h := by
      intro h
      induction h with
      | zero =>
        intro _; refine ⟨H0, hf0E, hH0_adj, fun i => by rw [hH0_site]; simp, by simp⟩
      | succ h ih =>
        intro hh
        obtain ⟨L, hLf, hLadj, hLend, hLsum⟩ := ih (Nat.le_of_succ_le hh)
        obtain ⟨v0, hv0ne, hv0eq⟩ := hstep h (Nat.lt_of_succ_le hh)
        have hv0E : ∃ x0 : E, emb x0 = v0 := by
          cases v0 with
          | inl v => exact ⟨.inl v, rfl⟩
          | inr r =>
            cases hr : enc.symm r with
            | inl iz =>
              refine ⟨.inr iz, ?_⟩
              dsimp only [emb]
              have : enc (.inl iz) = r := by rw [← hr, Equiv.apply_symm_apply]
              rw [this]
            | inr c =>
              exfalso
              have hr' : r = enc (.inr c) := by rw [← hr, Equiv.apply_symm_apply]
              have h1 := hpal_all h (Nat.le_of_succ_le hh) c
              have h2 := hpal_all (h + 1) hh c
              dsimp only [pal] at h1 h2
              rw [← hr'] at h1 h2
              exact hv0ne (h1.trans h2.symm)
        obtain ⟨x0, hx0⟩ := hv0E
        have hne_col : f (h + 1) (emb x0) ≠ col (L x0) := by rw [← hLf x0, hx0]; exact hv0ne.symm
        obtain ⟨δ, hδ, hcolδ⟩ := exists_step_two (L x0) (f (h + 1) (emb x0)) hne_col
        let L' : E → ℤ := fun x => if x = x0 then L x + δ else L x
        have hLf' : ∀ x, f (h + 1) (emb x) = col (L' x) := by
          intro x; by_cases hx : x = x0
          · subst hx; simp only [L', ↓reduceIte]; exact hcolδ.symm
          · simp only [L', hx, ↓reduceIte]
            exact (hv0eq (emb x) (by rw [← hx0]; exact fun h => hx (hemb_inj h))).symm.trans (hLf x)
        refine ⟨L', hLf', ?_, ?_, ?_⟩
        · intro x y hxy
          have hprev := hLadj x y hxy
          have hne_f := hgoodE (h + 1) hh x y hxy
          rw [hLf' x, hLf' y] at hne_f
          have hmod3 : L' x % 3 ≠ L' y % 3 := fun hm => hne_f ((col_eq_iff _ _).mpr hm)
          by_cases hx : x = x0
          · have hy : y ≠ x0 := by intro he; rw [hx, he] at hxy; exact hAdjE_irr x0 hxy
            simp only [L', hx, hy, ↓reduceIte] at hmod3 ⊢
            rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hx ▸ hprev) with h1 | h1 <;>
              rcases hδ with rfl | rfl <;> (rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega)
          · by_cases hy : y = x0
            · simp only [L', hx, hy, ↓reduceIte] at hmod3 ⊢
              rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hy ▸ hprev) with h1 | h1 <;>
                rcases hδ with rfl | rfl <;> (rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega)
            · simp only [L', hx, hy, ↓reduceIte]; exact hprev
        · intro i
          have hne_end : siteE i (Fin.last M) ≠ x0 := by
            intro he
            have h1 := hend_all h (Nat.le_of_succ_le hh) i
            have h2 := hend_all (h + 1) hh i
            rw [← hemb_site, he, hx0] at h1 h2; exact hv0ne (h1.trans h2.symm)
          simp only [L', hne_end, ↓reduceIte]; exact hLend i
        · have hsplit1 := (Finset.add_sum_erase Finset.univ (fun x : E => (L' x - H0 x).natAbs) (Finset.mem_univ x0)).symm
          have hsplit2 := (Finset.add_sum_erase Finset.univ (fun x : E => (L x - H0 x).natAbs) (Finset.mem_univ x0)).symm
          have herase : ∑ x ∈ Finset.univ.erase x0, (L' x - H0 x).natAbs =
              ∑ x ∈ Finset.univ.erase x0, (L x - H0 x).natAbs := by
            apply Finset.sum_congr rfl; intro x hx
            have hne_x : x ≠ x0 := (Finset.mem_erase.mp hx).1; simp [L', hne_x]
          have hstep_x0 : (L' x0 - H0 x0).natAbs ≤ (L x0 - H0 x0).natAbs + 2 := by
            simp only [L', ↓reduceIte]; rcases hδ with rfl | rfl <;> omega
          omega
    obtain ⟨L, hLf, hLadj, hLend, hLsum⟩ := hlift t le_rfl
    have hft_site : ∀ i (j : Fin (M + 1)),
        f t (site i j) = col (H (p i) + (j.val : ℤ) + 2 * ((s i - j.val : ℕ) : ℤ)) := by
      intro i j; cases j using Fin.cases with
      | zero =>
        have hg := (hsg (.inl i)).2
        simpa [port, site, goal, bridgeGoal, col_add_col_val] using hg
      | succ z =>
        have hg := (hsg (.inr (enc (.inl (i, z))))).2
        have hcs : col (((col (H (p i))).val : ℤ) + (z.val + 1 : ℤ) + 2 * ((s i - (z.val + 1) : ℕ) : ℤ)) =
            col (H (p i) + (z.val + 1 : ℤ) + 2 * ((s i - (z.val + 1) : ℕ) : ℤ)) := by
          rw [add_assoc, col_add_col_val, ← add_assoc]
        simpa [port, site, goal, bridgeGoal, enc, hcs] using hg
    have hL_path : ∀ i (j : Fin (M + 1)),
        L (siteE i j) = H (p i) + (j.val : ℤ) + 2 * ((s i - j.val : ℕ) : ℤ) := by
      intro i
      suffices hback : ∀ (d : ℕ) (hd : d ≤ M),
          L (siteE i ⟨M - d, by omega⟩) =
            H (p i) + ((M - d : ℕ) : ℤ) + 2 * ((s i - (M - d) : ℕ) : ℤ) by
        intro j
        have hd : M - j.val ≤ M := Nat.sub_le M j.val
        have hsub : M - (M - j.val) = j.val := by omega
        have hj := hback (M - j.val) hd
        have hfin : (⟨M - (M - j.val), by omega⟩ : Fin (M + 1)) = j := Fin.ext hsub
        rw [hfin] at hj; simpa only [hsub] using hj
      intro d
      induction d with
      | zero =>
        intro _
        have hfl : (⟨M - 0, by omega⟩ : Fin (M + 1)) = Fin.last M := Fin.ext (by simp)
        rw [hfl, hLend i]; have hs0 : s i - M = 0 := Nat.sub_eq_zero_of_le (hsM i); simp [hs0]
      | succ d ih =>
        intro hd
        have hprev := ih (Nat.le_of_succ_le hd)
        let j0 : Fin M := ⟨M - (d + 1), by omega⟩
        have hc : j0.castSucc = ⟨M - (d + 1), by omega⟩ := Fin.ext rfl
        have hs : j0.succ = ⟨M - d, by omega⟩ := Fin.ext (by simp [j0]; omega)
        have hLdiff := hLadj _ _ (Or.inr ⟨i, j0, Or.inl ⟨rfl, rfl⟩⟩)
        rw [hc, hs, hprev] at hLdiff
        set Tprev := H (p i) + ((M - d : ℕ) : ℤ) + 2 * ((s i - (M - d) : ℕ) : ℤ)
        set Tcur := H (p i) + ((M - (d + 1) : ℕ) : ℤ) + 2 * ((s i - (M - (d + 1)) : ℕ) : ℤ)
        have hTdiff : |Tcur - Tprev| = 1 := by
          dsimp only [Tcur, Tprev]; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
          by_cases hcmp : M - (d + 1) < s i <;> omega
        have hcol_eq : col (L (siteE i ⟨M - (d + 1), by omega⟩)) = col Tcur := by
          rw [← hLf, hemb_site]; exact hft_site i ⟨M - (d + 1), by omega⟩
        exact eq_of_abs_one_col_eq _ Tcur Tprev hLdiff hTdiff hcol_eq
    have hL_port : ∀ i, L (.inl (p i)) = H (p i) + 2 * (s i : ℤ) := by
      intro i; simpa [siteE] using hL_path i 0
    have hL_Gadj : ∀ u v, G.Adj u v → |L (.inl u) - L (.inl v)| = 1 := fun u v huv =>
      hLadj (.inl u) (.inl v) (Or.inl ⟨u, v, rfl, rfl, huv⟩)
    refine ⟨fun i j => by have hd := (dist_height_bound hconn hL_Gadj (p i) (p j)).1; rwa [hL_port i, hL_port j] at hd, ?_⟩
    rw [hcost_sum]
    have hsum_split : (∑ x : E, (L x - H0 x).natAbs) =
        (∑ v : Fin n, (L (.inl v) - H v).natAbs) +
        (∑ i : P, ∑ z : Fin M, (L (.inr (i, z)) - H0 (.inr (i, z))).natAbs) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hG_lb : ∀ v : Fin n,
        2 * (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v) ≤ (L (.inl v) - H v).natAbs := by
      intro v
      suffices hsup : (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v) ≤ (L (.inl v) - H v).natAbs / 2 by
        have h2 := (dist_height_bound hconn hL_Gadj (p ⟨0, Nat.succ_pos k⟩) v).2
        have h2H := (dist_height_bound hconn hH (p ⟨0, Nat.succ_pos k⟩) v).2
        have hp0 := hL_port ⟨0, Nat.succ_pos k⟩; omega
      rw [Finset.sup_le_iff]; intro i _
      have hd := (dist_height_bound hconn hL_Gadj (p i) v).1
      rw [hL_port i, abs_le] at hd
      have ha := two_slack_up hconn hH p i v; omega
    have hP_eq : ∀ (i : P) (z : Fin M),
        (L (.inr (i, z)) - H0 (.inr (i, z))).natAbs = 2 * (s i - (z.val + 1)) := by
      intro i z
      have hsz := hL_path i z.succ
      simp only [siteE, Fin.cases_succ, Fin.val_succ] at hsz
      dsimp only [H0]; rw [hsz]; omega
    have hA : 2 * ∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v) ≤
        ∑ v : Fin n, (L (.inl v) - H v).natAbs := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun v _ => hG_lb v)
    have hB : 2 * ∑ i : P, ∑ z : Fin M, (s i - (z.val + 1)) =
        ∑ i : P, ∑ z : Fin M, (L (.inr (i, z)) - H0 (.inr (i, z))).natAbs := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; exact (hP_eq i z).symm
    omega
  · rintro ⟨hfit, hcostB⟩
    let ht : P → ℤ := fun i => H (p i) + 2 * (s i : ℤ)
    let Lend : E → ℤ := fun x => match x with
      | .inl v => H v + 2 * (((Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v) : ℕ) : ℤ)
      | .inr (i, z) => H (p i) + (z.val + 1 : ℤ) + 2 * ((s i - (z.val + 1) : ℕ) : ℤ)
    have hLend_ge : ∀ x, H0 x ≤ Lend x := by intro x; cases x <;> simp [H0, Lend]
    have hLend_par : ∀ x, (Lend x - H0 x) % 2 = 0 := by intro x; cases x <;> simp [H0, Lend]
    have hLend_port : ∀ i, Lend (.inl (p i)) = ht i := by
      intro i; dsimp only [Lend, ht]
      have hsup : (Finset.univ : Finset P).sup (fun j => s j - slack n k G p H true j (p i)) = s i := by
        apply le_antisymm
        · rw [Finset.sup_le_iff]; intro j _
          have hf := hfit j i; rw [abs_le] at hf
          have ha := two_slack_up hconn hH p j (p i); omega
        · have hai := slack_self_zero hconn hH p true i
          have hle := Finset.le_sup (f := fun j => s j - slack n k G p H true j (p i)) (Finset.mem_univ i)
          simpa [hai] using hle
      rw [hsup]
    have hLend_site : ∀ i (j : Fin (M + 1)),
        Lend (siteE i j) = H (p i) + (j.val : ℤ) + 2 * ((s i - j.val : ℕ) : ℤ) := by
      intro i j; cases j using Fin.cases with
      | zero =>
        simp only [siteE, Fin.cases_zero, Fin.val_zero, Nat.sub_zero, CharP.cast_eq_zero, add_zero]
        exact hLend_port i
      | succ z => simp [siteE, Lend]
    have hLend_inl_max : ∀ v : Fin n,
        Lend (.inl v) = max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
          (fun i => ht i - (G.dist (p i) v : ℤ))) := by
      intro v; dsimp only [Lend]
      have h1 : ∀ i : P, H v + 2 * ((s i - slack n k G p H true i v : ℕ) : ℤ) =
          max (H v) (ht i - (G.dist (p i) v : ℤ)) := by
        intro i; have ha := two_slack_up hconn hH p i v; dsimp only [ht]; omega
      apply le_antisymm
      · have hle_m : (((Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v) : ℕ) : ℤ) ≤
            (max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
              (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) / 2 := by
          have hnat : (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v) ≤
              ((max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
                (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) / 2).toNat := by
            rw [Finset.sup_le_iff]; intro i _
            have hle_i : ht i - (G.dist (p i) v : ℤ) ≤
                (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) :=
              Finset.le_sup' (fun i => ht i - (G.dist (p i) v : ℤ)) (Finset.mem_univ i)
            have hi := h1 i; omega
          have hnonneg : 0 ≤ max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
              (fun i => ht i - (G.dist (p i) v : ℤ))) - H v := by omega
          omega
        have hpar_max : (max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
            (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) % 2 = 0 := by
          obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset P).Nonempty)
            (fun i => ht i - (G.dist (p i) v : ℤ))
          rw [hi0]; have ha := two_slack_up hconn hH p i0 v; dsimp only [ht]
          by_cases hc : H v ≤ H (p i0) + 2 * (s i0 : ℤ) - (G.dist (p i0) v : ℤ)
          · rw [max_eq_right hc]; omega
          · rw [max_eq_left (le_of_not_ge hc)]; simp
        omega
      · rw [max_le_iff]; constructor
        · omega
        · rw [Finset.sup'_le_iff]; intro i _
          have hle_s : s i - slack n k G p H true i v ≤
              (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v) :=
            Finset.le_sup (f := fun i => s i - slack n k G p H true i v) (Finset.mem_univ i)
          have ha := two_slack_up hconn hH p i v; dsimp only [ht]; omega
    have hLend_adj : ∀ x y, AdjE x y → |Lend x - Lend y| = 1 := by
      intro x y hxy
      rcases hxy with ⟨u, v, rfl, rfl, huv⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hHuv := hH u v huv
        have hlip_sup : |((Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ))) -
            ((Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)))| ≤ 1 := by
          rw [abs_le]; constructor
          · have hsub : (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) ≤
                (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) + 1 := by
              rw [Finset.sup'_le_iff]; intro i _
              have hle_i : ht i - (G.dist (p i) u : ℤ) ≤
                  (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) :=
                Finset.le_sup' (fun i => ht i - (G.dist (p i) u : ℤ)) (Finset.mem_univ i)
              have hd := dist_adj_diff hconn (p i) u v huv; rw [abs_le] at hd; omega
            omega
          · have hsub : (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) ≤
                (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) + 1 := by
              rw [Finset.sup'_le_iff]; intro i _
              have hle_i : ht i - (G.dist (p i) v : ℤ) ≤
                  (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) :=
                Finset.le_sup' (fun i => ht i - (G.dist (p i) v : ℤ)) (Finset.mem_univ i)
              have hd := dist_adj_diff hconn (p i) u v huv; rw [abs_le] at hd; omega
            omega
        have hlip : |Lend (.inl u) - Lend (.inl v)| ≤ 1 := by
          rw [hLend_inl_max u, hLend_inl_max v]; rw [abs_le] at hlip_sup ⊢
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hHuv with h | h <;> omega
        have hpu := hLend_par (.inl u); have hpv := hLend_par (.inl v); dsimp only [H0] at hpu hpv
        rw [abs_le] at hlip; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hHuv with h | h <;> omega
      · rw [hLend_site, hLend_site, Fin.val_castSucc, Fin.val_succ, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        by_cases hcmp : j.val < s i <;> omega
      · rw [hLend_site, hLend_site, Fin.val_castSucc, Fin.val_succ, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        by_cases hcmp : j.val < s i <;> omega
    have hD_eq : (∑ x : E, (Lend x - H0 x).natAbs / 2) =
        (∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v)) +
        (∑ i : P, s i * (s i - 1) / 2) := by
      rw [hcost_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
      congr 1
      · apply Finset.sum_congr rfl; intro v _; simp [Lend, H0]; omega
      · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro z _; simp [Lend, H0]; omega
    obtain ⟨L, hL0, hLD, hLadj, hLfix, hLstep⟩ :=
      multi_step_up AdjE hAdjE_irr H0 Lend hH0_adj hLend_adj hLend_ge hLend_par
    set D := (∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => s i - slack n k G p H true i v)) +
        (∑ i : P, s i * (s i - 1) / 2)
    rw [hD_eq] at hLD hLadj hLfix hLstep
    let f : ℕ → V → Fin 3 := fun h v => match v with
      | .inl u => col (L h (.inl u))
      | .inr r => match enc.symm r with
        | .inl iz => col (L h (.inr iz))
        | .inr c => c
    have hf_emb : ∀ h (x : E), f h (emb x) = col (L h x) := by
      intro h x; cases x with
      | inl u => rfl
      | inr iz => simp [f, emb]
    have hf_pal : ∀ h c, f h (pal c) = c := by intro h c; simp [f, pal]
    refine ⟨D, hcostB, f, ?_, ?_, ?_, ?_⟩
    · intro v; change col (L 0 (.inl v)) = col (H v); rw [hL0]
    · intro a; cases a with
      | inl i =>
        constructor
        · change col (L 0 (.inl (p i))) = col (H (p i)); rw [hL0]
        · change col (L D (.inl (p i))) = col (((col (H (p i))).val : ℤ) + 2 * (s i : ℤ))
          rw [hLD, hLend_port, col_add_col_val]
      | inr r =>
        cases hr : enc.symm r with
        | inl iz =>
          rcases iz with ⟨i, z⟩
          constructor
          · simp [port, f, start, bridgeStart, enc, hr, hL0, H0, col_add_col_val]
          · have hcs : col (((col (H (p i))).val : ℤ) + (z.val + 1 : ℤ) + 2 * ((s i - (z.val + 1) : ℕ) : ℤ)) =
                col (H (p i) + (z.val + 1 : ℤ) + 2 * ((s i - (z.val + 1) : ℕ) : ℤ)) := by
              rw [add_assoc, col_add_col_val, ← add_assoc]
            simp [port, f, goal, bridgeGoal, enc, hr, hLD, Lend, hcs]
        | inr c => simp [port, f, start, bridgeStart, goal, bridgeGoal, enc, hr]
    · intro h hh; constructor
      · intro u v huv
        exact col_ne_of_abs_one _ _ (hLadj h hh (.inl u) (.inl v) (Or.inl ⟨u, v, rfl, rfl, huv⟩))
      · intro a b hab
        have hrel : ∀ x y, (∃ (i : P), x = .inl i ∧ y = .inr (enc (.inl (i, ⟨0, hM⟩)))) ∨
            (∃ (i : P) (z : Fin M) (hz : z.val + 1 < M),
              x = .inr (enc (.inl (i, z))) ∧ y = .inr (enc (.inl (i, ⟨z.val + 1, hz⟩)))) ∨
            (∃ (c d : Fin 3), c ≠ d ∧ x = .inr (enc (.inr c)) ∧ y = .inr (enc (.inr d))) ∨
            (∃ (i : P) (c : Fin 3), c ≠ col (((col (H (p i))).val : ℤ) + M) ∧
              x = .inr (enc (.inl (i, ⟨M - 1, by omega⟩))) ∧ y = .inr (enc (.inr c))) →
            f h (port x) ≠ f h (port y) := by
          intro x y hxy
          rcases hxy with ⟨i, rfl, rfl⟩ | ⟨i, z, hz, rfl, rfl⟩ | ⟨c, d, hcd, rfl, rfl⟩ | ⟨i, c, hc, rfl, rfl⟩
          · have h1 := hLadj h hh (siteE i (⟨0, hM⟩ : Fin M).castSucc) (siteE i (⟨0, hM⟩ : Fin M).succ)
              (Or.inr ⟨i, ⟨0, hM⟩, Or.inl ⟨rfl, rfl⟩⟩)
            have hx : port (.inl i) = emb (siteE i (⟨0, hM⟩ : Fin M).castSucc) := rfl
            have hy : port (.inr (enc (.inl (i, ⟨0, hM⟩)))) = emb (siteE i (⟨0, hM⟩ : Fin M).succ) := rfl
            rw [hx, hy, hf_emb, hf_emb]; exact col_ne_of_abs_one _ _ h1
          · let j1 : Fin M := ⟨z.val + 1, hz⟩
            have h1 := hLadj h hh (siteE i j1.castSucc) (siteE i j1.succ) (Or.inr ⟨i, j1, Or.inl ⟨rfl, rfl⟩⟩)
            have h1c : siteE i j1.castSucc = .inr (i, z) := by
              have : j1.castSucc = z.succ := Fin.ext (by simp [j1])
              rw [this]; rfl
            have h1s : siteE i j1.succ = .inr (i, j1) := rfl
            rw [h1c, h1s] at h1
            have hfx : f h (port (.inr (enc (.inl (i, z))))) = col (L h (.inr (i, z))) := by simp [port, f]
            have hfy : f h (port (.inr (enc (.inl (i, ⟨z.val + 1, hz⟩))))) = col (L h (.inr (i, j1))) := by simp [port, f, j1]
            rw [hfx, hfy]; exact col_ne_of_abs_one _ _ h1
          · change f h (pal c) ≠ f h (pal d); rw [hf_pal, hf_pal]; exact hcd
          · have hfix_i : H0 (siteE i (Fin.last M)) = Lend (siteE i (Fin.last M)) := by
              rw [hH0_site, hLend_site]; have hs0 : s i - M = 0 := Nat.sub_eq_zero_of_le (hsM i); simp [hs0]
            have hx : port (.inr (enc (.inl (i, ⟨M - 1, by omega⟩)))) = emb (siteE i (Fin.last M)) := by
              rw [hemb_site, hlast_site]; rfl
            rw [col_add_col_val] at hc
            change f h (port (.inr (enc (.inl (i, ⟨M - 1, by omega⟩))))) ≠ f h (pal c)
            rw [hx, hf_emb, hf_pal, hLfix h hh _ hfix_i, hH0_site]; simpa using hc.symm
        rcases hab.2 with h1 | h2
        · exact hrel a b h1
        · exact (hrel b a h2).symm
    · intro h hh
      obtain ⟨x0, hx0step, hx0other⟩ := hLstep h hh
      refine ⟨emb x0, ?_, ?_⟩
      · rw [hf_emb, hf_emb, hx0step]; intro heq; rw [col_eq_iff] at heq; omega
      · intro w hw
        cases w with
        | inl u => exact congrArg col (hx0other (.inl u) (fun he => hw (congrArg emb he))).symm
        | inr r =>
          cases hr : enc.symm r with
          | inl iz =>
            have hr' : r = enc (.inl iz) := by rw [← hr, Equiv.apply_symm_apply]
            have hne : (Sum.inr iz : E) ≠ x0 := fun he => hw (by rw [← he]; simp [emb, hr'])
            simp only [f, hr]
            exact congrArg col (hx0other (.inr iz) hne).symm
          | inr c => simp only [f, hr]

lemma pcx629_backward_up (k n1 n2 : ℕ) (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2))
    (p1 : Fin (k + 1) → Fin n1) (p2 : Fin (k + 1) → Fin n2)
    (H1 : Fin n1 → ℤ) (H2 : Fin n2 → ℤ)
    (hc1 : G1.Connected) (hc2 : G2.Connected)
    (hH1 : ∀ v w, G1.Adj v w → |H1 v - H1 w| = 1)
    (hH2 : ∀ v w, G2.Adj v w → |H2 v - H2 w| = 1)
    (hcol : ∀ i, col (H1 (p1 i)) = col (H2 (p2 i)))
    (htest : ∀ m (E : SimpleGraph (Sum (Fin (k + 1)) (Fin m))) start goal B,
      testProp n1 k G1 p1 H1 m E start goal B ↔ testProp n2 k G2 p2 H2 m E start goal B) :
    ∀ z : Fin (k + 1) → ℕ, hist n1 k G1 p1 H1 true z = hist n2 k G2 p2 H2 true z := by
  let P := Fin (k + 1)
  let fit1 := fun s : P → ℕ =>
    ∀ i j, |(H1 (p1 i) + 2 * (s i : ℤ)) - (H1 (p1 j) + 2 * (s j : ℤ))| ≤ (G1.dist (p1 i) (p1 j) : ℤ)
  let fit2 := fun s : P → ℕ =>
    ∀ i j, |(H2 (p2 i) + 2 * (s i : ℤ)) - (H2 (p2 j) + 2 * (s j : ℤ))| ≤ (G2.dist (p2 i) (p2 j) : ℤ)
  let F1 := fun s : P → ℕ => ∑ v : Fin n1, (Finset.univ : Finset P).sup (fun i => s i - slack n1 k G1 p1 H1 true i v)
  let F2 := fun s : P → ℕ => ∑ v : Fin n2, (Finset.univ : Finset P).sup (fun i => s i - slack n2 k G2 p2 H2 true i v)
  have hbridge : ∀ (s : P → ℕ) (B : ℕ),
      (fit1 s ∧ F1 s + (∑ i : P, s i * (s i - 1) / 2) ≤ B) ↔
      (fit2 s ∧ F2 s + (∑ i : P, s i * (s i - 1) / 2) ≤ B) := by
    intro s B
    set M := (Finset.univ : Finset P).sup s + 1
    have hM : 0 < M := Nat.succ_pos _
    have hsM : ∀ i, s i ≤ M := fun i => Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ i))
    have h1 := pcx627_bridge n1 k M G1 p1 H1 hM hc1 hH1 s hsM B
    have h2 := pcx627_bridge n2 k M G2 p2 H2 hM hc2 hH2 s hsM B
    have hcol_fun : (fun i : P => col (H1 (p1 i))) = (fun i : P => col (H2 (p2 i))) := funext hcol
    rw [hcol_fun] at h1
    exact h1.symm.trans ((htest _ _ _ _ B).trans h2)
  have hfit_iff : ∀ s : P → ℕ, fit1 s ↔ fit2 s := by
    intro s
    set B := max (F1 s) (F2 s) + ∑ i : P, s i * (s i - 1) / 2
    have hb := hbridge s B
    constructor
    · intro hf; exact (hb.mp ⟨hf, by omega⟩).1
    · intro hf; exact (hb.mpr ⟨hf, by omega⟩).1
  have hF_eq_fit : ∀ s : P → ℕ, fit1 s → F1 s = F2 s := by
    intro s hf1
    have hf2 := (hfit_iff s).mp hf1
    have hle1 : F2 s ≤ F1 s := by
      have := (hbridge s (F1 s + ∑ i : P, s i * (s i - 1) / 2)).mp ⟨hf1, le_rfl⟩
      omega
    have hle2 : F1 s ≤ F2 s := by
      have := (hbridge s (F2 s + ∑ i : P, s i * (s i - 1) / 2)).mpr ⟨hf2, le_rfl⟩
      omega
    omega
  have hfit1_char : ∀ s : P → ℕ, fit1 s ↔ ∀ i j, (s i : ℤ) - (s j : ℤ) ≤ (slack n1 k G1 p1 H1 true i (p1 j) : ℤ) := by
    intro s; constructor
    · intro hf i j
      have h1 := hf i j; rw [abs_le] at h1
      have ha := two_slack_up hc1 hH1 p1 i (p1 j); omega
    · intro h i j
      have h1 := h i j; have h2 := h j i
      have ha1 := two_slack_up hc1 hH1 p1 i (p1 j)
      have ha2 := two_slack_up hc1 hH1 p1 j (p1 i)
      have hsym := dist_symm_eq hc1 (p1 i) (p1 j)
      rw [abs_le]; omega
  have hfit2_char : ∀ s : P → ℕ, fit2 s ↔ ∀ i j, (s i : ℤ) - (s j : ℤ) ≤ (slack n2 k G2 p2 H2 true i (p2 j) : ℤ) := by
    intro s; constructor
    · intro hf i j
      have h1 := hf i j; rw [abs_le] at h1
      have ha := two_slack_up hc2 hH2 p2 i (p2 j); omega
    · intro h i j
      have h1 := h i j; have h2 := h j i
      have ha1 := two_slack_up hc2 hH2 p2 i (p2 j)
      have ha2 := two_slack_up hc2 hH2 p2 j (p2 i)
      have hsym := dist_symm_eq hc2 (p2 i) (p2 j)
      rw [abs_le]; omega
  have hport_a : ∀ i j : P, slack n1 k G1 p1 H1 true i (p1 j) = slack n2 k G2 p2 H2 true i (p2 j) := by
    intro i j
    apply le_antisymm
    · let s : P → ℕ := fun l => slack n1 k G1 p1 H1 true l (p1 j)
      have hf1 : fit1 s := (hfit1_char s).mpr (fun a b => by
        have ht := slack_tri_up hc1 hH1 p1 a b (p1 j); dsimp only [s]; omega)
      have hf2 := (hfit2_char s).mp ((hfit_iff s).mp hf1) i j
      have hsj : s j = 0 := slack_self_zero hc1 hH1 p1 true j
      dsimp only [s] at hf2 hsj; omega
    · let s : P → ℕ := fun l => slack n2 k G2 p2 H2 true l (p2 j)
      have hf2 : fit2 s := (hfit2_char s).mpr (fun a b => by
        have ht := slack_tri_up hc2 hH2 p2 a b (p2 j); dsimp only [s]; omega)
      have hf1 := (hfit1_char s).mp ((hfit_iff s).mpr hf2) i j
      have hsj : s j = 0 := slack_self_zero hc2 hH2 p2 true j
      dsimp only [s] at hf1 hsj; omega
  have hF_all : ∀ t : P → ℕ, F1 t = F2 t := by
    intro t
    let r : P → ℕ := fun i => (Finset.univ : Finset P).sup (fun j => t j - slack n1 k G1 p1 H1 true j (p1 i))
    have hfr1 : fit1 r := (hfit1_char r).mpr (fun i l => by
      have hle : r i ≤ r l + slack n1 k G1 p1 H1 true i (p1 l) := by
        dsimp only [r]; rw [Finset.sup_le_iff]; intro j _
        have htri := slack_tri_up hc1 hH1 p1 j i (p1 l)
        have hsup := Finset.le_sup (f := fun j => t j - slack n1 k G1 p1 H1 true j (p1 l)) (Finset.mem_univ j)
        omega
      omega)
    have hF1_eq : F1 r = F1 t := by
      apply Finset.sum_congr rfl; intro v _
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro i _
        have hle : r i - slack n1 k G1 p1 H1 true i v ≤
            (Finset.univ : Finset P).sup (fun j => t j - slack n1 k G1 p1 H1 true j v) := by
          by_cases hri : r i = 0
          · simp [hri]
          · have hne : (Finset.univ : Finset P).Nonempty := Finset.univ_nonempty
            have hle' : r i ≤ slack n1 k G1 p1 H1 true i v +
                (Finset.univ : Finset P).sup (fun j => t j - slack n1 k G1 p1 H1 true j v) := by
              dsimp only [r]; rw [Finset.sup_le_iff]; intro j _
              have htri := slack_tri_up hc1 hH1 p1 j i v
              have hsup := Finset.le_sup (f := fun j => t j - slack n1 k G1 p1 H1 true j v) (Finset.mem_univ j)
              omega
            omega
        exact hle
      · rw [Finset.sup_le_iff]; intro i _
        have hri : t i ≤ r i := by
          have := Finset.le_sup (f := fun j => t j - slack n1 k G1 p1 H1 true j (p1 i)) (Finset.mem_univ i)
          rw [slack_self_zero hc1 hH1 p1 true i, Nat.sub_zero] at this; exact this
        have hsup := Finset.le_sup (f := fun j => r j - slack n1 k G1 p1 H1 true j v) (Finset.mem_univ i)
        omega
    have hF2_eq : F2 r = F2 t := by
      apply Finset.sum_congr rfl; intro v _
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro i _
        have hle' : r i ≤ slack n2 k G2 p2 H2 true i v +
            (Finset.univ : Finset P).sup (fun j => t j - slack n2 k G2 p2 H2 true j v) := by
          dsimp only [r]; rw [Finset.sup_le_iff]; intro j _
          rw [hport_a j i]
          have htri := slack_tri_up hc2 hH2 p2 j i v
          have hsup := Finset.le_sup (f := fun j => t j - slack n2 k G2 p2 H2 true j v) (Finset.mem_univ j)
          omega
        omega
      · rw [Finset.sup_le_iff]; intro i _
        have hri : t i ≤ r i := by
          have := Finset.le_sup (f := fun j => t j - slack n1 k G1 p1 H1 true j (p1 i)) (Finset.mem_univ i)
          rw [slack_self_zero hc1 hH1 p1 true i, Nat.sub_zero] at this; exact this
        have hsup := Finset.le_sup (f := fun j => r j - slack n2 k G2 p2 H2 true j v) (Finset.mem_univ i)
        omega
    rw [← hF1_eq, ← hF2_eq]
    exact hF_eq_fit r hfr1
  have hdiff_quad : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n) (H : Fin n → ℤ) (z : P → ℕ),
      (∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => z i - slack n k G p H true i v)) =
      (∑ v : Fin n, (Finset.univ : Finset P).sup (fun i => (z i - 1) - slack n k G p H true i v)) +
      (Finset.univ.filter (fun v : Fin n => ¬ ∀ i, z i ≤ slack n k G p H true i v)).card := by
    intro n G p H z
    have hcard_eq : (Finset.univ.filter (fun v : Fin n => ¬ ∀ i, z i ≤ slack n k G p H true i v)).card =
        ∑ v : Fin n, if ¬ ∀ i, z i ≤ slack n k G p H true i v then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    by_cases hv : ∀ i, z i ≤ slack n k G p H true i v
    · rw [ite_eq_right_iff.mpr (fun h => absurd hv h), add_zero]
      have h1 : (Finset.univ : Finset P).sup (fun i => z i - slack n k G p H true i v) = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [Finset.sup_le_iff]; intro i _; have := hv i; omega
      have h2 : (Finset.univ : Finset P).sup (fun i => (z i - 1) - slack n k G p H true i v) = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [Finset.sup_le_iff]; intro i _; have := hv i; omega
      rw [h1, h2]
    · simp only [hv, not_false_eq_true, ↓reduceIte]
      have hne : ∃ i, slack n k G p H true i v < z i := by
        by_contra hall; apply hv; intro i; by_contra hlt; exact hall ⟨i, by omega⟩
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro i _
        have hsup := Finset.le_sup (f := fun j => (z j - 1) - slack n k G p H true j v) (Finset.mem_univ i)
        omega
      · obtain ⟨i0, hi0⟩ := hne
        have hpos : 0 < (Finset.univ : Finset P).sup (fun i => z i - slack n k G p H true i v) := by
          have hsup := Finset.le_sup (f := fun j => z j - slack n k G p H true j v) (Finset.mem_univ i0)
          omega
        have hle_sub : (Finset.univ : Finset P).sup (fun i => (z i - 1) - slack n k G p H true i v) + 1 ≤
            (Finset.univ : Finset P).sup (fun i => z i - slack n k G p H true i v) := by
          have hle0 : (Finset.univ : Finset P).sup (fun i => (z i - 1) - slack n k G p H true i v) ≤
              (Finset.univ : Finset P).sup (fun i => z i - slack n k G p H true i v) - 1 := by
            rw [Finset.sup_le_iff]; intro i _
            have hsup := Finset.le_sup (f := fun j => z j - slack n k G p H true j v) (Finset.mem_univ i)
            omega
          omega
        exact hle_sub
  have hnot_quad : ∀ z : P → ℕ,
      (Finset.univ.filter (fun v : Fin n1 => ¬ ∀ i, z i ≤ slack n1 k G1 p1 H1 true i v)).card =
      (Finset.univ.filter (fun v : Fin n2 => ¬ ∀ i, z i ≤ slack n2 k G2 p2 H2 true i v)).card := by
    intro z
    have h1 := hdiff_quad n1 G1 p1 H1 z
    have h2 := hdiff_quad n2 G2 p2 H2 z
    have hFz := hF_all z
    have hFz1 := hF_all (fun i => z i - 1)
    dsimp only [F1, F2] at hFz hFz1
    omega
  set Mmax := max ((Finset.univ : Finset (Fin n1)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 true i v)))
                  ((Finset.univ : Finset (Fin n2)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 true i v))) + 1
  have hbound1 : ∀ (v : Fin n1) (i : P), slack n1 k G1 p1 H1 true i v < Mmax := by
    intro v i
    have h1 : slack n1 k G1 p1 H1 true i v ≤ (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 true i v) :=
      Finset.le_sup (f := fun i => slack n1 k G1 p1 H1 true i v) (Finset.mem_univ i)
    have h2 : (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 true i v) ≤
        (Finset.univ : Finset (Fin n1)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 true i v)) :=
      Finset.le_sup (f := fun v : Fin n1 => (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 true i v)) (Finset.mem_univ v)
    have h3 : (Finset.univ : Finset (Fin n1)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 true i v)) < Mmax := by
      dsimp only [Mmax]; omega
    omega
  have hbound2 : ∀ (v : Fin n2) (i : P), slack n2 k G2 p2 H2 true i v < Mmax := by
    intro v i
    have h1 : slack n2 k G2 p2 H2 true i v ≤ (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 true i v) :=
      Finset.le_sup (f := fun i => slack n2 k G2 p2 H2 true i v) (Finset.mem_univ i)
    have h2 : (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 true i v) ≤
        (Finset.univ : Finset (Fin n2)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 true i v)) :=
      Finset.le_sup (f := fun v : Fin n2 => (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 true i v)) (Finset.mem_univ v)
    have h3 : (Finset.univ : Finset (Fin n2)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 true i v)) < Mmax := by
      dsimp only [Mmax]; omega
    omega
  have hn_eq : n1 = n2 := by
    have hq := hnot_quad (fun _ => Mmax)
    have h1 : (Finset.univ.filter (fun v : Fin n1 => ¬ ∀ i, Mmax ≤ slack n1 k G1 p1 H1 true i v)) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro hall; have := hall ⟨0, Nat.succ_pos k⟩; have := hbound1 v ⟨0, Nat.succ_pos k⟩; omega
    have h2 : (Finset.univ.filter (fun v : Fin n2 => ¬ ∀ i, Mmax ≤ slack n2 k G2 p2 H2 true i v)) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro hall; have := hall ⟨0, Nat.succ_pos k⟩; have := hbound2 v ⟨0, Nat.succ_pos k⟩; omega
    rw [h1, h2, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hq
    exact hq
  have hquad_eq : ∀ z : P → ℕ,
      (Finset.univ.filter (fun v : Fin n1 => ∀ i, z i ≤ slack n1 k G1 p1 H1 true i v)).card =
      (Finset.univ.filter (fun v : Fin n2 => ∀ i, z i ≤ slack n2 k G2 p2 H2 true i v)).card := by
    intro z
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n1)))
      (p := fun v => ∀ i, z i ≤ slack n1 k G1 p1 H1 true i v)
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n2)))
      (p := fun v => ∀ i, z i ≤ slack n2 k G2 p2 H2 true i v)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    have hnq := hnot_quad z
    omega
  have hhist_all : ∀ (d : ℕ) (z : P → ℕ), (∀ i, z i ≤ Mmax) →
      (∑ i : P, (Mmax - z i)) = d → hist n1 k G1 p1 H1 true z = hist n2 k G2 p2 H2 true z := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro z hzM hsum
      rw [hist_eq_card, hist_eq_card]
      let Box : Finset (P → Fin (Mmax + 1)) := Finset.univ
      let toFun : (P → Fin (Mmax + 1)) → (P → ℕ) := fun y i => (y i).val
      have hdecomp : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n) (H : Fin n → ℤ)
          (hb : ∀ (v : Fin n) (i : P), slack n k G p H true i v < Mmax),
          (Finset.univ.filter (fun v : Fin n => ∀ i, z i ≤ slack n k G p H true i v)).card =
          (Finset.univ.filter (fun v : Fin n => ∀ i, slack n k G p H true i v = z i)).card +
          ∑ y ∈ Box.filter (fun y => (∀ i, z i ≤ (y i).val) ∧ toFun y ≠ z),
            (Finset.univ.filter (fun v : Fin n => ∀ i, slack n k G p H true i v = toFun y i)).card := by
        intro n G p H hb
        have hpart : (Finset.univ.filter (fun v : Fin n => ∀ i, z i ≤ slack n k G p H true i v)).card =
            ∑ y ∈ Box.filter (fun y => ∀ i, z i ≤ (y i).val),
              (Finset.univ.filter (fun v : Fin n => ∀ i, slack n k G p H true i v = toFun y i)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Box]
            constructor
            · intro hv
              refine ⟨fun i => ⟨slack n k G p H true i v, Nat.lt_succ_of_lt (hb v i)⟩, ?_, ?_⟩
              · exact hv
              · intro i; rfl
            · rintro ⟨y, hyz, hyv⟩ i
              rw [hyv i]; exact hyz i
          · intro y1 _ y2 _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro v hv1 hv2
            apply hne; funext i; apply Fin.ext
            have h1 := (Finset.mem_filter.mp hv1).2 i
            have h2 := (Finset.mem_filter.mp hv2).2 i
            dsimp only [toFun] at h1 h2; omega
        rw [hpart]
        let yz : P → Fin (Mmax + 1) := fun i => ⟨z i, Nat.lt_succ_of_le (hzM i)⟩
        have hyz_mem : yz ∈ Box.filter (fun y => ∀ i, z i ≤ (y i).val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hyz_mem]
        congr 1
        · apply Finset.sum_congr
          · ext y
            simp only [Finset.mem_erase, Finset.mem_filter, Box, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hne, hle⟩; refine ⟨hle, fun he => hne (funext fun i => Fin.ext (congrFun he i))⟩
            · rintro ⟨hle, hne⟩; refine ⟨fun he => hne (by subst he; rfl), hle⟩
          · intro _ _; rfl
      have h1 := hdecomp n1 G1 p1 H1 hbound1
      have h2 := hdecomp n2 G2 p2 H2 hbound2
      have hsum_eq : ∑ y ∈ Box.filter (fun y => (∀ i, z i ≤ (y i).val) ∧ toFun y ≠ z),
            (Finset.univ.filter (fun v : Fin n1 => ∀ i, slack n1 k G1 p1 H1 true i v = toFun y i)).card =
          ∑ y ∈ Box.filter (fun y => (∀ i, z i ≤ (y i).val) ∧ toFun y ≠ z),
            (Finset.univ.filter (fun v : Fin n2 => ∀ i, slack n2 k G2 p2 H2 true i v = toFun y i)).card := by
        apply Finset.sum_congr rfl
        intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨hle, hne⟩
        have hyM : ∀ i, toFun y i ≤ Mmax := fun i => Nat.le_of_lt_succ (y i).isLt
        have hlt_sum : (∑ i : P, (Mmax - toFun y i)) < d := by
          rw [← hsum]
          have hstrict : ∃ i, z i < toFun y i := by
            by_contra hall; apply hne; funext i
            have h1 := hle i; have h2 : ¬ (z i < toFun y i) := fun h => hall ⟨i, h⟩
            dsimp only [toFun] at h2 ⊢; omega
          obtain ⟨i0, hi0⟩ := hstrict
          apply Finset.sum_lt_sum
          · intro i _; have h1 := hle i; have h2 := hyM i; dsimp only [toFun] at h1 h2 ⊢; omega
          · exact ⟨i0, Finset.mem_univ i0, by have h2 := hyM i0; dsimp only [toFun] at hi0 h2 ⊢; omega⟩
        have hrec := ih (∑ i : P, (Mmax - toFun y i)) hlt_sum (toFun y) hyM rfl
        rwa [hist_eq_card, hist_eq_card] at hrec
      have hq := hquad_eq z
      omega
  intro z
  by_cases hzM : ∀ i, z i ≤ Mmax
  · exact hhist_all (∑ i : P, (Mmax - z i)) z hzM rfl
  · rw [hist_eq_card, hist_eq_card]
    have hgt : ∃ i, Mmax < z i := by
      by_contra hall; apply hzM; intro i; by_contra h; exact hall ⟨i, by omega⟩
    obtain ⟨i0, hi0⟩ := hgt
    have he1 : Finset.univ.filter (fun v : Fin n1 => ∀ i, slack n1 k G1 p1 H1 true i v = z i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro v _ hall
      have := hall i0; have := hbound1 v i0; omega
    have he2 : Finset.univ.filter (fun v : Fin n2 => ∀ i, slack n2 k G2 p2 H2 true i v = z i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro v _ hall
      have := hall i0; have := hbound2 v i0; omega
    simp [he1, he2]

lemma pcx629_backward (k n1 n2 : ℕ) (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2))
    (p1 : Fin (k + 1) → Fin n1) (p2 : Fin (k + 1) → Fin n2)
    (H1 : Fin n1 → ℤ) (H2 : Fin n2 → ℤ)
    (hc1 : G1.Connected) (hc2 : G2.Connected)
    (hH1 : ∀ v w, G1.Adj v w → |H1 v - H1 w| = 1)
    (hH2 : ∀ v w, G2.Adj v w → |H2 v - H2 w| = 1)
    (hcol : ∀ i, col (H1 (p1 i)) = col (H2 (p2 i)))
    (htest : ∀ m (E : SimpleGraph (Sum (Fin (k + 1)) (Fin m))) start goal B,
      testProp n1 k G1 p1 H1 m E start goal B ↔ testProp n2 k G2 p2 H2 m E start goal B) :
    ∀ up (z : Fin (k + 1) → ℕ), hist n1 k G1 p1 H1 up z = hist n2 k G2 p2 H2 up z := by
  intro up z
  cases up with
  | true => exact pcx629_backward_up k n1 n2 G1 G2 p1 p2 H1 H2 hc1 hc2 hH1 hH2 hcol htest z
  | false =>
    have hH1' : ∀ v w, G1.Adj v w → |-H1 v - -H1 w| = 1 := by
      intro v w hvw
      have : -H1 v - -H1 w = -(H1 v - H1 w) := by ring
      rw [this, abs_neg]; exact hH1 v w hvw
    have hH2' : ∀ v w, G2.Adj v w → |-H2 v - -H2 w| = 1 := by
      intro v w hvw
      have : -H2 v - -H2 w = -(H2 v - H2 w) := by ring
      rw [this, abs_neg]; exact hH2 v w hvw
    have hcol' : ∀ i, col (-H1 (p1 i)) = col (-H2 (p2 i)) := by
      intro i; rw [← flipCol_col_neg, ← flipCol_col_neg, hcol i]
    have htest' : ∀ m (E : SimpleGraph (Sum (Fin (k + 1)) (Fin m))) start goal B,
        testProp n1 k G1 p1 (fun v => -H1 v) m E start goal B ↔
        testProp n2 k G2 p2 (fun v => -H2 v) m E start goal B := by
      intro m E start goal B
      have h1 := testProp_neg_H n1 k G1 p1 H1 m E (fun a => flipCol (start a)) (fun a => flipCol (goal a)) B
      have h2 := testProp_neg_H n2 k G2 p2 H2 m E (fun a => flipCol (start a)) (fun a => flipCol (goal a)) B
      have hs : (fun a => flipCol (flipCol (start a))) = start := funext (fun a => flipCol_invol _)
      have hg : (fun a => flipCol (flipCol (goal a))) = goal := funext (fun a => flipCol_invol _)
      rw [hs, hg] at h1 h2
      exact h1.trans ((htest m E _ _ B).trans h2.symm)
    have hup := pcx629_backward_up k n1 n2 G1 G2 p1 p2 (fun v => -H1 v) (fun v => -H2 v)
      hc1 hc2 hH1' hH2' hcol' htest' z
    have hneg1 : hist n1 k G1 p1 (fun v => -H1 v) true z = hist n1 k G1 p1 H1 false z := by
      unfold hist; congr 1; funext v; simp [slack_neg_H]
    have hneg2 : hist n2 k G2 p2 (fun v => -H2 v) true z = hist n2 k G2 p2 H2 false z := by
      unfold hist; congr 1; funext v; simp [slack_neg_H]
    rw [← hneg1, ← hneg2]; exact hup

lemma sum_eq_of_hist_eq (k n1 n2 : ℕ) (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2))
    (p1 : Fin (k + 1) → Fin n1) (p2 : Fin (k + 1) → Fin n2)
    (H1 : Fin n1 → ℤ) (H2 : Fin n2 → ℤ) (up : Bool)
    (hhist : ∀ z : Fin (k + 1) → ℕ, hist n1 k G1 p1 H1 up z = hist n2 k G2 p2 H2 up z)
    (g : (Fin (k + 1) → ℕ) → ℕ) :
    (∑ v : Fin n1, g (fun i => slack n1 k G1 p1 H1 up i v)) =
    (∑ v : Fin n2, g (fun i => slack n2 k G2 p2 H2 up i v)) := by
  let P := Fin (k + 1)
  set Mmax := max ((Finset.univ : Finset (Fin n1)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 up i v)))
                  ((Finset.univ : Finset (Fin n2)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 up i v))) + 1
  have hb1 : ∀ (v : Fin n1) (i : P), slack n1 k G1 p1 H1 up i v < Mmax := by
    intro v i
    have h1 : slack n1 k G1 p1 H1 up i v ≤ (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 up i v) :=
      Finset.le_sup (f := fun i => slack n1 k G1 p1 H1 up i v) (Finset.mem_univ i)
    have h2 : (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 up i v) ≤
        (Finset.univ : Finset (Fin n1)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 up i v)) :=
      Finset.le_sup (f := fun v : Fin n1 => (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 up i v)) (Finset.mem_univ v)
    have h3 : (Finset.univ : Finset (Fin n1)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n1 k G1 p1 H1 up i v)) < Mmax := by
      dsimp only [Mmax]; omega
    omega
  have hb2 : ∀ (v : Fin n2) (i : P), slack n2 k G2 p2 H2 up i v < Mmax := by
    intro v i
    have h1 : slack n2 k G2 p2 H2 up i v ≤ (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 up i v) :=
      Finset.le_sup (f := fun i => slack n2 k G2 p2 H2 up i v) (Finset.mem_univ i)
    have h2 : (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 up i v) ≤
        (Finset.univ : Finset (Fin n2)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 up i v)) :=
      Finset.le_sup (f := fun v : Fin n2 => (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 up i v)) (Finset.mem_univ v)
    have h3 : (Finset.univ : Finset (Fin n2)).sup (fun v => (Finset.univ : Finset P).sup (fun i => slack n2 k G2 p2 H2 up i v)) < Mmax := by
      dsimp only [Mmax]; omega
    omega
  let toFun : (P → Fin Mmax) → (P → ℕ) := fun y i => (y i).val
  have hdecomp : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n) (H : Fin n → ℤ)
      (hb : ∀ (v : Fin n) (i : P), slack n k G p H up i v < Mmax),
      (∑ v : Fin n, g (fun i => slack n k G p H up i v)) =
      ∑ y : P → Fin Mmax, hist n k G p H up (toFun y) * g (toFun y) := by
    intro n G p H hb
    let φ : Fin n → (P → Fin Mmax) := fun v i => ⟨slack n k G p H up i v, hb v i⟩
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (P → Fin Mmax)))
      (g := φ) (fun _ _ => Finset.mem_univ _)
      (f := fun v => g (fun i => slack n k G p H up i v))).symm
    rw [hfib]
    apply Finset.sum_congr rfl
    intro y _
    have hconst : ∑ v ∈ Finset.univ.filter (fun v : Fin n => φ v = y), g (fun i => slack n k G p H up i v) =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin n => φ v = y), g (toFun y) := by
      apply Finset.sum_congr rfl; intro v hv
      have hvy := (Finset.mem_filter.mp hv).2
      congr 1; funext i
      have hi := congrFun hvy i
      exact congrArg Fin.val hi
    rw [hconst, Finset.sum_const, smul_eq_mul, hist_eq_card]
    congr 1; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, toFun]
    constructor
    · intro h i; exact congrArg Fin.val (congrFun h i)
    · intro h; funext i; exact Fin.ext (h i)
  rw [hdecomp n1 G1 p1 H1 hb1, hdecomp n2 G2 p2 H2 hb2]
  apply Finset.sum_congr rfl; intro y _; rw [hhist (toFun y)]

lemma port_slack_eq_of_hist_eq (k n1 n2 : ℕ) (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2))
    (p1 : Fin (k + 1) → Fin n1) (p2 : Fin (k + 1) → Fin n2)
    (H1 : Fin n1 → ℤ) (H2 : Fin n2 → ℤ)
    (hc1 : G1.Connected) (hc2 : G2.Connected)
    (hH1 : ∀ v w, G1.Adj v w → |H1 v - H1 w| = 1)
    (hH2 : ∀ v w, G2.Adj v w → |H2 v - H2 w| = 1)
    (hhist : ∀ up (z : Fin (k + 1) → ℕ), hist n1 k G1 p1 H1 up z = hist n2 k G2 p2 H2 up z) :
    ∀ up (i j : Fin (k + 1)), slack n1 k G1 p1 H1 up i (p1 j) = slack n2 k G2 p2 H2 up i (p2 j) := by
  have hex12 : ∀ up (v1 : Fin n1), ∃ v2 : Fin n2, ∀ l, slack n2 k G2 p2 H2 up l v2 = slack n1 k G1 p1 H1 up l v1 := by
    intro up v1
    let z : Fin (k + 1) → ℕ := fun l => slack n1 k G1 p1 H1 up l v1
    have hpos1 : 0 < (Finset.univ.filter (fun v : Fin n1 => ∀ l, slack n1 k G1 p1 H1 up l v = z l)).card :=
      Finset.card_pos.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1, fun _ => rfl⟩⟩
    have hpos2 : 0 < (Finset.univ.filter (fun v : Fin n2 => ∀ l, slack n2 k G2 p2 H2 up l v = z l)).card := by
      rw [← hist_eq_card, ← hhist up z, hist_eq_card]; exact hpos1
    obtain ⟨v2, hv2⟩ := Finset.card_pos.mp hpos2
    exact ⟨v2, (Finset.mem_filter.mp hv2).2⟩
  have hex21 : ∀ up (v2 : Fin n2), ∃ v1 : Fin n1, ∀ l, slack n1 k G1 p1 H1 up l v1 = slack n2 k G2 p2 H2 up l v2 := by
    intro up v2
    let z : Fin (k + 1) → ℕ := fun l => slack n2 k G2 p2 H2 up l v2
    have hpos2 : 0 < (Finset.univ.filter (fun v : Fin n2 => ∀ l, slack n2 k G2 p2 H2 up l v = z l)).card :=
      Finset.card_pos.mpr ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ v2, fun _ => rfl⟩⟩
    have hpos1 : 0 < (Finset.univ.filter (fun v : Fin n1 => ∀ l, slack n1 k G1 p1 H1 up l v = z l)).card := by
      rw [← hist_eq_card, hhist up z, hist_eq_card]; exact hpos2
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp hpos1
    exact ⟨v1, (Finset.mem_filter.mp hv1).2⟩
  intro up i j
  apply le_antisymm
  · obtain ⟨v2, hv2⟩ := hex12 up (p1 j)
    have hj0 : slack n2 k G2 p2 H2 up j v2 = 0 := by rw [hv2 j, slack_self_zero hc1 hH1 p1 up j]
    have hi : slack n1 k G1 p1 H1 up i (p1 j) = slack n2 k G2 p2 H2 up i v2 := (hv2 i).symm
    rw [hi]
    cases up with
    | true => have := slack_tri_up hc2 hH2 p2 i j v2; omega
    | false => have := slack_tri_dn hc2 hH2 p2 i j v2; omega
  · obtain ⟨v1, hv1⟩ := hex21 up (p2 j)
    have hj0 : slack n1 k G1 p1 H1 up j v1 = 0 := by rw [hv1 j, slack_self_zero hc2 hH2 p2 up j]
    have hi : slack n2 k G2 p2 H2 up i (p2 j) = slack n1 k G1 p1 H1 up i v1 := (hv1 i).symm
    rw [hi]
    cases up with
    | true => have := slack_tri_up hc1 hH1 p1 i j v1; omega
    | false => have := slack_tri_dn hc1 hH1 p1 i j v1; omega

def edgeOk (c1 c2 : Fin 3) (dx dy : ℤ) : Prop :=
  (((c1.val : ℤ) - (c2.val : ℤ)) % 3 = 1 ∧ dy - 1 ≤ dx ∧ dx ≤ dy) ∨
  (((c1.val : ℤ) - (c2.val : ℤ)) % 3 = 2 ∧ dy ≤ dx ∧ dx ≤ dy + 1)

lemma edgeOk_zero (c1 c2 : Fin 3) (hne : c1 ≠ c2) : edgeOk c1 c2 0 0 := by
  have h1 := c1.isLt; have h2 := c2.isLt
  have hne' : c1.val ≠ c2.val := fun h => hne (Fin.ext h)
  by_cases hc : ((c1.val : ℤ) - (c2.val : ℤ)) % 3 = 1
  · exact Or.inl ⟨hc, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

lemma edgeOk_symm (c1 c2 : Fin 3) (dx dy : ℤ) : edgeOk c1 c2 dx dy ↔ edgeOk c2 c1 dy dx := by
  have h1 := c1.isLt; have h2 := c2.isLt
  unfold edgeOk; constructor <;> rintro (⟨h, a, b⟩ | ⟨h, a, b⟩)
  · exact Or.inr ⟨by omega, by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega, by omega⟩

lemma edgeOk_ne_col (a b dx dy : ℤ) (hok : edgeOk (col a) (col b) dx dy) :
    col (a + 2 * dx) ≠ col (b + 2 * dy) := by
  intro heq; rw [col_eq_iff] at heq
  rw [edgeOk, col_val, col_val] at hok
  have ha1 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have ha2 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hb1 : 0 ≤ b % 3 := Int.emod_nonneg b (by decide)
  have hb2 : b % 3 < 3 := Int.emod_lt_of_pos b (by decide)
  rcases hok with ⟨hc, hlo, hhi⟩ | ⟨hc, hlo, hhi⟩ <;> omega

lemma edgeOk_step (a b dx dy dx' dy' : ℤ)
    (hok : edgeOk (col a) (col b) dx dy)
    (hstep : |dx' - dx| + |dy' - dy| ≤ 1)
    (hne : col (a + 2 * dx') ≠ col (b + 2 * dy')) :
    edgeOk (col a) (col b) dx' dy' := by
  have hne' : (a + 2 * dx') % 3 ≠ (b + 2 * dy') % 3 := fun h => hne ((col_eq_iff _ _).mpr h)
  rw [edgeOk, col_val, col_val] at hok ⊢
  have ha1 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have ha2 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hb1 : 0 ≤ b % 3 := Int.emod_nonneg b (by decide)
  have hb2 : b % 3 < 3 := Int.emod_lt_of_pos b (by decide)
  have h1 : -1 ≤ dx' - dx ∧ dx' - dx ≤ 1 := by
    have : |dx' - dx| ≤ 1 := by
      have : 0 ≤ |dy' - dy| := abs_nonneg _
      omega
    exact abs_le.mp this
  have h2 : -1 ≤ dy' - dy ∧ dy' - dy ≤ 1 := by
    have : |dy' - dy| ≤ 1 := by
      have : 0 ≤ |dx' - dx| := abs_nonneg _
      omega
    exact abs_le.mp this
  have h3 : (dx' = dx ∨ dy' = dy) := by
    by_contra hboth
    have hx : 1 ≤ |dx' - dx| := by
      have : dx' - dx ≠ 0 := fun h => hboth (Or.inl (by omega))
      rcases lt_or_gt_of_ne this with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have hy : 1 ≤ |dy' - dy| := by
      have : dy' - dy ≠ 0 := fun h => hboth (Or.inr (by omega))
      rcases lt_or_gt_of_ne this with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    omega
  rcases h3 with rfl | rfl
  · rcases hok with ⟨hc, hlo, hhi⟩ | ⟨hc, hlo, hhi⟩
    · left; refine ⟨hc, ?_, ?_⟩ <;> omega
    · right; refine ⟨hc, ?_, ?_⟩ <;> omega
  · rcases hok with ⟨hc, hlo, hhi⟩ | ⟨hc, hlo, hhi⟩
    · left; refine ⟨hc, ?_, ?_⟩ <;> omega
    · right; refine ⟨hc, ?_, ?_⟩ <;> omega

lemma edgeOk_max_both (c1 c2 : Fin 3) (x1 y1 x2 y2 : ℤ)
    (h1 : edgeOk c1 c2 x1 y1) (h2 : edgeOk c1 c2 x2 y2) :
    edgeOk c1 c2 (max x1 x2) (max y1 y2) := by
  unfold edgeOk at h1 h2 ⊢
  rcases h1 with ⟨hc, a1, b1⟩ | ⟨hc, a1, b1⟩ <;> rcases h2 with ⟨hc', a2, b2⟩ | ⟨hc', a2, b2⟩
  · left; exact ⟨hc, by omega, by omega⟩
  · omega
  · omega
  · right; exact ⟨hc, by omega, by omega⟩

lemma edgeOk_min_both (c1 c2 : Fin 3) (x1 y1 x2 y2 : ℤ)
    (h1 : edgeOk c1 c2 x1 y1) (h2 : edgeOk c1 c2 x2 y2) :
    edgeOk c1 c2 (min x1 x2) (min y1 y2) := by
  unfold edgeOk at h1 h2 ⊢
  rcases h1 with ⟨hc, a1, b1⟩ | ⟨hc, a1, b1⟩ <;> rcases h2 with ⟨hc', a2, b2⟩ | ⟨hc', a2, b2⟩
  · left; exact ⟨hc, by omega, by omega⟩
  · omega
  · omega
  · right; exact ⟨hc, by omega, by omega⟩

lemma edgeOk_pos_add_neg (c1 c2 : Fin 3) (tx ty mx my : ℤ)
    (ht : edgeOk c1 c2 tx ty) (hm : edgeOk c1 c2 mx my)
    (hmx1 : min tx 0 ≤ mx) (hmx2 : mx ≤ 0)
    (hmy1 : min ty 0 ≤ my) (hmy2 : my ≤ 0) :
    edgeOk c1 c2 (max tx 0 + mx) (max ty 0 + my) := by
  unfold edgeOk at ht hm ⊢
  rcases ht with ⟨hc, a1, b1⟩ | ⟨hc, a1, b1⟩ <;> rcases hm with ⟨hc', a2, b2⟩ | ⟨hc', a2, b2⟩
  · left; exact ⟨hc, by omega, by omega⟩
  · omega
  · omega
  · right; exact ⟨hc, by omega, by omega⟩

lemma edgeOk_abs_one_iff (a b dx dy : ℤ) (hab : |a - b| = 1) :
    edgeOk (col a) (col b) dx dy ↔ |(a + 2 * dx) - (b + 2 * dy)| = 1 := by
  rw [edgeOk, col_val, col_val]
  have ha1 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have ha2 : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hb1 : 0 ≤ b % 3 := Int.emod_nonneg b (by decide)
  have hb2 : b % 3 < 3 := Int.emod_lt_of_pos b (by decide)
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hab with h | h
  · have hmod : ((a % 3).toNat - (b % 3).toNat : ℤ) % 3 = 1 := by omega
    constructor
    · rintro (⟨_, lo, hi⟩ | ⟨hc, _, _⟩)
      · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
      · omega
    · intro h1; left; refine ⟨hmod, ?_, ?_⟩
      · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h2 | h2 <;> omega
      · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h2 | h2 <;> omega
  · have hmod : ((a % 3).toNat - (b % 3).toNat : ℤ) % 3 = 2 := by omega
    constructor
    · rintro (⟨hc, _, _⟩ | ⟨_, lo, hi⟩)
      · omega
      · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
    · intro h1; right; refine ⟨hmod, ?_, ?_⟩
      · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h2 | h2 <;> omega
      · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h2 | h2 <;> omega

lemma sup_up_adj (n k : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n) (H : Fin n → ℤ)
    (hconn : G.Connected) (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (r : Fin (k + 1) → ℕ) :
    ∀ u v, G.Adj u v →
      |(H u + 2 * (((Finset.univ : Finset (Fin (k + 1))).sup (fun i => r i - slack n k G p H true i u) : ℕ) : ℤ)) -
       (H v + 2 * (((Finset.univ : Finset (Fin (k + 1))).sup (fun i => r i - slack n k G p H true i v) : ℕ) : ℤ))| = 1 := by
  let P := Fin (k + 1)
  let ht : P → ℤ := fun i => H (p i) + 2 * (r i : ℤ)
  let L : Fin n → ℤ := fun v =>
    H v + 2 * (((Finset.univ : Finset P).sup (fun i => r i - slack n k G p H true i v) : ℕ) : ℤ)
  have hL_max : ∀ v : Fin n,
      L v = max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ))) := by
    intro v; dsimp only [L]
    have h1 : ∀ i : P, H v + 2 * ((r i - slack n k G p H true i v : ℕ) : ℤ) =
        max (H v) (ht i - (G.dist (p i) v : ℤ)) := by
      intro i; have ha := two_slack_up hconn hH p i v; dsimp only [ht]; omega
    apply le_antisymm
    · have hle_m : (((Finset.univ : Finset P).sup (fun i => r i - slack n k G p H true i v) : ℕ) : ℤ) ≤
          (max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
            (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) / 2 := by
        have hnat : (Finset.univ : Finset P).sup (fun i => r i - slack n k G p H true i v) ≤
            ((max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
              (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) / 2).toNat := by
          rw [Finset.sup_le_iff]; intro i _
          have hle_i : ht i - (G.dist (p i) v : ℤ) ≤
              (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) :=
            Finset.le_sup' (fun i => ht i - (G.dist (p i) v : ℤ)) (Finset.mem_univ i)
          have hi := h1 i; omega
        have hnonneg : 0 ≤ max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
            (fun i => ht i - (G.dist (p i) v : ℤ))) - H v := by omega
        omega
      have hpar_max : (max (H v) ((Finset.univ : Finset P).sup' Finset.univ_nonempty
          (fun i => ht i - (G.dist (p i) v : ℤ))) - H v) % 2 = 0 := by
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset P).Nonempty)
          (fun i => ht i - (G.dist (p i) v : ℤ))
        rw [hi0]; have ha := two_slack_up hconn hH p i0 v; dsimp only [ht]
        by_cases hc : H v ≤ H (p i0) + 2 * (r i0 : ℤ) - (G.dist (p i0) v : ℤ)
        · rw [max_eq_right hc]; omega
        · rw [max_eq_left (le_of_not_ge hc)]; simp
      omega
    · rw [max_le_iff]; constructor
      · omega
      · rw [Finset.sup'_le_iff]; intro i _
        have hle_s : r i - slack n k G p H true i v ≤
            (Finset.univ : Finset P).sup (fun i => r i - slack n k G p H true i v) :=
          Finset.le_sup (f := fun i => r i - slack n k G p H true i v) (Finset.mem_univ i)
        have ha := two_slack_up hconn hH p i v; dsimp only [ht]; omega
  intro u v huv
  have hHuv := hH u v huv
  have hlip_sup : |((Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ))) -
      ((Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)))| ≤ 1 := by
    rw [abs_le]; constructor
    · have hsub : (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) ≤
          (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) + 1 := by
        rw [Finset.sup'_le_iff]; intro i _
        have hle_i : ht i - (G.dist (p i) u : ℤ) ≤
            (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) :=
          Finset.le_sup' (fun i => ht i - (G.dist (p i) u : ℤ)) (Finset.mem_univ i)
        have hd := dist_adj_diff hconn (p i) u v huv; rw [abs_le] at hd; omega
      omega
    · have hsub : (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) u : ℤ)) ≤
          (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) + 1 := by
        rw [Finset.sup'_le_iff]; intro i _
        have hle_i : ht i - (G.dist (p i) v : ℤ) ≤
            (Finset.univ : Finset P).sup' Finset.univ_nonempty (fun i => ht i - (G.dist (p i) v : ℤ)) :=
          Finset.le_sup' (fun i => ht i - (G.dist (p i) v : ℤ)) (Finset.mem_univ i)
        have hd := dist_adj_diff hconn (p i) u v huv; rw [abs_le] at hd; omega
      omega
  have hlip : |L u - L v| ≤ 1 := by
    rw [hL_max u, hL_max v]; rw [abs_le] at hlip_sup ⊢
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hHuv with h | h <;> omega
  rw [abs_le] at hlip; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  dsimp only [L, P] at hlip
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hHuv with h | h <;> omega

lemma sup_dn_adj (n k : ℕ) (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n) (H : Fin n → ℤ)
    (hconn : G.Connected) (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (r : Fin (k + 1) → ℕ) :
    ∀ u v, G.Adj u v →
      |(H u + 2 * -(((Finset.univ : Finset (Fin (k + 1))).sup (fun i => r i - slack n k G p H false i u) : ℕ) : ℤ)) -
       (H v + 2 * -(((Finset.univ : Finset (Fin (k + 1))).sup (fun i => r i - slack n k G p H false i v) : ℕ) : ℤ))| = 1 := by
  have hHn : ∀ u v, G.Adj u v → |-H u - -H v| = 1 := by
    intro u v huv
    have : -H u - -H v = -(H u - H v) := by ring
    rw [this, abs_neg]; exact hH u v huv
  intro u v huv
  have h := sup_up_adj n k G p (fun w => -H w) hconn hHn r u v huv
  simp only [slack_neg_H] at h
  have heq : (H u + 2 * -(((Finset.univ : Finset (Fin (k + 1))).sup (fun i => r i - slack n k G p H false i u) : ℕ) : ℤ)) -
      (H v + 2 * -(((Finset.univ : Finset (Fin (k + 1))).sup (fun i => r i - slack n k G p H false i v) : ℕ) : ℤ)) =
      -((-H u + 2 * (((Finset.univ : Finset (Fin (k + 1))).sup (fun i => r i - slack n k G p H false i u) : ℕ) : ℤ)) -
        (-H v + 2 * (((Finset.univ : Finset (Fin (k + 1))).sup (fun i => r i - slack n k G p H false i v) : ℕ) : ℤ))) := by ring
  rw [heq, abs_neg]; exact h

lemma multi_step_up_max_last {α : Type} [Fintype α] [DecidableEq α] (Adj : α → α → Prop)
    (hirr : ∀ x, ¬ Adj x x)
    (h1 h2 : α → ℤ)
    (hadj1 : ∀ x y, Adj x y → |h1 x - h1 y| = 1)
    (hadj2 : ∀ x y, Adj x y → |h2 x - h2 y| = 1)
    (hstep02 : ∀ x, h2 x = h1 x ∨ h2 x = h1 x + 2)
    (p0 : α) (hp0_lt : h2 p0 = h1 p0 + 2)
    (hp0_max : ∀ x, h2 x = h1 x + 2 → x ≠ p0 → h1 x < h1 p0) :
    let D := ∑ x : α, (h2 x - h1 x).natAbs / 2
    ∃ L : ℕ → α → ℤ,
      L 0 = h1 ∧ L D = h2 ∧
      (∀ s ≤ D, ∀ x y, Adj x y → |L s x - L s y| = 1) ∧
      (∀ s ≤ D, ∀ x, h1 x = h2 x → L s x = h1 x) ∧
      (∀ s < D, L s p0 = h1 p0) ∧
      (∀ s < D, ∃ v, L (s + 1) v = L s v + 2 ∧ ∀ w, w ≠ v → L (s + 1) w = L s w) := by
  intro D
  suffices hgen : ∀ (d : ℕ) (h1 : α → ℤ),
      (∀ x y, Adj x y → |h1 x - h1 y| = 1) →
      (∀ x, h2 x = h1 x ∨ h2 x = h1 x + 2) →
      h2 p0 = h1 p0 + 2 →
      (∀ x, h2 x = h1 x + 2 → x ≠ p0 → h1 x < h1 p0) →
      (∑ x : α, (h2 x - h1 x).natAbs / 2) = d →
      ∃ L : ℕ → α → ℤ,
        L 0 = h1 ∧ L d = h2 ∧
        (∀ s ≤ d, ∀ x y, Adj x y → |L s x - L s y| = 1) ∧
        (∀ s ≤ d, ∀ x, h1 x = h2 x → L s x = h1 x) ∧
        (∀ s < d, L s p0 = h1 p0) ∧
        (∀ s < d, ∃ v, L (s + 1) v = L s v + 2 ∧ ∀ w, w ≠ v → L (s + 1) w = L s w) from
    hgen D h1 hadj1 hstep02 hp0_lt hp0_max rfl
  intro d
  induction d with
  | zero =>
    intro h1 _ _ hp0 _ hsum
    have hle_sum : (h2 p0 - h1 p0).natAbs / 2 ≤ ∑ y : α, (h2 y - h1 y).natAbs / 2 :=
      Finset.single_le_sum (f := fun y : α => (h2 y - h1 y).natAbs / 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p0)
    omega
  | succ d ih =>
    intro h1 hadj1 hstep02 hp0 hp0max hsum
    set S := Finset.univ.filter (fun x : α => h1 x < h2 x)
    have hp0S : p0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p0, by omega⟩
    have hne : S.Nonempty := ⟨p0, hp0S⟩
    obtain ⟨v0, hv0S, hv0min⟩ := Finset.exists_min_image S h1 hne
    have hv0lt : h1 v0 < h2 v0 := (Finset.mem_filter.mp hv0S).2
    have hv0_eq : h2 v0 = h1 v0 + 2 := by rcases hstep02 v0 with h | h <;> omega
    let h1' : α → ℤ := fun x => if x = v0 then h1 x + 2 else h1 x
    have hstep02' : ∀ x, h2 x = h1' x ∨ h2 x = h1' x + 2 := by
      intro x; by_cases hx : x = v0
      · subst hx; left; simp [h1', hv0_eq]
      · simp only [h1', hx, ↓reduceIte]; exact hstep02 x
    have hadj1' : ∀ x y, Adj x y → |h1' x - h1' y| = 1 := by
      intro x y hxy
      have h1xy := hadj1 x y hxy; have h2xy := hadj2 x y hxy
      by_cases hx : x = v0
      · have hy : y ≠ v0 := by intro he; rw [hx, he] at hxy; exact hirr v0 hxy
        simp only [h1', hx, hy, ↓reduceIte]
        have hdiff : h1 y = h1 v0 + 1 := by
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hx ▸ h1xy) with h | h
          · exfalso
            by_cases hyS : y ∈ S
            · have := hv0min y hyS; omega
            · have hy_eq : h2 y = h1 y := by
                rcases hstep02 y with h' | h'
                · exact h'
                · exfalso; exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩)
              rw [hx] at h2xy
              rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2xy with h' | h' <;> omega
          · omega
        rw [hdiff]; norm_num
      · by_cases hy : y = v0
        · simp only [h1', hx, hy, ↓reduceIte]
          have hdiff : h1 x = h1 v0 + 1 := by
            rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hy ▸ h1xy) with h | h
            · omega
            · exfalso
              by_cases hxS : x ∈ S
              · have := hv0min x hxS; omega
              · have hx_eq : h2 x = h1 x := by
                  rcases hstep02 x with h' | h'
                  · exact h'
                  · exfalso; exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩)
                rw [hy] at h2xy
                rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2xy with h' | h' <;> omega
          rw [hdiff]; norm_num
        · simp only [h1', hx, hy, ↓reduceIte]; exact h1xy
    have hsum' : (∑ x : α, (h2 x - h1' x).natAbs / 2) = d := by
      have hsplit : ∑ x : α, (h2 x - h1 x).natAbs / 2 =
          (h2 v0 - h1 v0).natAbs / 2 + ∑ x ∈ Finset.univ.erase v0, (h2 x - h1 x).natAbs / 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)).symm
      have hsplit' : ∑ x : α, (h2 x - h1' x).natAbs / 2 =
          (h2 v0 - h1' v0).natAbs / 2 + ∑ x ∈ Finset.univ.erase v0, (h2 x - h1' x).natAbs / 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)).symm
      have herase : ∑ x ∈ Finset.univ.erase v0, (h2 x - h1' x).natAbs / 2 =
          ∑ x ∈ Finset.univ.erase v0, (h2 x - h1 x).natAbs / 2 := by
        apply Finset.sum_congr rfl; intro x hx
        have hne_x : x ≠ v0 := (Finset.mem_erase.mp hx).1; simp [h1', hne_x]
      have hv0drop : (h2 v0 - h1 v0).natAbs / 2 = (h2 v0 - h1' v0).natAbs / 2 + 1 := by
        simp only [h1', ↓reduceIte]; omega
      omega
    by_cases hv0p : v0 = p0
    · have hall_eq : h1' = h2 := by
        funext x
        by_cases hx : x = p0
        · subst hx; simp [h1', hv0p, hp0]
        · have hxne : x ≠ v0 := by rwa [hv0p]
          simp only [h1', hxne, ↓reduceIte]
          rcases hstep02 x with h | h
          · exact h.symm
          · exfalso
            have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
            have hmin := hv0min x hxS
            rw [hv0p] at hmin
            have hmax := hp0max x h hx
            omega
      have hd0 : d = 0 := by
        rw [← hsum', hall_eq]; simp
      subst hd0
      let L : ℕ → α → ℤ := fun s => match s with | 0 => h1 | _ + 1 => h2
      refine ⟨L, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro s hs x y hxy; cases s with
        | zero => exact hadj1 x y hxy
        | succ _ => exact hadj2 x y hxy
      · intro s hs x hfix; cases s with
        | zero => rfl
        | succ _ => exact hfix.symm
      · intro s hs; have hs0 : s = 0 := (by omega); subst hs0; rfl
      · intro s hs; have hs0 : s = 0 := (by omega); subst hs0
        refine ⟨p0, ?_, ?_⟩
        · dsimp only [L]; exact hp0
        · intro w hw
          dsimp only [L]
          have : h1' w = h2 w := congrFun hall_eq w
          have hne_w : w ≠ v0 := by rwa [hv0p]
          simp only [h1', hne_w, ↓reduceIte] at this
          exact this.symm
    · have hp0' : h2 p0 = h1' p0 + 2 := by
        have hne : p0 ≠ v0 := Ne.symm hv0p
        simp only [h1', hne, ↓reduceIte]; exact hp0
      have hp0max' : ∀ x, h2 x = h1' x + 2 → x ≠ p0 → h1' x < h1' p0 := by
        intro x hx2 hxp
        have hne_x : x ≠ v0 := by
          intro he; subst he; simp only [h1', ↓reduceIte] at hx2; omega
        have hne_p : p0 ≠ v0 := Ne.symm hv0p
        simp only [h1', hne_x, hne_p, ↓reduceIte] at hx2 ⊢
        exact hp0max x hx2 hxp
      obtain ⟨L', hL'0, hL'd, hL'adj, hL'fix, hL'p0, hL'step⟩ := ih h1' hadj1' hstep02' hp0' hp0max' hsum'
      let L : ℕ → α → ℤ := fun s => match s with | 0 => h1 | s' + 1 => L' s'
      refine ⟨L, rfl, hL'd, ?_, ?_, ?_, ?_⟩
      · intro s hs x y hxy; cases s with
        | zero => exact hadj1 x y hxy
        | succ s' => exact hL'adj s' (Nat.le_of_succ_le_succ hs) x y hxy
      · intro s hs x hfix; cases s with
        | zero => rfl
        | succ s' =>
          have hne_x : x ≠ v0 := by intro he; subst he; omega
          have hx1' : h1' x = h1 x := by simp [h1', hne_x]
          exact (hL'fix s' (Nat.le_of_succ_le_succ hs) x (hx1'.trans hfix)).trans hx1'
      · intro s hs; cases s with
        | zero => rfl
        | succ s' =>
          have hne_p : p0 ≠ v0 := Ne.symm hv0p
          have hp1' : h1' p0 = h1 p0 := by simp [h1', hne_p]
          exact (hL'p0 s' (Nat.lt_of_succ_lt_succ hs)).trans hp1'
      · intro s hs; cases s with
        | zero =>
          refine ⟨v0, ?_, ?_⟩
          · dsimp only [L]; rw [hL'0]; simp [h1']
          · intro w hw; dsimp only [L]; rw [hL'0]; simp [h1', hw]
        | succ s' => exact hL'step s' (Nat.lt_of_succ_lt_succ hs)

def ValidTrace {n m k : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n)
    (E : SimpleGraph (Sum (Fin (k + 1)) (Fin m)))
    (t : ℕ) (f : ℕ → Sum (Fin n) (Fin m) → Fin 3) : Prop :=
  let port : Sum (Fin (k + 1)) (Fin m) → Sum (Fin n) (Fin m) :=
    Sum.elim (fun i => Sum.inl (p i)) Sum.inr
  (∀ s ≤ t, (∀ v w, G.Adj v w → f s (.inl v) ≠ f s (.inl w)) ∧
    ∀ i j, E.Adj i j → f s (port i) ≠ f s (port j)) ∧
  ∀ s < t, ∃ v, f s v ≠ f (s + 1) v ∧ ∀ w, w ≠ v → f s w = f (s + 1) w

lemma validTrace_append {n m k : ℕ} {G : SimpleGraph (Fin n)} {p : Fin (k + 1) → Fin n}
    {E : SimpleGraph (Sum (Fin (k + 1)) (Fin m))}
    {t1 t2 : ℕ} {f1 f2 : ℕ → Sum (Fin n) (Fin m) → Fin 3}
    (h1 : ValidTrace G p E t1 f1) (h2 : ValidTrace G p E t2 f2) (hjoin : f1 t1 = f2 0) :
    let f : ℕ → Sum (Fin n) (Fin m) → Fin 3 := fun s => if s ≤ t1 then f1 s else f2 (s - t1)
    ValidTrace G p E (t1 + t2) f ∧ f 0 = f1 0 ∧ f (t1 + t2) = f2 t2 := by
  intro f
  have hf0 : f 0 = f1 0 := by simp [f]
  have hft : f (t1 + t2) = f2 t2 := by
    by_cases ht2 : t2 = 0
    · subst ht2; simp [f, hjoin]
    · have hgt : ¬ (t1 + t2 ≤ t1) := by omega
      simp [f, hgt]
  refine ⟨⟨?_, ?_⟩, hf0, hft⟩
  · intro s hs
    by_cases hle : s ≤ t1
    · simpa [f, hle] using h1.1 s hle
    · have hsub : s - t1 ≤ t2 := by omega
      simpa [f, hle] using h2.1 (s - t1) hsub
  · intro s hs
    by_cases hlt : s < t1
    · have hle1 : s ≤ t1 := by omega
      have hle2 : s + 1 ≤ t1 := by omega
      simpa [f, hle1, hle2] using h1.2 s hlt
    · by_cases heq : s = t1
      · subst heq
        have hgt : ¬ (s + 1 ≤ s) := by omega
        have hstep := h2.2 0 (by omega)
        simpa [f, hgt, hjoin] using hstep
      · have hgt1 : ¬ (s ≤ t1) := by omega
        have hgt2 : ¬ (s + 1 ≤ t1) := by omega
        have hsub : s - t1 < t2 := by omega
        have hsub1 : s + 1 - t1 = s - t1 + 1 := by omega
        have hstep := h2.2 (s - t1) hsub
        simpa [f, hgt1, hgt2, hsub1] using hstep

lemma pcx629_forward (k n1 n2 : ℕ) (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2))
    (p1 : Fin (k + 1) → Fin n1) (p2 : Fin (k + 1) → Fin n2)
    (H1 : Fin n1 → ℤ) (H2 : Fin n2 → ℤ)
    (hc1 : G1.Connected) (hc2 : G2.Connected)
    (hH1 : ∀ v w, G1.Adj v w → |H1 v - H1 w| = 1)
    (hH2 : ∀ v w, G2.Adj v w → |H2 v - H2 w| = 1)
    (hcol : ∀ i, col (H1 (p1 i)) = col (H2 (p2 i)))
    (hhist : ∀ up (z : Fin (k + 1) → ℕ), hist n1 k G1 p1 H1 up z = hist n2 k G2 p2 H2 up z) :
    ∀ m (E : SimpleGraph (Sum (Fin (k + 1)) (Fin m))) start goal B,
      testProp n1 k G1 p1 H1 m E start goal B → testProp n2 k G2 p2 H2 m E start goal B := by
  let P := Fin (k + 1)
  have hport_a : ∀ up (i j : P), slack n1 k G1 p1 H1 up i (p1 j) = slack n2 k G2 p2 H2 up i (p2 j) :=
    port_slack_eq_of_hist_eq k n1 n2 G1 G2 p1 p2 H1 H2 hc1 hc2 hH1 hH2 hhist
  intro m E start goal B htest1
  rcases htest1 with ⟨t, htB, f1, hf1_0, hsg1, hgood1, hstep1⟩
  let port1 : Sum P (Fin m) → Sum (Fin n1) (Fin m) := Sum.elim (fun i => Sum.inl (p1 i)) Sum.inr
  let port2 : Sum P (Fin m) → Sum (Fin n2) (Fin m) := Sum.elim (fun i => Sum.inl (p2 i)) Sum.inr
  let C0_1 : Sum (Fin n1) (Fin m) → ℤ := fun x => match x with
    | .inl v => H1 v
    | .inr j => ((f1 0 (.inr j)).val : ℤ)
  let C0_2 : Sum (Fin n2) (Fin m) → ℤ := fun x => match x with
    | .inl v => H2 v
    | .inr j => ((start (.inr j)).val : ℤ)
  have hC0_1_col : ∀ x, col (C0_1 x) = f1 0 x := by
    intro x; cases x with
    | inl v => exact (hf1_0 v).symm
    | inr j =>
      apply Fin.ext; rw [col_val]
      have hj := (f1 0 (.inr j)).isLt
      dsimp only [C0_1]; omega
  have hC0_2_col : ∀ a, col (C0_2 (port2 a)) = start a := by
    intro a; cases a with
    | inl i =>
      change col (H2 (p2 i)) = start (.inl i)
      rw [← hcol i, ← hf1_0 (p1 i)]
      exact (hsg1 (.inl i)).1
    | inr j =>
      apply Fin.ext; rw [col_val]
      have hj := (start (.inr j)).isLt
      dsimp only [C0_2, port2, Sum.elim]; omega
  have hcol_port_eq : ∀ a, col (C0_1 (port1 a)) = start a := by
    intro a; rw [hC0_1_col]; exact (hsg1 a).1
  have hlift_all : ∀ s ≤ t,
      ∃ Δ : ℕ → Sum (Fin n1) (Fin m) → ℤ,
        (∀ x, Δ 0 x = 0) ∧
        (∀ r ≤ s, ∀ x, f1 r x = col (C0_1 x + 2 * Δ r x)) ∧
        (∀ r < s, ∃ v0, |Δ (r + 1) v0 - Δ r v0| = 1 ∧ ∀ w, w ≠ v0 → Δ (r + 1) w = Δ r w) ∧
        (∀ r ≤ s, (∀ v w, G1.Adj v w → edgeOk (f1 0 (.inl v)) (f1 0 (.inl w)) (Δ r (.inl v)) (Δ r (.inl w))) ∧
          (∀ a b, E.Adj a b → edgeOk (start a) (start b) (Δ r (port1 a)) (Δ r (port1 b)))) ∧
        (∑ x : Sum (Fin n1) (Fin m), (Δ s x).natAbs) ≤ s := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun _ _ => 0, fun _ => rfl, ?_, fun r hr => by omega, ?_, by simp⟩
      · intro r hr x; have hr0 : r = 0 := (by omega); subst hr0; simp [hC0_1_col]
      · intro r hr; have hr0 : r = 0 := (by omega); subst hr0
        constructor
        · intro v w hvw; exact edgeOk_zero _ _ ((hgood1 0 (Nat.zero_le t)).1 v w hvw)
        · intro a b hab
          have hne := (hgood1 0 (Nat.zero_le t)).2 a b hab
          rw [(hsg1 a).1, (hsg1 b).1] at hne
          exact edgeOk_zero _ _ hne
    | succ s ih =>
      intro hs
      obtain ⟨Δ, hΔ0, hΔcol, hΔstep, hΔok, hΔsum⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨v0, hv0ne, hv0eq⟩ := hstep1 s (Nat.lt_of_succ_le hs)
      have hne_c : f1 (s + 1) v0 ≠ col (C0_1 v0 + 2 * Δ s v0) := by
        rw [← hΔcol s le_rfl v0]; exact hv0ne.symm
      obtain ⟨δ2, hδ2, hcolδ⟩ := exists_step_two (C0_1 v0 + 2 * Δ s v0) (f1 (s + 1) v0) hne_c
      let δ : ℤ := if δ2 = 2 then 1 else -1
      have hδ_val : δ2 = 2 * δ := by rcases hδ2 with rfl | rfl <;> rfl
      have hδ_abs : |δ| = 1 := by rcases hδ2 with rfl | rfl <;> decide
      let Δ' : ℕ → Sum (Fin n1) (Fin m) → ℤ := fun r x =>
        if r ≤ s then Δ r x else if x = v0 then Δ s x + δ else Δ s x
      have hΔ'_s1 : ∀ x, Δ' (s + 1) x = if x = v0 then Δ s x + δ else Δ s x := by
        intro x; have hgt : ¬ (s + 1 ≤ s) := (by omega); simp [Δ', hgt]
      have hΔ'_col : ∀ r ≤ s + 1, ∀ x, f1 r x = col (C0_1 x + 2 * Δ' r x) := by
        intro r hr x
        by_cases hle : r ≤ s
        · simp only [Δ', hle, ↓reduceIte]; exact hΔcol r hle x
        · have hr1 : r = s + 1 := (by omega); subst hr1
          rw [hΔ'_s1]
          by_cases hx : x = v0
          · subst hx; simp only [↓reduceIte]
            have : C0_1 x + 2 * (Δ s x + δ) = C0_1 x + 2 * Δ s x + δ2 := by rw [hδ_val]; ring
            rw [this, hcolδ]
          · simp only [hx, ↓reduceIte]; rw [← hv0eq x hx, hΔcol s le_rfl x]
      refine ⟨Δ', fun x => by simp [Δ', hΔ0 x], hΔ'_col, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hlt : r < s
        · have h1 : r ≤ s := by omega
          have h2 : r + 1 ≤ s := by omega
          obtain ⟨u, hu1, hu2⟩ := hΔstep r hlt
          exact ⟨u, by simpa [Δ', h1, h2] using hu1, fun w hw => by simpa [Δ', h1, h2] using hu2 w hw⟩
        · have hrs : r = s := (by omega); subst hrs
          refine ⟨v0, ?_, ?_⟩
          · rw [hΔ'_s1]; simp [Δ', hδ_abs]
          · intro w hw; rw [hΔ'_s1]; simp [Δ', hw]
      · intro r hr
        by_cases hle : r ≤ s
        · simpa [Δ', hle] using hΔok r hle
        · have hr1 : r = s + 1 := (by omega); subst hr1
          constructor
          · intro v w hvw
            have hprev := (hΔok s le_rfl).1 v w hvw
            rw [← hC0_1_col (.inl v), ← hC0_1_col (.inl w)] at hprev ⊢
            have hne := (hgood1 (s + 1) hs).1 v w hvw
            rw [hΔ'_col (s + 1) le_rfl (.inl v), hΔ'_col (s + 1) le_rfl (.inl w)] at hne
            apply edgeOk_step _ _ _ _ _ _ hprev _ hne
            have hne_vw : (Sum.inl v : Sum (Fin n1) (Fin m)) ≠ Sum.inl w := fun h => hvw.ne (Sum.inl.inj h)
            by_cases h1 : Sum.inl v = v0
            · have h2 : Sum.inl w ≠ v0 := by rw [← h1]; exact hne_vw.symm
              have hbv : |Δ' (s + 1) (.inl v) - Δ s (.inl v)| ≤ 1 := by rw [hΔ'_s1, if_pos h1]; simpa using le_of_eq hδ_abs
              have hbw : |Δ' (s + 1) (.inl w) - Δ s (.inl w)| ≤ 0 := by rw [hΔ'_s1, if_neg h2]; simp
              omega
            · by_cases h2 : Sum.inl w = v0
              · have hbv : |Δ' (s + 1) (.inl v) - Δ s (.inl v)| ≤ 0 := by rw [hΔ'_s1, if_neg h1]; simp
                have hbw : |Δ' (s + 1) (.inl w) - Δ s (.inl w)| ≤ 1 := by rw [hΔ'_s1, if_pos h2]; simpa using le_of_eq hδ_abs
                omega
              · have hbv : |Δ' (s + 1) (.inl v) - Δ s (.inl v)| ≤ 0 := by rw [hΔ'_s1, if_neg h1]; simp
                have hbw : |Δ' (s + 1) (.inl w) - Δ s (.inl w)| ≤ 0 := by rw [hΔ'_s1, if_neg h2]; simp
                omega
          · intro a b hab
            have hprev := (hΔok s le_rfl).2 a b hab
            rw [← hcol_port_eq a, ← hcol_port_eq b] at hprev ⊢
            have hne := (hgood1 (s + 1) hs).2 a b hab
            rw [hΔ'_col (s + 1) le_rfl (port1 a), hΔ'_col (s + 1) le_rfl (port1 b)] at hne
            apply edgeOk_step _ _ _ _ _ _ hprev _ hne
            have hne_ab : port1 a ≠ port1 b := by
              intro heq
              have hf := (hgood1 0 (Nat.zero_le t)).2 a b hab
              dsimp only [port1] at heq
              rw [heq] at hf; exact hf rfl
            by_cases h1 : port1 a = v0
            · have h2 : port1 b ≠ v0 := by rw [← h1]; exact hne_ab.symm
              have hba : |Δ' (s + 1) (port1 a) - Δ s (port1 a)| ≤ 1 := by rw [hΔ'_s1, if_pos h1]; simpa using le_of_eq hδ_abs
              have hbb : |Δ' (s + 1) (port1 b) - Δ s (port1 b)| ≤ 0 := by rw [hΔ'_s1, if_neg h2]; simp
              omega
            · by_cases h2 : port1 b = v0
              · have hba : |Δ' (s + 1) (port1 a) - Δ s (port1 a)| ≤ 0 := by rw [hΔ'_s1, if_neg h1]; simp
                have hbb : |Δ' (s + 1) (port1 b) - Δ s (port1 b)| ≤ 1 := by rw [hΔ'_s1, if_pos h2]; simpa using le_of_eq hδ_abs
                omega
              · have hba : |Δ' (s + 1) (port1 a) - Δ s (port1 a)| ≤ 0 := by rw [hΔ'_s1, if_neg h1]; simp
                have hbb : |Δ' (s + 1) (port1 b) - Δ s (port1 b)| ≤ 0 := by rw [hΔ'_s1, if_neg h2]; simp
                omega
      · have hsplit1 := (Finset.add_sum_erase Finset.univ (fun x : Sum (Fin n1) (Fin m) => (Δ' (s + 1) x).natAbs) (Finset.mem_univ v0)).symm
        have hsplit2 := (Finset.add_sum_erase Finset.univ (fun x : Sum (Fin n1) (Fin m) => (Δ s x).natAbs) (Finset.mem_univ v0)).symm
        have herase : ∑ x ∈ Finset.univ.erase v0, (Δ' (s + 1) x).natAbs =
            ∑ x ∈ Finset.univ.erase v0, (Δ s x).natAbs := by
          apply Finset.sum_congr rfl; intro x hx
          have hne_x : x ≠ v0 := (Finset.mem_erase.mp hx).1
          rw [hΔ'_s1]; simp [hne_x]
        have hv0inc : (Δ' (s + 1) v0).natAbs ≤ (Δ s v0).natAbs + 1 := by
          rw [hΔ'_s1]; simp only [↓reduceIte]; rcases hδ2 with rfl | rfl <;> (dsimp only [δ]; omega)
        omega
  obtain ⟨Δ1, hΔ1_0, hΔ1_col, hΔ1_step, hΔ1_ok, hΔ1_sum⟩ := hlift_all t le_rfl
  let Mfull : ℕ → Sum (Fin n1) (Fin m) → ℤ := Nat.rec (fun _ => 0)
    (fun s prev x => min (max (Δ1 t x) 0) (max (prev x) (Δ1 (s + 1) x)))
  let mfull : ℕ → Sum (Fin n1) (Fin m) → ℤ := Nat.rec (fun _ => 0)
    (fun s prev x => max (min (Δ1 t x) 0) (min (prev x) (Δ1 (s + 1) x)))
  have hMfull_0 : ∀ x, Mfull 0 x = 0 := fun _ => rfl
  have hmfull_0 : ∀ x, mfull 0 x = 0 := fun _ => rfl
  have hMfull_succ : ∀ s x, Mfull (s + 1) x = min (max (Δ1 t x) 0) (max (Mfull s x) (Δ1 (s + 1) x)) := fun _ _ => rfl
  have hmfull_succ : ∀ s x, mfull (s + 1) x = max (min (Δ1 t x) 0) (min (mfull s x) (Δ1 (s + 1) x)) := fun _ _ => rfl
  have hMfull_inv : ∀ s x, 0 ≤ Mfull s x ∧ Mfull s x ≤ max (Δ1 t x) 0 ∧ min (max (Δ1 t x) 0) (Δ1 s x) ≤ Mfull s x := by
    intro s; induction s with
    | zero => intro x; rw [hMfull_0, hΔ1_0 x]; omega
    | succ s ih =>
      intro x; rcases ih x with ⟨h1, h2, _⟩; rw [hMfull_succ]; omega
  have hmfull_inv : ∀ s x, min (Δ1 t x) 0 ≤ mfull s x ∧ mfull s x ≤ 0 ∧ mfull s x ≤ max (min (Δ1 t x) 0) (Δ1 s x) := by
    intro s; induction s with
    | zero => intro x; rw [hmfull_0, hΔ1_0 x]; omega
    | succ s ih =>
      intro x; rcases ih x with ⟨h1, h2, _⟩; rw [hmfull_succ]; omega
  have hMfull_t : ∀ x, Mfull t x = max (Δ1 t x) 0 := by
    intro x; rcases hMfull_inv t x with ⟨_, hle, hge⟩; omega
  have hmfull_t : ∀ x, mfull t x = min (Δ1 t x) 0 := by
    intro x; rcases hmfull_inv t x with ⟨hge, _, hle⟩; omega
  have hMfull_mono : ∀ s x, Mfull s x ≤ Mfull (s + 1) x := by
    intro s x; rcases hMfull_inv s x with ⟨_, hle, _⟩; rw [hMfull_succ]; omega
  have hmfull_mono : ∀ s x, mfull (s + 1) x ≤ mfull s x := by
    intro s x; rcases hmfull_inv s x with ⟨hge, _, _⟩; rw [hmfull_succ]; omega
  have hMfull_step : ∀ s < t, ∃ v0,
      (Mfull (s + 1) v0 = Mfull s v0 ∨ Mfull (s + 1) v0 = Mfull s v0 + 1) ∧
      ∀ w, w ≠ v0 → Mfull (s + 1) w = Mfull s w := by
    intro s hs
    obtain ⟨v0, hv0abs, hv0eq⟩ := hΔ1_step s hs
    refine ⟨v0, ?_, ?_⟩
    · rcases hMfull_inv s v0 with ⟨h1, h2, h3⟩
      rw [hMfull_succ]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hv0abs with h | h <;> omega
    · intro w hw
      rcases hMfull_inv s w with ⟨h1, h2, h3⟩
      rw [hMfull_succ, hv0eq w hw]; omega
  have hmfull_step : ∀ s < t, ∃ v0,
      (mfull (s + 1) v0 = mfull s v0 ∨ mfull (s + 1) v0 = mfull s v0 - 1) ∧
      ∀ w, w ≠ v0 → mfull (s + 1) w = mfull s w := by
    intro s hs
    obtain ⟨v0, hv0abs, hv0eq⟩ := hΔ1_step s hs
    refine ⟨v0, ?_, ?_⟩
    · rcases hmfull_inv s v0 with ⟨h1, h2, h3⟩
      rw [hmfull_succ]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hv0abs with h | h <;> omega
    · intro w hw
      rcases hmfull_inv s w with ⟨h1, h2, h3⟩
      rw [hmfull_succ, hv0eq w hw]; omega
  have hMfull_ok : ∀ s ≤ t,
      (∀ v w, G1.Adj v w → edgeOk (f1 0 (.inl v)) (f1 0 (.inl w)) (Mfull s (.inl v)) (Mfull s (.inl w))) ∧
      (∀ a b, E.Adj a b → edgeOk (start a) (start b) (Mfull s (port1 a)) (Mfull s (port1 b))) := by
    intro s; induction s with
    | zero =>
      intro _; constructor
      · intro v w hvw; exact edgeOk_zero _ _ ((hgood1 0 (Nat.zero_le t)).1 v w hvw)
      · intro a b hab
        have hne := (hgood1 0 (Nat.zero_le t)).2 a b hab
        rw [(hsg1 a).1, (hsg1 b).1] at hne; exact edgeOk_zero _ _ hne
    | succ s ih =>
      intro hs
      have hprev := ih (Nat.le_of_succ_le hs)
      have hcur := hΔ1_ok (s + 1) hs
      have ht_ok := hΔ1_ok t le_rfl
      constructor
      · intro v w hvw
        have hz := edgeOk_zero _ _ ((hgood1 0 (Nat.zero_le t)).1 v w hvw)
        have hpos := edgeOk_max_both _ _ _ _ _ _ (ht_ok.1 v w hvw) hz
        have hmx := edgeOk_max_both _ _ _ _ _ _ (hprev.1 v w hvw) (hcur.1 v w hvw)
        exact edgeOk_min_both _ _ _ _ _ _ hpos hmx
      · intro a b hab
        have hne := (hgood1 0 (Nat.zero_le t)).2 a b hab
        rw [(hsg1 a).1, (hsg1 b).1] at hne
        have hz := edgeOk_zero _ _ hne
        have hpos := edgeOk_max_both _ _ _ _ _ _ (ht_ok.2 a b hab) hz
        have hmx := edgeOk_max_both _ _ _ _ _ _ (hprev.2 a b hab) (hcur.2 a b hab)
        exact edgeOk_min_both _ _ _ _ _ _ hpos hmx
  have hmfull_ok : ∀ s ≤ t,
      (∀ v w, G1.Adj v w → edgeOk (f1 0 (.inl v)) (f1 0 (.inl w)) (mfull s (.inl v)) (mfull s (.inl w))) ∧
      (∀ a b, E.Adj a b → edgeOk (start a) (start b) (mfull s (port1 a)) (mfull s (port1 b))) := by
    intro s; induction s with
    | zero =>
      intro _; constructor
      · intro v w hvw; exact edgeOk_zero _ _ ((hgood1 0 (Nat.zero_le t)).1 v w hvw)
      · intro a b hab
        have hne := (hgood1 0 (Nat.zero_le t)).2 a b hab
        rw [(hsg1 a).1, (hsg1 b).1] at hne; exact edgeOk_zero _ _ hne
    | succ s ih =>
      intro hs
      have hprev := ih (Nat.le_of_succ_le hs)
      have hcur := hΔ1_ok (s + 1) hs
      have ht_ok := hΔ1_ok t le_rfl
      constructor
      · intro v w hvw
        have hz := edgeOk_zero _ _ ((hgood1 0 (Nat.zero_le t)).1 v w hvw)
        have hneg := edgeOk_min_both _ _ _ _ _ _ (ht_ok.1 v w hvw) hz
        have hmn := edgeOk_min_both _ _ _ _ _ _ (hprev.1 v w hvw) (hcur.1 v w hvw)
        exact edgeOk_max_both _ _ _ _ _ _ hneg hmn
      · intro a b hab
        have hne := (hgood1 0 (Nat.zero_le t)).2 a b hab
        rw [(hsg1 a).1, (hsg1 b).1] at hne
        have hz := edgeOk_zero _ _ hne
        have hneg := edgeOk_min_both _ _ _ _ _ _ (ht_ok.2 a b hab) hz
        have hmn := edgeOk_min_both _ _ _ _ _ _ (hprev.2 a b hab) (hcur.2 a b hab)
        exact edgeOk_max_both _ _ _ _ _ _ hneg hmn
  let M_E : ℕ → Sum P (Fin m) → ℤ := fun s a => Mfull s (port1 a)
  let m_E : ℕ → Sum P (Fin m) → ℤ := fun s a => mfull s (port1 a)
  let K_E : ℕ → Sum P (Fin m) → ℤ := fun s a => max (Δ1 t (port1 a)) 0 + m_E s a
  have hK_E_ok : ∀ s ≤ t, ∀ a b, E.Adj a b → edgeOk (start a) (start b) (K_E s a) (K_E s b) := by
    intro s hs a b hab
    exact edgeOk_pos_add_neg (start a) (start b) _ _ _ _
      ((hΔ1_ok t le_rfl).2 a b hab) ((hmfull_ok s hs).2 a b hab)
      (hmfull_inv s (port1 a)).1 (hmfull_inv s (port1 a)).2.1
      (hmfull_inv s (port1 b)).1 (hmfull_inv s (port1 b)).2.1
  have hdiff_Δt : ∀ u v : Fin n1,
      |(H1 u + 2 * Δ1 t (.inl u)) - (H1 v + 2 * Δ1 t (.inl v))| ≤ (G1.dist u v : ℤ) := by
    intro u v
    have hadj : ∀ x y, G1.Adj x y → |(H1 x + 2 * Δ1 t (.inl x)) - (H1 y + 2 * Δ1 t (.inl y))| = 1 := by
      intro x y hxy
      have hok := (hΔ1_ok t le_rfl).1 x y hxy
      rw [hf1_0 x, hf1_0 y] at hok
      exact (edgeOk_abs_one_iff (H1 x) (H1 y) _ _ (hH1 x y hxy)).mp hok
    exact (dist_height_bound hc1 hadj u v).1
  have hdiff_M : ∀ s ≤ t, ∀ i j : P, M_E s (.inl i) - M_E s (.inl j) ≤ (slack n2 k G2 p2 H2 true i (p2 j) : ℤ) := by
    intro s hs i j
    have hadj : ∀ x y, G1.Adj x y → |(H1 x + 2 * Mfull s (.inl x)) - (H1 y + 2 * Mfull s (.inl y))| = 1 := by
      intro x y hxy
      have hok := (hMfull_ok s hs).1 x y hxy
      rw [hf1_0 x, hf1_0 y] at hok
      exact (edgeOk_abs_one_iff (H1 x) (H1 y) _ _ (hH1 x y hxy)).mp hok
    have hd := (dist_height_bound hc1 hadj (p1 i) (p1 j)).1
    rw [abs_le] at hd
    have ha := two_slack_up hc1 hH1 p1 i (p1 j)
    rw [hport_a true i j] at ha
    dsimp only [M_E, port1, Sum.elim]; omega
  have hdiff_m : ∀ s ≤ t, ∀ i j : P, (-m_E s (.inl i)) - (-m_E s (.inl j)) ≤ (slack n2 k G2 p2 H2 false i (p2 j) : ℤ) := by
    intro s hs i j
    have hadj : ∀ x y, G1.Adj x y → |(H1 x + 2 * mfull s (.inl x)) - (H1 y + 2 * mfull s (.inl y))| = 1 := by
      intro x y hxy
      have hok := (hmfull_ok s hs).1 x y hxy
      rw [hf1_0 x, hf1_0 y] at hok
      exact (edgeOk_abs_one_iff (H1 x) (H1 y) _ _ (hH1 x y hxy)).mp hok
    have hd := (dist_height_bound hc1 hadj (p1 i) (p1 j)).1
    rw [abs_le] at hd
    have ha := two_slack_dn hc1 hH1 p1 i (p1 j)
    rw [hport_a false i j] at ha
    dsimp only [m_E, port1, Sum.elim]; omega
  let M2_nat : ℕ → Fin n2 → ℕ := fun s v =>
    (Finset.univ : Finset P).sup (fun i => (M_E s (.inl i)).toNat - slack n2 k G2 p2 H2 true i v)
  let N2_mag : ℕ → Fin n2 → ℕ := fun s v =>
    (Finset.univ : Finset P).sup (fun i => (-m_E s (.inl i)).toNat - slack n2 k G2 p2 H2 false i v)
  let K2 : ℕ → Fin n2 → ℤ := fun s v => (M2_nat t v : ℤ) - (N2_mag s v : ℤ)
  have hM2_0 : ∀ v, M2_nat 0 v = 0 := by
    intro v; apply Nat.eq_zero_of_le_zero; rw [Finset.sup_le_iff]; intro i _
    have : M_E 0 (.inl i) = 0 := rfl; simp [this]
  have hN2_0 : ∀ v, N2_mag 0 v = 0 := by
    intro v; apply Nat.eq_zero_of_le_zero; rw [Finset.sup_le_iff]; intro i _
    have : m_E 0 (.inl i) = 0 := rfl; simp [this]
  have hM2_mono : ∀ s v, M2_nat s v ≤ M2_nat (s + 1) v := by
    intro s v; dsimp only [M2_nat]; rw [Finset.sup_le_iff]; intro i _
    have hm := hMfull_mono s (port1 (.inl i))
    have hle := Finset.le_sup (f := fun j => (M_E (s + 1) (.inl j)).toNat - slack n2 k G2 p2 H2 true j v) (Finset.mem_univ i)
    dsimp only [M_E] at *; omega
  have hN2_mono : ∀ s v, N2_mag s v ≤ N2_mag (s + 1) v := by
    intro s v; dsimp only [N2_mag]; rw [Finset.sup_le_iff]; intro i _
    have hm := hmfull_mono s (port1 (.inl i))
    have hle := Finset.le_sup (f := fun j => (-m_E (s + 1) (.inl j)).toNat - slack n2 k G2 p2 H2 false j v) (Finset.mem_univ i)
    dsimp only [m_E] at *; omega
  have hM2_port : ∀ s ≤ t, ∀ j : P, (M2_nat s (p2 j) : ℤ) = M_E s (.inl j) := by
    intro s hs j
    have hnn := (hMfull_inv s (port1 (.inl j))).1
    have hnat : M2_nat s (p2 j) = (M_E s (.inl j)).toNat := by
      apply le_antisymm
      · dsimp only [M2_nat]; rw [Finset.sup_le_iff]; intro i _
        have hd := hdiff_M s hs i j
        have hnn_i := (hMfull_inv s (port1 (.inl i))).1
        dsimp only [M_E] at *; omega
      · have hle := Finset.le_sup (f := fun i => (M_E s (.inl i)).toNat - slack n2 k G2 p2 H2 true i (p2 j)) (Finset.mem_univ j)
        rw [slack_self_zero hc2 hH2 p2 true j, Nat.sub_zero] at hle; exact hle
    rw [hnat]; dsimp only [M_E] at *; omega
  have hN2_port : ∀ s ≤ t, ∀ j : P, -(N2_mag s (p2 j) : ℤ) = m_E s (.inl j) := by
    intro s hs j
    have hnp := (hmfull_inv s (port1 (.inl j))).2.1
    have hnat : N2_mag s (p2 j) = (-m_E s (.inl j)).toNat := by
      apply le_antisymm
      · dsimp only [N2_mag]; rw [Finset.sup_le_iff]; intro i _
        have hd := hdiff_m s hs i j
        have hnp_i := (hmfull_inv s (port1 (.inl i))).2.1
        dsimp only [m_E] at *; omega
      · have hle := Finset.le_sup (f := fun i => (-m_E s (.inl i)).toNat - slack n2 k G2 p2 H2 false i (p2 j)) (Finset.mem_univ j)
        rw [slack_self_zero hc2 hH2 p2 false j, Nat.sub_zero] at hle; exact hle
    rw [hnat]; dsimp only [m_E] at *; omega
  have hK2_port : ∀ s ≤ t, ∀ j : P, K2 s (p2 j) = K_E s (.inl j) := by
    intro s hs j; dsimp only [K2, K_E]
    rw [sub_eq_add_neg, hM2_port t le_rfl j, hN2_port s hs j]
    have hMt := hMfull_t (port1 (.inl j))
    dsimp only [M_E]; rw [hMt]
  have hortho : ∀ s ≤ t, ∀ u v : Fin n2, (u = v ∨ G2.Adj u v) → M2_nat t u > 0 → N2_mag s v = 0 := by
    intro s hs u v huv hMpos
    by_contra hNne
    have hNpos : 0 < N2_mag s v := Nat.pos_of_ne_zero hNne
    have hi_ex : ∃ i : P, slack n2 k G2 p2 H2 true i u < (M_E t (.inl i)).toNat := by
      by_contra hall
      have h0 : M2_nat t u = 0 := by
        apply Nat.eq_zero_of_le_zero; dsimp only [M2_nat]; rw [Finset.sup_le_iff]; intro i _
        have : ¬ (slack n2 k G2 p2 H2 true i u < (M_E t (.inl i)).toNat) := fun h => hall ⟨i, h⟩
        omega
      omega
    have hj_ex : ∃ j : P, slack n2 k G2 p2 H2 false j v < (-m_E s (.inl j)).toNat := by
      by_contra hall
      have h0 : N2_mag s v = 0 := by
        apply Nat.eq_zero_of_le_zero; dsimp only [N2_mag]; rw [Finset.sup_le_iff]; intro j _
        have : ¬ (slack n2 k G2 p2 H2 false j v < (-m_E s (.inl j)).toNat) := fun h => hall ⟨j, h⟩
        omega
      omega
    obtain ⟨i, hi⟩ := hi_ex
    obtain ⟨j, hj⟩ := hj_ex
    have hMt_i := hMfull_t (port1 (.inl i))
    have hm_j := (hmfull_inv s (port1 (.inl j))).1
    have hdt_i : (slack n2 k G2 p2 H2 true i u : ℤ) + 1 ≤ Δ1 t (.inl (p1 i)) := by
      dsimp only [M_E, port1, Sum.elim] at hi hMt_i; omega
    have hdt_j : (slack n2 k G2 p2 H2 false j v : ℤ) + 1 ≤ -Δ1 t (.inl (p1 j)) := by
      dsimp only [m_E, port1, Sum.elim] at hj hm_j; omega
    have hdt_ij : Δ1 t (.inl (p1 i)) - Δ1 t (.inl (p1 j)) ≤ (slack n2 k G2 p2 H2 true i (p2 j) : ℤ) := by
      have hd := hdiff_Δt (p1 i) (p1 j); rw [abs_le] at hd
      have ha := two_slack_up hc1 hH1 p1 i (p1 j)
      rw [hport_a true i j] at ha; omega
    have ha1 := two_slack_up hc2 hH2 p2 i u
    have ha2 := two_slack_dn hc2 hH2 p2 j v
    have ha3 := two_slack_up hc2 hH2 p2 i (p2 j)
    rcases huv with rfl | hadj
    · have htri := dist_tri_le hc2 (p2 i) u (p2 j)
      have hsym := dist_symm_eq hc2 u (p2 j)
      omega
    · have htri1 := dist_tri_le hc2 (p2 i) u (p2 j)
      have htri2 := dist_tri_le hc2 u v (p2 j)
      have huv_d : G2.dist u v ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      have hsym := dist_symm_eq hc2 v (p2 j)
      have hHuv := hH2 u v hadj; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hHuv
      rcases hHuv with h | h <;> omega
  have hK2_adj : ∀ s ≤ t, ∀ u v, G2.Adj u v → |(H2 u + 2 * K2 s u) - (H2 v + 2 * K2 s v)| = 1 := by
    intro s hs u v huv
    by_cases hu : M2_nat t u > 0
    · have hNu : N2_mag s u = 0 := hortho s hs u u (Or.inl rfl) hu
      have hNv : N2_mag s v = 0 := hortho s hs u v (Or.inr huv) hu
      dsimp only [K2]; rw [hNu, hNv]
      simpa using sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E t (.inl i)).toNat) u v huv
    · by_cases hv : M2_nat t v > 0
      · have hNv : N2_mag s v = 0 := hortho s hs v v (Or.inl rfl) hv
        have hNu : N2_mag s u = 0 := hortho s hs v u (Or.inr huv.symm) hv
        dsimp only [K2]; rw [hNu, hNv]
        simpa using sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E t (.inl i)).toNat) u v huv
      · have hMu : M2_nat t u = 0 := by omega
        have hMv : M2_nat t v = 0 := by omega
        dsimp only [K2]; rw [hMu, hMv]
        have h := sup_dn_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (-m_E s (.inl i)).toNat) u v huv
        simpa [N2_mag] using h
  let colM : ℕ → Sum (Fin n2) (Fin m) → Fin 3 := fun s x => match x with
    | .inl v => col (H2 v + 2 * (M2_nat s v : ℤ))
    | .inr j => col (C0_2 (.inr j) + 2 * M_E s (.inr j))
  let colK : ℕ → Sum (Fin n2) (Fin m) → Fin 3 := fun s x => match x with
    | .inl v => col (H2 v + 2 * K2 s v)
    | .inr j => col (C0_2 (.inr j) + 2 * K_E s (.inr j))
  have hcolM_port : ∀ s ≤ t, ∀ a, colM s (port2 a) = col (C0_2 (port2 a) + 2 * M_E s a) := by
    intro s hs a; cases a with
    | inl i => dsimp only [colM, port2, C0_2, Sum.elim]; rw [hM2_port s hs i]
    | inr j => rfl
  have hcolK_port : ∀ s ≤ t, ∀ a, colK s (port2 a) = col (C0_2 (port2 a) + 2 * K_E s a) := by
    intro s hs a; cases a with
    | inl i => dsimp only [colK, port2, C0_2, Sum.elim]; rw [hK2_port s hs i]
    | inr j => rfl
  have hcolM_E : ∀ s ≤ t, ∀ a b, E.Adj a b → colM s (port2 a) ≠ colM s (port2 b) := by
    intro s hs a b hab
    rw [hcolM_port s hs a, hcolM_port s hs b]
    have hok := (hMfull_ok s hs).2 a b hab
    rw [← hC0_2_col a, ← hC0_2_col b] at hok
    exact edgeOk_ne_col _ _ _ _ hok
  have hcolK_E : ∀ s ≤ t, ∀ a b, E.Adj a b → colK s (port2 a) ≠ colK s (port2 b) := by
    intro s hs a b hab
    rw [hcolK_port s hs a, hcolK_port s hs b]
    have hok := hK_E_ok s hs a b hab
    rw [← hC0_2_col a, ← hC0_2_col b] at hok
    exact edgeOk_ne_col _ _ _ _ hok
  have hphase1 : ∀ s ≤ t,
      let D := (∑ v : Fin n2, M2_nat s v) + (∑ j : Fin m, (M_E s (.inr j)).toNat)
      ∃ f : ℕ → Sum (Fin n2) (Fin m) → Fin 3,
        ValidTrace G2 p2 E D f ∧ f 0 = colM 0 ∧ f D = colM s := by
    intro s; induction s with
    | zero =>
      intro _
      have hD0 : (∑ v : Fin n2, M2_nat 0 v) + (∑ j : Fin m, (M_E 0 (.inr j)).toNat) = 0 := by
        simp [hM2_0, M_E, hMfull_0]
      rw [hD0]
      refine ⟨fun _ => colM 0, ⟨?_, fun r hr => by omega⟩, rfl, rfl⟩
      intro r hr; have hr0 : r = 0 := (by omega); subst hr0
      constructor
      · intro u v huv
        exact col_ne_of_abs_one _ _ (sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E 0 (.inl i)).toNat) u v huv)
      · exact hcolM_E 0 (Nat.zero_le t)
    | succ s ih =>
      intro hs
      have hst : s < t := Nat.lt_of_succ_le hs
      obtain ⟨fprev, hfprev_v, hfprev_0, hfprev_end⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨v0, hv0inc, hv0eq⟩ := hMfull_step s hst
      set Dprev := (∑ v : Fin n2, M2_nat s v) + (∑ j : Fin m, (M_E s (.inr j)).toNat)
      set Dstep := (∑ v : Fin n2, (M2_nat (s + 1) v - M2_nat s v)) +
                   (∑ j : Fin m, ((M_E (s + 1) (.inr j)).toNat - (M_E s (.inr j)).toNat))
      have hDadd : Dprev + Dstep = (∑ v : Fin n2, M2_nat (s + 1) v) + (∑ j : Fin m, (M_E (s + 1) (.inr j)).toNat) := by
        dsimp only [Dprev, Dstep]
        have h1 : (∑ v : Fin n2, M2_nat s v) + (∑ v : Fin n2, (M2_nat (s + 1) v - M2_nat s v)) =
            ∑ v : Fin n2, M2_nat (s + 1) v := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _
          have := hM2_mono s v; omega
        have h2 : (∑ j : Fin m, (M_E s (.inr j)).toNat) +
            (∑ j : Fin m, ((M_E (s + 1) (.inr j)).toNat - (M_E s (.inr j)).toNat)) =
            ∑ j : Fin m, (M_E (s + 1) (.inr j)).toNat := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
          have := hMfull_mono s (port1 (.inr j)); dsimp only [M_E]; omega
        omega
      have hseg : ∃ fseg : ℕ → Sum (Fin n2) (Fin m) → Fin 3,
          ValidTrace G2 p2 E Dstep fseg ∧ fseg 0 = colM s ∧ fseg Dstep = colM (s + 1) := by
        rcases eq_or_ne (Mfull (s + 1) v0) (Mfull s v0) with hsame | hsame
        · have hall_eq : ∀ x, Mfull (s + 1) x = Mfull s x := fun x =>
            if hx : x = v0 then hx ▸ hsame else hv0eq x hx
          have hM2_eq : ∀ v, M2_nat (s + 1) v = M2_nat s v := by
            intro v; dsimp only [M2_nat, M_E]; simp_rw [hall_eq]
          have hD0 : Dstep = 0 := by
            dsimp only [Dstep]; simp [hM2_eq, M_E, hall_eq]
          have hcol_eq : colM (s + 1) = colM s := by
            funext x; cases x with
            | inl v => simp [colM, hM2_eq]
            | inr j => simp [colM, M_E, hall_eq]
          rw [hD0, hcol_eq]
          refine ⟨fun _ => colM s, ⟨?_, fun r hr => by omega⟩, rfl, rfl⟩
          intro r hr; have hr0 : r = 0 := (by omega); subst hr0
          constructor
          · intro u v huv
            exact col_ne_of_abs_one _ _ (sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E s (.inl i)).toNat) u v huv)
          · exact hcolM_E s (Nat.le_of_succ_le hs)
        · have hv0_p1 : Mfull (s + 1) v0 = Mfull s v0 + 1 := by
            rcases hv0inc with h | h
            · exact absurd h hsame
            · exact h
          have hv0_cases : (∃ j0, v0 = .inr j0) ∨ (∃ u0, v0 = .inl u0) := by
            cases v0 with
            | inl u => exact Or.inr ⟨u, rfl⟩
            | inr j => exact Or.inl ⟨j, rfl⟩
          rcases hv0_cases with ⟨j0, hv0⟩ | ⟨u0, hv0⟩
          · have hM2_eq : ∀ v, M2_nat (s + 1) v = M2_nat s v := by
              intro v; dsimp only [M2_nat, M_E]; congr 1; funext i
              have hne : port1 (.inl i) ≠ v0 := by rw [hv0]; simp [port1]
              rw [hv0eq _ hne]
            have hD1 : Dstep = 1 := by
              dsimp only [Dstep]
              have h1 : ∑ v : Fin n2, (M2_nat (s + 1) v - M2_nat s v) = 0 := by simp [hM2_eq]
              have h2 : ∑ j : Fin m, ((M_E (s + 1) (.inr j)).toNat - (M_E s (.inr j)).toNat) = 1 := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
                have her : ∑ j ∈ Finset.univ.erase j0, ((M_E (s + 1) (.inr j)).toNat - (M_E s (.inr j)).toNat) = 0 := by
                  apply Finset.sum_eq_zero; intro j hj
                  have hne : port1 (.inr j) ≠ v0 := by
                    rw [hv0]; intro he; exact (Finset.mem_erase.mp hj).1 (Sum.inr.inj he)
                  dsimp only [M_E]; rw [hv0eq _ hne]; simp
                have hnn := (hMfull_inv s v0).1
                have hj0_eq : port1 (.inr j0) = v0 := by rw [hv0]; rfl
                rw [her, add_zero]; dsimp only [M_E]; rw [hj0_eq, hv0_p1]; omega
              omega
            rw [hD1]
            let fseg : ℕ → Sum (Fin n2) (Fin m) → Fin 3 := fun r => if r = 0 then colM s else colM (s + 1)
            refine ⟨fseg, ⟨?_, ?_⟩, by simp [fseg], by simp [fseg]⟩
            · intro r hr
              by_cases hr0 : r = 0
              · subst hr0; simp only [fseg, ↓reduceIte]; constructor
                · intro u v huv
                  exact col_ne_of_abs_one _ _ (sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E s (.inl i)).toNat) u v huv)
                · exact hcolM_E s (Nat.le_of_succ_le hs)
              · simp only [fseg, hr0, ↓reduceIte]; constructor
                · intro u v huv
                  exact col_ne_of_abs_one _ _ (sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E (s + 1) (.inl i)).toNat) u v huv)
                · exact hcolM_E (s + 1) hs
            · intro r hr; have hr0 : r = 0 := (by omega); subst hr0
              refine ⟨.inr j0, ?_, ?_⟩
              · change colM s (.inr j0) ≠ colM (s + 1) (.inr j0)
                dsimp only [colM, M_E]
                have hj0_eq : port1 (.inr j0) = v0 := by rw [hv0]; rfl
                rw [hj0_eq, hv0_p1]
                intro heq; rw [col_eq_iff] at heq; omega
              · intro w hw
                change colM s w = colM (s + 1) w
                cases w with
                | inl v => dsimp only [colM]; rw [hM2_eq v]
                | inr j =>
                  have hne : port1 (.inr j) ≠ v0 := by
                    rw [hv0]; intro he; exact hw (congrArg Sum.inr (Sum.inr.inj he))
                  dsimp only [colM, M_E]; rw [hv0eq _ hne]
          · by_cases hexp : ∃ i0 : P, p1 i0 = u0
            · obtain ⟨i0, hi0⟩ := hexp
              have hport_i0 : port1 (.inl i0) = v0 := by rw [hv0, ← hi0]; rfl
              have hE_other : ∀ j : Fin m, M_E (s + 1) (.inr j) = M_E s (.inr j) := by
                intro j; apply hv0eq; rw [hv0]; simp [port1]
              have hP_other : ∀ i : P, p1 i ≠ u0 → M_E (s + 1) (.inl i) = M_E s (.inl i) := by
                intro i hne; apply hv0eq; rw [hv0]; intro he; exact hne (Sum.inl.inj he)
              have hP_same : ∀ i : P, p1 i = u0 → M_E (s + 1) (.inl i) = M_E s (.inl i) + 1 := by
                intro i heq
                have hp : port1 (.inl i) = v0 := by rw [hv0, ← heq]; rfl
                dsimp only [M_E]; rw [hp, hv0_p1]
              have hM2_step : ∀ v, M2_nat (s + 1) v = M2_nat s v ∨ M2_nat (s + 1) v = M2_nat s v + 1 := by
                intro v
                have hle := hM2_mono s v
                have hle1 : M2_nat (s + 1) v ≤ M2_nat s v + 1 := by
                  dsimp only [M2_nat]; rw [Finset.sup_le_iff]; intro i _
                  have hle_i : (M_E s (.inl i)).toNat - slack n2 k G2 p2 H2 true i v ≤
                      (Finset.univ : Finset P).sup (fun i => (M_E s (.inl i)).toNat - slack n2 k G2 p2 H2 true i v) :=
                    Finset.le_sup (f := fun i => (M_E s (.inl i)).toNat - slack n2 k G2 p2 H2 true i v) (Finset.mem_univ i)
                  by_cases hpi : p1 i = u0
                  · have := hP_same i hpi; have := (hMfull_inv s (port1 (.inl i))).1; dsimp only [M_E] at *; omega
                  · have := hP_other i hpi; omega
                omega
              let h1 : Fin n2 → ℤ := fun v => H2 v + 2 * (M2_nat s v : ℤ)
              let h2 : Fin n2 → ℤ := fun v => H2 v + 2 * (M2_nat (s + 1) v : ℤ)
              have h1_adj : ∀ u v, G2.Adj u v → |h1 u - h1 v| = 1 :=
                sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E s (.inl i)).toNat)
              have h2_adj : ∀ u v, G2.Adj u v → |h2 u - h2 v| = 1 :=
                sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E (s + 1) (.inl i)).toNat)
              have hstep02 : ∀ v, h2 v = h1 v ∨ h2 v = h1 v + 2 := by
                intro v; dsimp only [h1, h2]; rcases hM2_step v with h | h <;> omega
              have hp0_lt : h2 (p2 i0) = h1 (p2 i0) + 2 := by
                dsimp only [h1, h2]
                rw [hM2_port s (Nat.le_of_succ_le hs) i0, hM2_port (s + 1) hs i0, hP_same i0 hi0]; omega
              have hp2_eq : ∀ i : P, p1 i = u0 → p2 i = p2 i0 := by
                intro i heq
                have hzero1 : slack n1 k G1 p1 H1 true i (p1 i0) = 0 := by
                  have hs0 := slack_self_zero hc1 hH1 p1 true i0
                  unfold slack at hs0 ⊢; rw [heq, ← hi0]; exact hs0
                have hzero2 : slack n1 k G1 p1 H1 false i (p1 i0) = 0 := by
                  have hs0 := slack_self_zero hc1 hH1 p1 false i0
                  unfold slack at hs0 ⊢; rw [heq, ← hi0]; exact hs0
                rw [hport_a true i i0] at hzero1
                rw [hport_a false i i0] at hzero2
                have ha1 := two_slack_up hc2 hH2 p2 i (p2 i0)
                have ha2 := two_slack_dn hc2 hH2 p2 i (p2 i0)
                have hd0 : G2.dist (p2 i) (p2 i0) = 0 := by omega
                by_contra hne
                have := dist_pos_of_ne hc2 (p2 i) (p2 i0) hne; omega
              have hp0_max : ∀ v, h2 v = h1 v + 2 → v ≠ p2 i0 → h1 v < h1 (p2 i0) := by
                intro v hv2 hvne
                have hMv_inc : M2_nat (s + 1) v = M2_nat s v + 1 := by dsimp only [h1, h2] at hv2; omega
                have hex_i : ∃ i : P, p1 i = u0 ∧ M2_nat (s + 1) v = (M_E (s + 1) (.inl i)).toNat - slack n2 k G2 p2 H2 true i v := by
                  by_contra hall
                  have hle : M2_nat (s + 1) v ≤ M2_nat s v := by
                    change (Finset.univ : Finset P).sup (fun i => (M_E (s + 1) (.inl i)).toNat - slack n2 k G2 p2 H2 true i v) ≤ M2_nat s v
                    rw [Finset.sup_le_iff]; intro i _
                    by_cases hpi : p1 i = u0
                    · have hne_val : M2_nat (s + 1) v ≠ (M_E (s + 1) (.inl i)).toNat - slack n2 k G2 p2 H2 true i v :=
                        fun h => hall ⟨i, hpi, h⟩
                      have hle_sup : (M_E (s + 1) (.inl i)).toNat - slack n2 k G2 p2 H2 true i v ≤ M2_nat (s + 1) v :=
                        Finset.le_sup (f := fun j => (M_E (s + 1) (.inl j)).toNat - slack n2 k G2 p2 H2 true j v) (Finset.mem_univ i)
                      omega
                    · rw [hP_other i hpi]
                      exact Finset.le_sup (f := fun j => (M_E s (.inl j)).toNat - slack n2 k G2 p2 H2 true j v) (Finset.mem_univ i)
                  omega
                obtain ⟨i, hpi, hval⟩ := hex_i
                have hp2i : p2 i = p2 i0 := hp2_eq i hpi
                have hME_eq : M_E s (.inl i) = M_E s (.inl i0) := by
                  dsimp only [M_E, port1, Sum.elim]; rw [hpi, hi0]
                have hME1_eq : M_E (s + 1) (.inl i) = M_E s (.inl i0) + 1 := by
                  rw [hP_same i hpi, hME_eq]
                have hnn := (hMfull_inv s (port1 (.inl i0))).1
                have ha_eq : slack n2 k G2 p2 H2 true i v = slack n2 k G2 p2 H2 true i0 v := by
                  unfold slack; rw [hp2i]
                rw [ha_eq, hME1_eq] at hval
                have hM2_s_v : (M2_nat s v : ℤ) = M_E s (.inl i0) - (slack n2 k G2 p2 H2 true i0 v : ℤ) := by
                  dsimp only [M_E] at hnn hval ⊢; omega
                have h1_p0 : h1 (p2 i0) = H2 (p2 i0) + 2 * M_E s (.inl i0) := by
                  dsimp only [h1]; rw [hM2_port s (Nat.le_of_succ_le hs) i0]
                have ha := two_slack_up hc2 hH2 p2 i0 v
                have hdpos := dist_pos_of_ne hc2 (p2 i0) v (Ne.symm hvne)
                dsimp only [h1] at h1_p0 ⊢; omega
              obtain ⟨L, hL0, hLD, hLadj, hLfix, hLp0, hLstep⟩ :=
                multi_step_up_max_last G2.Adj (fun x h => h.ne rfl) h1 h2 h1_adj h2_adj hstep02 (p2 i0) hp0_lt hp0_max
              have hD_eq : (∑ v : Fin n2, (h2 v - h1 v).natAbs / 2) = Dstep := by
                dsimp only [Dstep]
                have hE0 : ∑ j : Fin m, ((M_E (s + 1) (.inr j)).toNat - (M_E s (.inr j)).toNat) = 0 := by
                  apply Finset.sum_eq_zero; intro j _; rw [hE_other j]; simp
                rw [hE0, add_zero]
                apply Finset.sum_congr rfl; intro v _
                have := hM2_mono s v; dsimp only [h1, h2]; omega
              rw [hD_eq] at hLD hLadj hLfix hLp0 hLstep
              let fseg : ℕ → Sum (Fin n2) (Fin m) → Fin 3 := fun r x => match x with
                | .inl v => col (L r v)
                | .inr j => col (C0_2 (.inr j) + 2 * M_E s (.inr j))
              refine ⟨fseg, ⟨?_, ?_⟩, ?_, ?_⟩
              · intro r hr; constructor
                · intro u v huv; exact col_ne_of_abs_one _ _ (hLadj r hr u v huv)
                · by_cases hlt : r < Dstep
                  · have hmatch : ∀ a, fseg r (port2 a) = colM s (port2 a) := by
                      intro a; cases a with
                      | inr j => rfl
                      | inl i =>
                        dsimp only [fseg, colM, port2, Sum.elim]
                        by_cases hpi : p1 i = u0
                        · rw [hp2_eq i hpi, hLp0 r hlt]
                        · have hfix_i : h1 (p2 i) = h2 (p2 i) := by
                            dsimp only [h1, h2]
                            rw [hM2_port s (Nat.le_of_succ_le hs) i, hM2_port (s + 1) hs i, hP_other i hpi]
                          rw [hLfix r hr (p2 i) hfix_i]
                    intro a b hab; rw [hmatch a, hmatch b]; exact hcolM_E s (Nat.le_of_succ_le hs) a b hab
                  · have hrD : r = Dstep := (by omega); subst hrD
                    have hmatch : ∀ a, fseg Dstep (port2 a) = colM (s + 1) (port2 a) := by
                      intro a; cases a with
                      | inr j => dsimp only [fseg, colM, port2, Sum.elim]; rw [hE_other j]
                      | inl i => dsimp only [fseg, colM, port2, Sum.elim]; rw [hLD]
                    intro a b hab; rw [hmatch a, hmatch b]; exact hcolM_E (s + 1) hs a b hab
              · intro r hr
                obtain ⟨v, hvstep, hvother⟩ := hLstep r hr
                refine ⟨.inl v, ?_, ?_⟩
                · dsimp only [fseg]; rw [hvstep]; intro heq; rw [col_eq_iff] at heq; omega
                · intro w hw; cases w with
                  | inl u =>
                    have hne : u ≠ v := fun h => hw (congrArg Sum.inl h)
                    dsimp only [fseg]; rw [hvother u hne]
                  | inr j => rfl
              · funext x; cases x with
                | inl v => dsimp only [fseg, colM]; rw [hL0]
                | inr j => rfl
              · funext x; cases x with
                | inl v => dsimp only [fseg, colM]; rw [hLD]
                | inr j => dsimp only [fseg, colM]; rw [hE_other j]
            · have hall_port : ∀ a, M_E (s + 1) a = M_E s a := by
                intro a; apply hv0eq; rw [hv0]
                cases a with
                | inl i => intro he; exact hexp ⟨i, Sum.inl.inj he⟩
                | inr j => simp [port1]
              have hM2_eq : ∀ v, M2_nat (s + 1) v = M2_nat s v := by
                intro v; dsimp only [M2_nat]; simp_rw [hall_port]
              have hD0 : Dstep = 0 := by
                dsimp only [Dstep]; simp [hM2_eq, hall_port]
              have hcol_eq : colM (s + 1) = colM s := by
                funext x; cases x with
                | inl v => simp [colM, hM2_eq]
                | inr j => simp [colM, hall_port]
              rw [hD0, hcol_eq]
              refine ⟨fun _ => colM s, ⟨?_, fun r hr => by omega⟩, rfl, rfl⟩
              intro r hr; have hr0 : r = 0 := (by omega); subst hr0
              constructor
              · intro u v huv
                exact col_ne_of_abs_one _ _ (sup_up_adj n2 k G2 p2 H2 hc2 hH2 (fun i => (M_E s (.inl i)).toNat) u v huv)
              · exact hcolM_E s (Nat.le_of_succ_le hs)
      obtain ⟨fseg, hfseg_v, hfseg_0, hfseg_end⟩ := hseg
      have happ := validTrace_append hfprev_v hfseg_v (hfprev_end.trans hfseg_0.symm)
      rw [hDadd] at happ
      exact ⟨_, happ.1, happ.2.1.trans hfprev_0, happ.2.2.trans hfseg_end⟩
  have hphase2 : ∀ s ≤ t,
      let D := (∑ v : Fin n2, N2_mag s v) + (∑ j : Fin m, (-m_E s (.inr j)).toNat)
      ∃ f : ℕ → Sum (Fin n2) (Fin m) → Fin 3,
        ValidTrace G2 p2 E D f ∧ f 0 = colK 0 ∧ f D = colK s := by
    intro s; induction s with
    | zero =>
      intro _
      have hD0 : (∑ v : Fin n2, N2_mag 0 v) + (∑ j : Fin m, (-m_E 0 (.inr j)).toNat) = 0 := by
        simp [hN2_0, m_E, hmfull_0]
      rw [hD0]
      refine ⟨fun _ => colK 0, ⟨?_, fun r hr => by omega⟩, rfl, rfl⟩
      intro r hr; have hr0 : r = 0 := (by omega); subst hr0
      constructor
      · intro u v huv; exact col_ne_of_abs_one _ _ (hK2_adj 0 (Nat.zero_le t) u v huv)
      · exact hcolK_E 0 (Nat.zero_le t)
    | succ s ih =>
      intro hs
      have hst : s < t := Nat.lt_of_succ_le hs
      obtain ⟨fprev, hfprev_v, hfprev_0, hfprev_end⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨v0, hv0dec, hv0eq⟩ := hmfull_step s hst
      set Dprev := (∑ v : Fin n2, N2_mag s v) + (∑ j : Fin m, (-m_E s (.inr j)).toNat)
      set Dstep := (∑ v : Fin n2, (N2_mag (s + 1) v - N2_mag s v)) +
                   (∑ j : Fin m, ((-m_E (s + 1) (.inr j)).toNat - (-m_E s (.inr j)).toNat))
      have hDadd : Dprev + Dstep = (∑ v : Fin n2, N2_mag (s + 1) v) + (∑ j : Fin m, (-m_E (s + 1) (.inr j)).toNat) := by
        dsimp only [Dprev, Dstep]
        have h1 : (∑ v : Fin n2, N2_mag s v) + (∑ v : Fin n2, (N2_mag (s + 1) v - N2_mag s v)) =
            ∑ v : Fin n2, N2_mag (s + 1) v := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _
          have := hN2_mono s v; omega
        have h2 : (∑ j : Fin m, (-m_E s (.inr j)).toNat) +
            (∑ j : Fin m, ((-m_E (s + 1) (.inr j)).toNat - (-m_E s (.inr j)).toNat)) =
            ∑ j : Fin m, (-m_E (s + 1) (.inr j)).toNat := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
          have := hmfull_mono s (port1 (.inr j)); dsimp only [m_E]; omega
        omega
      have hseg : ∃ fseg : ℕ → Sum (Fin n2) (Fin m) → Fin 3,
          ValidTrace G2 p2 E Dstep fseg ∧ fseg 0 = colK s ∧ fseg Dstep = colK (s + 1) := by
        rcases eq_or_ne (mfull (s + 1) v0) (mfull s v0) with hsame | hsame
        · have hall_eq : ∀ x, mfull (s + 1) x = mfull s x := fun x =>
            if hx : x = v0 then hx ▸ hsame else hv0eq x hx
          have hN2_eq : ∀ v, N2_mag (s + 1) v = N2_mag s v := by
            intro v; dsimp only [N2_mag, m_E]; simp_rw [hall_eq]
          have hD0 : Dstep = 0 := by
            dsimp only [Dstep]; simp [hN2_eq, m_E, hall_eq]
          have hcol_eq : colK (s + 1) = colK s := by
            funext x; cases x with
            | inl v => dsimp only [colK, K2]; rw [hN2_eq]
            | inr j => dsimp only [colK, K_E, m_E]; rw [hall_eq]
          rw [hD0, hcol_eq]
          refine ⟨fun _ => colK s, ⟨?_, fun r hr => by omega⟩, rfl, rfl⟩
          intro r hr; have hr0 : r = 0 := (by omega); subst hr0
          constructor
          · intro u v huv; exact col_ne_of_abs_one _ _ (hK2_adj s (Nat.le_of_succ_le hs) u v huv)
          · exact hcolK_E s (Nat.le_of_succ_le hs)
        · have hv0_m1 : mfull (s + 1) v0 = mfull s v0 - 1 := by
            rcases hv0dec with h | h
            · exact absurd h hsame
            · exact h
          have hv0_cases : (∃ j0, v0 = .inr j0) ∨ (∃ u0, v0 = .inl u0) := by
            cases v0 with
            | inl u => exact Or.inr ⟨u, rfl⟩
            | inr j => exact Or.inl ⟨j, rfl⟩
          rcases hv0_cases with ⟨j0, hv0⟩ | ⟨u0, hv0⟩
          · have hN2_eq : ∀ v, N2_mag (s + 1) v = N2_mag s v := by
              intro v; dsimp only [N2_mag, m_E]; congr 1; funext i
              have hne : port1 (.inl i) ≠ v0 := by rw [hv0]; simp [port1]
              rw [hv0eq _ hne]
            have hD1 : Dstep = 1 := by
              dsimp only [Dstep]
              have h1 : ∑ v : Fin n2, (N2_mag (s + 1) v - N2_mag s v) = 0 := by simp [hN2_eq]
              have h2 : ∑ j : Fin m, ((-m_E (s + 1) (.inr j)).toNat - (-m_E s (.inr j)).toNat) = 1 := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
                have her : ∑ j ∈ Finset.univ.erase j0, ((-m_E (s + 1) (.inr j)).toNat - (-m_E s (.inr j)).toNat) = 0 := by
                  apply Finset.sum_eq_zero; intro j hj
                  have hne : port1 (.inr j) ≠ v0 := by
                    rw [hv0]; intro he; exact (Finset.mem_erase.mp hj).1 (Sum.inr.inj he)
                  dsimp only [m_E]; rw [hv0eq _ hne]; simp
                have hnp := (hmfull_inv s v0).2.1
                have hj0_eq : port1 (.inr j0) = v0 := by rw [hv0]; rfl
                rw [her, add_zero]; dsimp only [m_E]; rw [hj0_eq, hv0_m1]; omega
              omega
            rw [hD1]
            let fseg : ℕ → Sum (Fin n2) (Fin m) → Fin 3 := fun r => if r = 0 then colK s else colK (s + 1)
            refine ⟨fseg, ⟨?_, ?_⟩, by simp [fseg], by simp [fseg]⟩
            · intro r hr
              by_cases hr0 : r = 0
              · subst hr0; simp only [fseg, ↓reduceIte]; constructor
                · intro u v huv; exact col_ne_of_abs_one _ _ (hK2_adj s (Nat.le_of_succ_le hs) u v huv)
                · exact hcolK_E s (Nat.le_of_succ_le hs)
              · simp only [fseg, hr0, ↓reduceIte]; constructor
                · intro u v huv; exact col_ne_of_abs_one _ _ (hK2_adj (s + 1) hs u v huv)
                · exact hcolK_E (s + 1) hs
            · intro r hr; have hr0 : r = 0 := (by omega); subst hr0
              refine ⟨.inr j0, ?_, ?_⟩
              · change colK s (.inr j0) ≠ colK (s + 1) (.inr j0)
                dsimp only [colK, K_E, m_E]
                have hj0_eq : port1 (.inr j0) = v0 := by rw [hv0]; rfl
                rw [hj0_eq, hv0_m1]
                intro heq; rw [col_eq_iff] at heq; omega
              · intro w hw
                change colK s w = colK (s + 1) w
                cases w with
                | inl v => dsimp only [colK, K2]; rw [hN2_eq v]
                | inr j =>
                  have hne : port1 (.inr j) ≠ v0 := by
                    rw [hv0]; intro he; exact hw (congrArg Sum.inr (Sum.inr.inj he))
                  dsimp only [colK, K_E, m_E]; rw [hv0eq _ hne]
          · by_cases hexp : ∃ i0 : P, p1 i0 = u0
            · obtain ⟨i0, hi0⟩ := hexp
              have hE_other : ∀ j : Fin m, m_E (s + 1) (.inr j) = m_E s (.inr j) := by
                intro j; apply hv0eq; rw [hv0]; simp [port1]
              have hP_other : ∀ i : P, p1 i ≠ u0 → m_E (s + 1) (.inl i) = m_E s (.inl i) := by
                intro i hne; apply hv0eq; rw [hv0]; intro he; exact hne (Sum.inl.inj he)
              have hP_same : ∀ i : P, p1 i = u0 → m_E (s + 1) (.inl i) = m_E s (.inl i) - 1 := by
                intro i heq
                have hp : port1 (.inl i) = v0 := by rw [hv0, ← heq]; rfl
                dsimp only [m_E]; rw [hp, hv0_m1]
              have hN2_step : ∀ v, N2_mag (s + 1) v = N2_mag s v ∨ N2_mag (s + 1) v = N2_mag s v + 1 := by
                intro v
                have hle := hN2_mono s v
                have hle1 : N2_mag (s + 1) v ≤ N2_mag s v + 1 := by
                  dsimp only [N2_mag]; rw [Finset.sup_le_iff]; intro i _
                  have hle_i : (-m_E s (.inl i)).toNat - slack n2 k G2 p2 H2 false i v ≤
                      (Finset.univ : Finset P).sup (fun i => (-m_E s (.inl i)).toNat - slack n2 k G2 p2 H2 false i v) :=
                    Finset.le_sup (f := fun i => (-m_E s (.inl i)).toNat - slack n2 k G2 p2 H2 false i v) (Finset.mem_univ i)
                  by_cases hpi : p1 i = u0
                  · have := hP_same i hpi; have := (hmfull_inv s (port1 (.inl i))).2.1; dsimp only [m_E] at *; omega
                  · have := hP_other i hpi; omega
                omega
              let h1 : Fin n2 → ℤ := fun v => -(H2 v + 2 * K2 s v)
              let h2 : Fin n2 → ℤ := fun v => -(H2 v + 2 * K2 (s + 1) v)
              have h1_adj : ∀ u v, G2.Adj u v → |h1 u - h1 v| = 1 := by
                intro u v huv; dsimp only [h1]
                have : -(H2 u + 2 * K2 s u) - -(H2 v + 2 * K2 s v) = -((H2 u + 2 * K2 s u) - (H2 v + 2 * K2 s v)) := by ring
                rw [this, abs_neg]; exact hK2_adj s (Nat.le_of_succ_le hs) u v huv
              have h2_adj : ∀ u v, G2.Adj u v → |h2 u - h2 v| = 1 := by
                intro u v huv; dsimp only [h2]
                have : -(H2 u + 2 * K2 (s + 1) u) - -(H2 v + 2 * K2 (s + 1) v) =
                    -((H2 u + 2 * K2 (s + 1) u) - (H2 v + 2 * K2 (s + 1) v)) := by ring
                rw [this, abs_neg]; exact hK2_adj (s + 1) hs u v huv
              have hstep02 : ∀ v, h2 v = h1 v ∨ h2 v = h1 v + 2 := by
                intro v; dsimp only [h1, h2, K2]; rcases hN2_step v with h | h <;> omega
              have hp0_lt : h2 (p2 i0) = h1 (p2 i0) + 2 := by
                dsimp only [h1, h2]
                rw [hK2_port s (Nat.le_of_succ_le hs) i0, hK2_port (s + 1) hs i0]
                dsimp only [K_E]; rw [hP_same i0 hi0]; omega
              have hp2_eq : ∀ i : P, p1 i = u0 → p2 i = p2 i0 := by
                intro i heq
                have hzero1 : slack n1 k G1 p1 H1 true i (p1 i0) = 0 := by
                  have hs0 := slack_self_zero hc1 hH1 p1 true i0
                  unfold slack at hs0 ⊢; rw [heq, ← hi0]; exact hs0
                have hzero2 : slack n1 k G1 p1 H1 false i (p1 i0) = 0 := by
                  have hs0 := slack_self_zero hc1 hH1 p1 false i0
                  unfold slack at hs0 ⊢; rw [heq, ← hi0]; exact hs0
                rw [hport_a true i i0] at hzero1
                rw [hport_a false i i0] at hzero2
                have ha1 := two_slack_up hc2 hH2 p2 i (p2 i0)
                have ha2 := two_slack_dn hc2 hH2 p2 i (p2 i0)
                have hd0 : G2.dist (p2 i) (p2 i0) = 0 := by omega
                by_contra hne
                have := dist_pos_of_ne hc2 (p2 i) (p2 i0) hne; omega
              have hp0_max : ∀ v, h2 v = h1 v + 2 → v ≠ p2 i0 → h1 v < h1 (p2 i0) := by
                intro v hv2 hvne
                have hNv_inc : N2_mag (s + 1) v = N2_mag s v + 1 := by dsimp only [h1, h2, K2] at hv2; omega
                have hMt_v : M2_nat t v = 0 := by
                  by_contra hne
                  have := hortho (s + 1) hs v v (Or.inl rfl) (Nat.pos_of_ne_zero hne); omega
                have hMt_p0 : M2_nat t (p2 i0) = 0 := by
                  by_contra hne
                  have hN0 := hortho (s + 1) hs (p2 i0) (p2 i0) (Or.inl rfl) (Nat.pos_of_ne_zero hne)
                  have hNp0 := hN2_port (s + 1) hs i0
                  have hnp := (hmfull_inv s (port1 (.inl i0))).2.1
                  have hps := hP_same i0 hi0
                  dsimp only [m_E] at *; omega
                have hex_i : ∃ i : P, p1 i = u0 ∧ N2_mag (s + 1) v = (-m_E (s + 1) (.inl i)).toNat - slack n2 k G2 p2 H2 false i v := by
                  by_contra hall
                  have hle : N2_mag (s + 1) v ≤ N2_mag s v := by
                    change (Finset.univ : Finset P).sup (fun i => (-m_E (s + 1) (.inl i)).toNat - slack n2 k G2 p2 H2 false i v) ≤ N2_mag s v
                    rw [Finset.sup_le_iff]; intro i _
                    by_cases hpi : p1 i = u0
                    · have hne_val : N2_mag (s + 1) v ≠ (-m_E (s + 1) (.inl i)).toNat - slack n2 k G2 p2 H2 false i v :=
                        fun h => hall ⟨i, hpi, h⟩
                      have hle_sup : (-m_E (s + 1) (.inl i)).toNat - slack n2 k G2 p2 H2 false i v ≤ N2_mag (s + 1) v :=
                        Finset.le_sup (f := fun j => (-m_E (s + 1) (.inl j)).toNat - slack n2 k G2 p2 H2 false j v) (Finset.mem_univ i)
                      omega
                    · rw [hP_other i hpi]
                      exact Finset.le_sup (f := fun j => (-m_E s (.inl j)).toNat - slack n2 k G2 p2 H2 false j v) (Finset.mem_univ i)
                  omega
                obtain ⟨i, hpi, hval⟩ := hex_i
                have hp2i : p2 i = p2 i0 := hp2_eq i hpi
                have hmE_eq : m_E s (.inl i) = m_E s (.inl i0) := by
                  dsimp only [m_E, port1, Sum.elim]; rw [hpi, hi0]
                have hmE1_eq : m_E (s + 1) (.inl i) = m_E s (.inl i0) - 1 := by
                  rw [hP_same i hpi, hmE_eq]
                have hnp := (hmfull_inv s (port1 (.inl i0))).2.1
                have ha_eq : slack n2 k G2 p2 H2 false i v = slack n2 k G2 p2 H2 false i0 v := by
                  unfold slack; rw [hp2i]
                rw [ha_eq, hmE1_eq] at hval
                have hN2_s_v : (N2_mag s v : ℤ) = (-m_E s (.inl i0)) - (slack n2 k G2 p2 H2 false i0 v : ℤ) := by
                  dsimp only [m_E] at hnp hval ⊢; omega
                have h1_p0 : h1 (p2 i0) = -H2 (p2 i0) + 2 * (-m_E s (.inl i0)) := by
                  dsimp only [h1, K2]; rw [hMt_p0]
                  have hNp := hN2_port s (Nat.le_of_succ_le hs) i0; omega
                have ha := two_slack_dn hc2 hH2 p2 i0 v
                have hdpos := dist_pos_of_ne hc2 (p2 i0) v (Ne.symm hvne)
                dsimp only [h1, K2] at h1_p0 ⊢; rw [hMt_v]; omega
              obtain ⟨L, hL0, hLD, hLadj, hLfix, hLp0, hLstep⟩ :=
                multi_step_up_max_last G2.Adj (fun x h => h.ne rfl) h1 h2 h1_adj h2_adj hstep02 (p2 i0) hp0_lt hp0_max
              have hD_eq : (∑ v : Fin n2, (h2 v - h1 v).natAbs / 2) = Dstep := by
                dsimp only [Dstep]
                have hE0 : ∑ j : Fin m, ((-m_E (s + 1) (.inr j)).toNat - (-m_E s (.inr j)).toNat) = 0 := by
                  apply Finset.sum_eq_zero; intro j _; rw [hE_other j]; simp
                rw [hE0, add_zero]
                apply Finset.sum_congr rfl; intro v _
                have := hN2_mono s v; dsimp only [h1, h2, K2]; omega
              rw [hD_eq] at hLD hLadj hLfix hLp0 hLstep
              let fseg : ℕ → Sum (Fin n2) (Fin m) → Fin 3 := fun r x => match x with
                | .inl v => col (-L r v)
                | .inr j => col (C0_2 (.inr j) + 2 * K_E s (.inr j))
              refine ⟨fseg, ⟨?_, ?_⟩, ?_, ?_⟩
              · intro r hr; constructor
                · intro u v huv
                  have had := hLadj r hr u v huv
                  have hneg : -L r u - -L r v = -(L r u - L r v) := by ring
                  apply col_ne_of_abs_one; rw [hneg, abs_neg]; exact had
                · by_cases hlt : r < Dstep
                  · have hmatch : ∀ a, fseg r (port2 a) = colK s (port2 a) := by
                      intro a; cases a with
                      | inr j => rfl
                      | inl i =>
                        dsimp only [fseg, colK, port2, Sum.elim]
                        by_cases hpi : p1 i = u0
                        · rw [hp2_eq i hpi, hLp0 r hlt]; dsimp only [h1]; simp
                        · have hfix_i : h1 (p2 i) = h2 (p2 i) := by
                            dsimp only [h1, h2]
                            rw [hK2_port s (Nat.le_of_succ_le hs) i, hK2_port (s + 1) hs i]
                            dsimp only [K_E]; rw [hP_other i hpi]
                          rw [hLfix r hr (p2 i) hfix_i]; dsimp only [h1]; simp
                    intro a b hab; rw [hmatch a, hmatch b]; exact hcolK_E s (Nat.le_of_succ_le hs) a b hab
                  · have hrD : r = Dstep := (by omega); subst hrD
                    have hmatch : ∀ a, fseg Dstep (port2 a) = colK (s + 1) (port2 a) := by
                      intro a; cases a with
                      | inr j => dsimp only [fseg, colK, K_E, port2, Sum.elim]; rw [hE_other j]
                      | inl i => dsimp only [fseg, colK, port2, Sum.elim]; rw [hLD]; dsimp only [h2]; simp
                    intro a b hab; rw [hmatch a, hmatch b]; exact hcolK_E (s + 1) hs a b hab
              · intro r hr
                obtain ⟨v, hvstep, hvother⟩ := hLstep r hr
                refine ⟨.inl v, ?_, ?_⟩
                · dsimp only [fseg]; rw [hvstep]; intro heq; rw [col_eq_iff] at heq; omega
                · intro w hw; cases w with
                  | inl u =>
                    have hne : u ≠ v := fun h => hw (congrArg Sum.inl h)
                    dsimp only [fseg]; rw [hvother u hne]
                  | inr j => rfl
              · funext x; cases x with
                | inl v => dsimp only [fseg, colK]; rw [hL0]; dsimp only [h1]; simp
                | inr j => rfl
              · funext x; cases x with
                | inl v => dsimp only [fseg, colK]; rw [hLD]; dsimp only [h2]; simp
                | inr j => dsimp only [fseg, colK, K_E]; rw [hE_other j]
            · have hall_port : ∀ a, m_E (s + 1) a = m_E s a := by
                intro a; apply hv0eq; rw [hv0]
                cases a with
                | inl i => intro he; exact hexp ⟨i, Sum.inl.inj he⟩
                | inr j => simp [port1]
              have hN2_eq : ∀ v, N2_mag (s + 1) v = N2_mag s v := by
                intro v; dsimp only [N2_mag]; simp_rw [hall_port]
              have hD0 : Dstep = 0 := by
                dsimp only [Dstep]; simp [hN2_eq, hall_port]
              have hcol_eq : colK (s + 1) = colK s := by
                funext x; cases x with
                | inl v => dsimp only [colK, K2]; rw [hN2_eq]
                | inr j => dsimp only [colK, K_E]; rw [hall_port]
              rw [hD0, hcol_eq]
              refine ⟨fun _ => colK s, ⟨?_, fun r hr => by omega⟩, rfl, rfl⟩
              intro r hr; have hr0 : r = 0 := (by omega); subst hr0
              constructor
              · intro u v huv; exact col_ne_of_abs_one _ _ (hK2_adj s (Nat.le_of_succ_le hs) u v huv)
              · exact hcolK_E s (Nat.le_of_succ_le hs)
      obtain ⟨fseg, hfseg_v, hfseg_0, hfseg_end⟩ := hseg
      have happ := validTrace_append hfprev_v hfseg_v (hfprev_end.trans hfseg_0.symm)
      rw [hDadd] at happ
      exact ⟨_, happ.1, happ.2.1.trans hfprev_0, happ.2.2.trans hfseg_end⟩
  obtain ⟨fP1, hfP1_v, hfP1_0, hfP1_end⟩ := hphase1 t le_rfl
  obtain ⟨fP2, hfP2_v, hfP2_0, hfP2_end⟩ := hphase2 t le_rfl
  have hjoin : colM t = colK 0 := by
    funext x; cases x with
    | inl v => dsimp only [colM, colK, K2]; rw [hN2_0 v]; simp
    | inr j => dsimp only [colM, colK, K_E, M_E, m_E]; rw [hMfull_t, hmfull_0]; simp
  set D1 := (∑ v : Fin n2, M2_nat t v) + (∑ j : Fin m, (M_E t (.inr j)).toNat)
  set D2 := (∑ v : Fin n2, N2_mag t v) + (∑ j : Fin m, (-m_E t (.inr j)).toNat)
  have happ := validTrace_append hfP1_v hfP2_v (hfP1_end.trans (hjoin.trans hfP2_0.symm))
  have hD_le_t : D1 + D2 ≤ t := by
    have hsum_up : (∑ v : Fin n2, M2_nat t v) =
        ∑ v : Fin n1, (Finset.univ : Finset P).sup (fun i => (M_E t (.inl i)).toNat - slack n1 k G1 p1 H1 true i v) := by
      exact (sum_eq_of_hist_eq k n1 n2 G1 G2 p1 p2 H1 H2 true (hhist true)
        (fun z => (Finset.univ : Finset P).sup (fun i => (M_E t (.inl i)).toNat - z i))).symm
    have hsum_dn : (∑ v : Fin n2, N2_mag t v) =
        ∑ v : Fin n1, (Finset.univ : Finset P).sup (fun i => (-m_E t (.inl i)).toNat - slack n1 k G1 p1 H1 false i v) := by
      exact (sum_eq_of_hist_eq k n1 n2 G1 G2 p1 p2 H1 H2 false (hhist false)
        (fun z => (Finset.univ : Finset P).sup (fun i => (-m_E t (.inl i)).toNat - z i))).symm
    have hpt1 : ∀ v : Fin n1,
        (Finset.univ : Finset P).sup (fun i => (M_E t (.inl i)).toNat - slack n1 k G1 p1 H1 true i v) +
        (Finset.univ : Finset P).sup (fun i => (-m_E t (.inl i)).toNat - slack n1 k G1 p1 H1 false i v) ≤
        (Δ1 t (.inl v)).natAbs := by
      intro v
      have hU : (Finset.univ : Finset P).sup (fun i => (M_E t (.inl i)).toNat - slack n1 k G1 p1 H1 true i v) ≤
          (max (Δ1 t (.inl v)) 0).toNat := by
        rw [Finset.sup_le_iff]; intro i _
        have hd := hdiff_Δt (p1 i) v; rw [abs_le] at hd
        have ha := two_slack_up hc1 hH1 p1 i v
        have hMt := hMfull_t (port1 (.inl i))
        dsimp only [M_E, port1, Sum.elim] at hMt ⊢; omega
      have hD : (Finset.univ : Finset P).sup (fun i => (-m_E t (.inl i)).toNat - slack n1 k G1 p1 H1 false i v) ≤
          (-min (Δ1 t (.inl v)) 0).toNat := by
        rw [Finset.sup_le_iff]; intro i _
        have hd := hdiff_Δt (p1 i) v; rw [abs_le] at hd
        have ha := two_slack_dn hc1 hH1 p1 i v
        have hmt := hmfull_t (port1 (.inl i))
        dsimp only [m_E, port1, Sum.elim] at hmt ⊢; omega
      omega
    have hpt2 : ∀ j : Fin m, (M_E t (.inr j)).toNat + (-m_E t (.inr j)).toNat = (Δ1 t (.inr j)).natAbs := by
      intro j
      have hMt := hMfull_t (port1 (.inr j))
      have hmt := hmfull_t (port1 (.inr j))
      dsimp only [M_E, m_E, port1, Sum.elim] at hMt hmt ⊢; omega
    have hsum1 : (∑ v : Fin n2, M2_nat t v) + (∑ v : Fin n2, N2_mag t v) ≤
        ∑ v : Fin n1, (Δ1 t (.inl v)).natAbs := by
      rw [hsum_up, hsum_dn, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun v _ => hpt1 v)
    have hsum2 : (∑ j : Fin m, (M_E t (.inr j)).toNat) + (∑ j : Fin m, (-m_E t (.inr j)).toNat) =
        ∑ j : Fin m, (Δ1 t (.inr j)).natAbs := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; exact hpt2 j
    have hsplit : (∑ x : Sum (Fin n1) (Fin m), (Δ1 t x).natAbs) =
        (∑ v : Fin n1, (Δ1 t (.inl v)).natAbs) + (∑ j : Fin m, (Δ1 t (.inr j)).natAbs) :=
      Fintype.sum_sum_type _
    dsimp only [D1, D2]; omega
  let f2 : ℕ → Sum (Fin n2) (Fin m) → Fin 3 := fun s => if s ≤ D1 then fP1 s else fP2 (s - D1)
  refine ⟨D1 + D2, le_trans hD_le_t htB, f2, ?_, ?_, happ.1.1, happ.1.2⟩
  · intro v
    have h0 : f2 0 (.inl v) = colM 0 (.inl v) := congrFun (happ.2.1.trans hfP1_0) (.inl v)
    rw [h0]; dsimp only [colM]; rw [hM2_0 v]; simp
  · intro a; constructor
    · change f2 0 (port2 a) = start a
      have h0 : f2 0 (port2 a) = colM 0 (port2 a) := congrFun (happ.2.1.trans hfP1_0) (port2 a)
      rw [h0, hcolM_port 0 (Nat.zero_le t) a]
      have : M_E 0 a = 0 := rfl
      rw [this, mul_zero, add_zero, hC0_2_col a]
    · change f2 (D1 + D2) (port2 a) = goal a
      have hEnd : f2 (D1 + D2) (port2 a) = colK t (port2 a) := congrFun (happ.2.2.trans hfP2_end) (port2 a)
      rw [hEnd, hcolK_port t le_rfl a]
      have hKEt : K_E t a = Δ1 t (port1 a) := by
        dsimp only [K_E, m_E]; rw [hmfull_t]; omega
      rw [hKEt]
      have hmod : C0_2 (port2 a) % 3 = C0_1 (port1 a) % 3 := by
        have h1 := hC0_2_col a
        have h2 := hcol_port_eq a
        exact (col_eq_iff _ _).mp (h1.trans h2.symm)
      have heq_col : col (C0_2 (port2 a) + 2 * Δ1 t (port1 a)) = col (C0_1 (port1 a) + 2 * Δ1 t (port1 a)) := by
        rw [col_eq_iff]; omega
      rw [heq_col, ← hΔ1_col t le_rfl (port1 a)]
      exact (hsg1 a).2

lemma main_thm :
    ∀ (k n₁ n₂ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
      (p₁ : Fin (k+1) → Fin n₁) (p₂ : Fin (k+1) → Fin n₂)
      (H₁ : Fin n₁ → ℤ) (H₂ : Fin n₂ → ℤ),
      G₁.Connected → G₂.Connected → Function.Injective p₁ → Function.Injective p₂ →
      (∀ v w, G₁.Adj v w → |H₁ v - H₁ w| = 1) →
      (∀ v w, G₂.Adj v w → |H₂ v - H₂ w| = 1) →
      let col := fun h : ℤ => Fin.ofNat 3 ((h % 3).toNat)
      (∀ i, col (H₁ (p₁ i)) = col (H₂ (p₂ i))) →
      let P := Fin (k+1)
      let hist := fun (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n)
          (H : Fin n → ℤ) (up : Bool) (z : P → ℕ) =>
        (List.finRange n).countP (fun v => decide (∀ i,
          (((G.dist (p i) v : ℤ) + (if up then H v - H (p i) else H (p i) - H v)) / 2).toNat = z i))
      let test := fun (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n)
          (H : Fin n → ℤ) (m : ℕ) (E : SimpleGraph (Sum P (Fin m)))
          (start goal : Sum P (Fin m) → Fin 3) (B : ℕ) =>
        let port : Sum P (Fin m) → Sum (Fin n) (Fin m) :=
          Sum.elim (fun i => Sum.inl (p i)) Sum.inr
        ∃ t ≤ B, ∃ f : ℕ → Sum (Fin n) (Fin m) → Fin 3,
          (∀ v, f 0 (.inl v) = col (H v)) ∧
          (∀ i, f 0 (port i) = start i ∧ f t (port i) = goal i) ∧
          (∀ s ≤ t, (∀ v w, G.Adj v w → f s (.inl v) ≠ f s (.inl w)) ∧
            ∀ i j, E.Adj i j → f s (port i) ≠ f s (port j)) ∧
          ∀ s < t, ∃ v, f s v ≠ f (s+1) v ∧ ∀ w, w ≠ v → f s w = f (s+1) w
      (∀ up z, hist n₁ G₁ p₁ H₁ up z = hist n₂ G₂ p₂ H₂ up z) ↔
        ∀ m (E : SimpleGraph (Sum P (Fin m))) start goal B,
          test n₁ G₁ p₁ H₁ m E start goal B ↔ test n₂ G₂ p₂ H₂ m E start goal B := by
  intro k n₁ n₂ G₁ G₂ p₁ p₂ H₁ H₂ hc₁ hc₂ _ _ hH₁ hH₂ col hcol P hist' test'
  constructor
  · intro hhist m E start goal B
    constructor
    · exact pcx629_forward k n₁ n₂ G₁ G₂ p₁ p₂ H₁ H₂ hc₁ hc₂ hH₁ hH₂ hcol hhist m E start goal B
    · exact pcx629_forward k n₂ n₁ G₂ G₁ p₂ p₁ H₂ H₁ hc₂ hc₁ hH₂ hH₁ (fun i => (hcol i).symm)
        (fun up z => (hhist up z).symm) m E start goal B
  · intro htest
    exact pcx629_backward k n₁ n₂ G₁ G₂ p₁ p₂ H₁ H₂ hc₁ hc₂ hH₁ hH₂ hcol htest

end PEqualNP.Outside.L_pcx_629_aux

theorem PEqualNP.Outside.L_pcx_629 :
∀ (k n₁ n₂ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
  (p₁ : Fin (k+1) → Fin n₁) (p₂ : Fin (k+1) → Fin n₂)
  (H₁ : Fin n₁ → ℤ) (H₂ : Fin n₂ → ℤ),
  G₁.Connected → G₂.Connected → Function.Injective p₁ → Function.Injective p₂ →
  (∀ v w, G₁.Adj v w → |H₁ v - H₁ w| = 1) →
  (∀ v w, G₂.Adj v w → |H₂ v - H₂ w| = 1) →
  let col := fun h : ℤ => Fin.ofNat 3 ((h % 3).toNat)
  (∀ i, col (H₁ (p₁ i)) = col (H₂ (p₂ i))) →
  let P := Fin (k+1)
  let hist := fun (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n)
      (H : Fin n → ℤ) (up : Bool) (z : P → ℕ) =>
    (List.finRange n).countP (fun v => decide (∀ i,
      (((G.dist (p i) v : ℤ) + (if up then H v - H (p i) else H (p i) - H v)) / 2).toNat = z i))
  let test := fun (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n)
      (H : Fin n → ℤ) (m : ℕ) (E : SimpleGraph (Sum P (Fin m)))
      (start goal : Sum P (Fin m) → Fin 3) (B : ℕ) =>
    let port : Sum P (Fin m) → Sum (Fin n) (Fin m) :=
      Sum.elim (fun i => Sum.inl (p i)) Sum.inr
    ∃ t ≤ B, ∃ f : ℕ → Sum (Fin n) (Fin m) → Fin 3,
      (∀ v, f 0 (.inl v) = col (H v)) ∧
      (∀ i, f 0 (port i) = start i ∧ f t (port i) = goal i) ∧
      (∀ s ≤ t, (∀ v w, G.Adj v w → f s (.inl v) ≠ f s (.inl w)) ∧
        ∀ i j, E.Adj i j → f s (port i) ≠ f s (port j)) ∧
      ∀ s < t, ∃ v, f s v ≠ f (s+1) v ∧ ∀ w, w ≠ v → f s w = f (s+1) w
  (∀ up z, hist n₁ G₁ p₁ H₁ up z = hist n₂ G₂ p₂ H₂ up z) ↔
    ∀ m (E : SimpleGraph (Sum P (Fin m))) start goal B,
      test n₁ G₁ p₁ H₁ m E start goal B ↔ test n₂ G₂ p₂ H₂ m E start goal B :=
  PEqualNP.Outside.L_pcx_629_aux.main_thm
