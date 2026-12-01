import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

namespace PEqualNP.Outside.L_pcx_517

abbrev NonConst (k c : Nat) := {f : Fin c → Fin k // ¬ ∃ a : Fin k, ∀ v, f v = a}
abbrev OneLabel (k r c : Nat) := Fin k ⊕ (Fin r × NonConst k c)
abbrev Label (k r c : Nat) (full : Bool) :=
  if full then (Fin r → Fin c → Fin k) else OneLabel k r c

def oneRow {k r c : Nat} (anchor : Fin r) (a : OneLabel k r c) : Fin r :=
  a.elim (fun _ => anchor) Prod.fst

def oneOwner {k r c : Nat} (a : OneLabel k r c) : Fin c → Fin k :=
  a.elim (fun j _ => j) (fun t => t.2.val)

def Cell {k r c : Nat} : (b : Bool) → Fin r → Label k r c b → Fin k → Fin r → Fin c → Prop
  | false, anchor, a, j, u, v => u = oneRow anchor a ∧ oneOwner a v = j
  | true, _, a, j, u, v => a u v = j

def Good {k r c : Nat} (b : Bool) (d : Fin k → Fin r → Fin c → Prop) : Prop :=
  if b then ∀ u v, ∃ j, d j u v else ∃ u, ∀ v, ∃ j, d j u v


theorem label_finite {k r c : Nat} (b : Bool) : Finite (Label k r c b) := by
  cases b <;> simp [Label, OneLabel] <;> infer_instance

theorem card_label {k r c : Nat} (b : Bool) (hc : 0 < c) :
    Nat.card (Label k r c b) =
      if b then k ^ (r * c) else r * (k ^ c - k) + k := by
  classical
  let zero : Fin c := ⟨0, hc⟩
  let constantEquiv :
      {f : Fin c → Fin k // ∃ a : Fin k, ∀ v, f v = a} ≃ Fin k :=
    { toFun := fun f => f.val zero
      invFun := fun a => ⟨fun _ => a, a, fun _ => rfl⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext v
        obtain ⟨a, ha⟩ := f.property
        exact (ha zero).trans (ha v).symm
      right_inv := fun _ => rfl }
  have nonconstCard : Nat.card (NonConst k c) = k ^ c - k := by
    rw [Nat.card_eq_fintype_card]
    unfold NonConst
    rw [Fintype.card_subtype_compl, Fintype.card_congr constantEquiv]
    simp
  cases b with
  | false =>
    change Nat.card (Fin k ⊕ (Fin r × NonConst k c)) = r * (k ^ c - k) + k
    rw [Nat.card_sum, Nat.card_prod, nonconstCard, Nat.card_fin, Nat.card_fin, Nat.add_comm]
  | true =>
    change Nat.card (Fin r → Fin c → Fin k) = k ^ (r * c)
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin,
      ← pow_mul, Nat.mul_comm c r]


def allowed {k r c : Nat} : (b : Bool) → Label k r c b → Fin k → Finset (Fin r × Fin c) → Prop
  | true, a, j, x => ∀ u v, a u v = j → (u,v) ∈ x
  | false, Sum.inl t, j, x => t = j → ∃ u, ∀ v, (u,v) ∈ x
  | false, Sum.inr t, j, x => ∀ v, t.2.val v = j → (t.1,v) ∈ x

theorem local_cover {k r c : Nat} (b : Bool) (x : Fin k → Finset (Fin r × Fin c)) :
    Good b (fun j u v => (u,v) ∈ x j) ↔
    ∃ a : Label k r c b, ∀ j, allowed b a j (x j) := by
  classical
  cases b with
  | true =>
    change (∀ u v, ∃ j, (u,v) ∈ x j) ↔ _
    constructor
    · intro h
      choose f hf using h
      exact ⟨f, fun j u v he => he ▸ hf u v⟩
    · rintro ⟨a,ha⟩ u v
      exact ⟨a u v, ha (a u v) u v rfl⟩
  | false =>
    change (∃ u, ∀ v, ∃ j, (u,v) ∈ x j) ↔ _
    constructor
    · rintro ⟨u,hu⟩
      choose f hf using hu
      by_cases h : ∃ t, ∀ v, f v = t
      · obtain ⟨t,ht⟩ := h
        exact ⟨Sum.inl t, fun j hj => by
          subst j
          exact ⟨u,fun v => ht v ▸ hf v⟩⟩
      · exact ⟨Sum.inr (u,⟨f,h⟩),fun j v hj => hj ▸ hf v⟩
    · rintro ⟨a,ha⟩
      change OneLabel k r c at a
      cases a with
      | inl t =>
        obtain ⟨u,hu⟩ := ha t rfl
        exact ⟨u,fun v => ⟨t, hu v⟩⟩
      | inr t =>
        exact ⟨t.1,fun v => ⟨t.2.val v,ha (t.2.val v) v rfl⟩⟩


private theorem one_eq_const {k r c : Nat} (v0 : Fin c) (a : OneLabel k r c)
    (j : Fin k) (h : ∀ v, oneOwner a v = j) : a = Sum.inl j := by
  rcases a with p | ⟨u, f⟩
  · exact congrArg Sum.inl (h v0)
  · exact (f.property ⟨j, h⟩).elim

private theorem one_ext {k r c : Nat} (v0 : Fin c) (anchor : Fin r) (a b : OneLabel k r c)
    (hr : oneRow anchor a = oneRow anchor b) (hf : ∀ v, oneOwner a v = oneOwner b v) :
    a = b := by
  rcases a with p | ⟨u, f⟩ <;> rcases b with q | ⟨s, t⟩
  · exact congrArg Sum.inl (hf v0)
  · exact (t.property ⟨p, fun v => (hf v).symm⟩).elim
  · exact (f.property ⟨q, hf⟩).elim
  · exact congrArg Sum.inr (Prod.ext hr (Subtype.ext (funext hf)))

theorem one_conflict {k r c : Nat} (anchor : Fin r) (hc : 0 < c) (a b : OneLabel k r c)
    (h : a ≠ b) : ∃ flip : Fin k, ¬ Good false (fun j u v =>
      if j = flip then Cell false anchor b j u v else Cell false anchor a j u v) := by
  classical
  let v0 : Fin c := ⟨0, hc⟩
  by_cases same : ∀ v, oneOwner a v = oneOwner b v
  · have rows : oneRow anchor a ≠ oneRow anchor b := fun e => h (one_ext v0 anchor a b e same)
    have varies : ¬ ∀ v, oneOwner a v = oneOwner a v0 := by
      intro flat
      apply h
      exact (one_eq_const v0 a _ flat).trans (one_eq_const v0 b _ (fun v => (same v).symm.trans (flat v))).symm
    obtain ⟨w, hw⟩ := not_forall.mp varies
    refine ⟨oneOwner a v0, ?_⟩
    change ¬ ∃ u, ∀ v, ∃ j, _
    rintro ⟨u, allCols⟩
    obtain ⟨j, hj⟩ := allCols v0
    have ub : u = oneRow anchor b := by
      split at hj
      · exact hj.1
      · rename_i ne
        exact False.elim (ne hj.2.symm)
    obtain ⟨l, hl⟩ := allCols w
    split at hl
    · rename_i eq
      exact hw ((same w).trans (hl.2.trans eq))
    · exact rows (hl.1.symm.trans ub)
  · obtain ⟨v, different⟩ := not_forall.mp same
    refine ⟨oneOwner a v, ?_⟩
    change ¬ ∃ u, ∀ v, ∃ j, _
    rintro ⟨u, allCols⟩
    obtain ⟨j, hj⟩ := allCols v
    split at hj
    · rename_i eq
      exact different ((hj.2.trans eq).symm)
    · rename_i ne
      exact ne hj.2.symm


theorem cell_good {k r c : Nat} (b : Bool) (anc : Fin r) (a : Label k r c b) :
    Good b (Cell b anc a) := by
  cases b with
  | false => exact ⟨oneRow anc a, fun v => ⟨oneOwner a v, rfl, rfl⟩⟩
  | true => exact fun u v => ⟨a u v, rfl⟩

theorem full_conflict {k r c : Nat} (anc : Fin r)
    (a b : Label k r c true) (hne : a ≠ b) :
    ∃ flip : Fin k, ¬ Good true (fun j u v =>
      if j = flip then Cell true anc b j u v else Cell true anc a j u v) := by
  classical
  obtain ⟨u, v, h⟩ : ∃ u v, a u v ≠ b u v := by
    by_contra! h
    exact hne (funext fun u => funext (h u))
  refine ⟨a u v, ?_⟩
  intro hh
  obtain ⟨j, hj⟩ := hh u v
  by_cases hj' : j = a u v
  · subst j
    have he : b u v = a u v := by simpa [Cell] using hj
    exact h he.symm
  · have he : a u v = j := by simpa [hj', Cell] using hj
    exact hj' he.symm

abbrev Board {g : Nat} (rows cols : Fin g → Nat) :=
  (i : Fin g) → Finset (Fin (rows i) × Fin (cols i))

abbrev Codes {g : Nat} (k : Nat) (rows cols : Fin g → Nat) (flags : Fin g → Bool) :=
  (i : Fin g) → Label k (rows i) (cols i) (flags i)

def Wins {k g : Nat} {rows cols : Fin g → Nat} (flags : Fin g → Bool)
    (x : Fin k → Board rows cols) : Prop :=
  ∀ i, Good (flags i) (fun j u v => (u,v) ∈ x j i)

theorem product_lower {k g s : Nat} (rows cols : Fin g → Nat) (flags : Fin g → Bool)
    (anc : (i : Fin g) → Fin (rows i))
    (clash : ∀ i (a b : Label k (rows i) (cols i) (flags i)), a ≠ b →
      ∃ flip : Fin k, ¬ Good (flags i) (fun j u v => if j = flip then
        Cell (flags i) (anc i) b j u v else Cell (flags i) (anc i) a j u v))
    (P : Fin s → Fin k → Board rows cols → Prop)
    (Pspec : ∀ x, Wins flags x ↔ ∃ t, ∀ j, P t j (x j)) :
    Nat.card (Codes k rows cols flags) ≤ s := by
  classical
  let test : Codes k rows cols flags → Fin k → Board rows cols := fun a j i =>
    Finset.univ.filter (fun uv => Cell (flags i) (anc i) (a i) j uv.1 uv.2)
  have mem (a : Codes k rows cols flags) (j : Fin k) (i : Fin g) (u : Fin (rows i))
      (v : Fin (cols i)) : (u,v) ∈ test a j i ↔ Cell (flags i) (anc i) (a i) j u v := by
    simp [test]
  have winning (a : Codes k rows cols flags) : Wins flags (test a) := by
    intro i
    simpa only [mem] using (cell_good (flags i) (anc i) (a i))
  choose ticket forallP using fun a => (Pspec (test a)).mp (winning a)
  have inj : Function.Injective ticket := by
    intro a b e
    by_contra ne
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact ne (funext h)
    obtain ⟨flip, bad⟩ := clash i (a i) (b i) hi
    let z : Fin k → Board rows cols := fun j => if j = flip then test b j else test a j
    have hz : ∀ j, P (ticket a) j (z j) := by
      intro j
      by_cases h : j = flip
      · simpa [z, h, e] using (forallP b j)
      · simpa [z, h] using (forallP a j)
    have pass := ((Pspec z).mpr ⟨ticket a, hz⟩) i
    apply bad
    have hh : (fun j u v => (u,v) ∈ z j i) = (fun j u v => if j = flip then
        Cell (flags i) (anc i) (b i) j u v else Cell (flags i) (anc i) (a i) j u v) := by
      funext j u v
      by_cases h : j = flip <;> simp [z, h, mem]
    rwa [← hh]
  simpa using Nat.card_le_card_of_injective ticket inj

theorem product_upper {k g s : Nat} (rows cols : Fin g → Nat) (flags : Fin g → Bool)
    (party : Fin k)
    (allowed : (i : Fin g) → Label k (rows i) (cols i) (flags i) → Fin k →
      Finset (Fin (rows i) × Fin (cols i)) → Prop)
    (hspec : ∀ i (y : Fin k → Finset (Fin (rows i) × Fin (cols i))),
      Good (flags i) (fun j u v => (u,v) ∈ y j) ↔
      ∃ a, ∀ j, allowed i a j (y j))
    (bound : Nat.card (Codes k rows cols flags) ≤ s) :
    ∃ P : Fin s → Fin k → Board rows cols → Prop,
      ∀ x, Wins flags x ↔ ∃ t, ∀ j, P t j (x j) := by
  classical
  have (i : Fin g) : Finite (Label k (rows i) (cols i) (flags i)) := label_finite (flags i)
  let : Fintype (Codes k rows cols flags) := Fintype.ofFinite _
  obtain ⟨enc⟩ : Nonempty (Codes k rows cols flags ↪ Fin s) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using bound)
  refine ⟨fun t j x => ∃ a, enc a = t ∧ ∀ i, allowed i (a i) j (x i), ?_⟩
  intro x
  constructor
  · intro hx
    choose a ha using fun i => (hspec i (fun j => x j i)).mp (hx i)
    exact ⟨enc a, fun j => ⟨a, rfl, fun i => ha i j⟩⟩
  · rintro ⟨t, ht⟩ i
    obtain ⟨a, ha, _⟩ := ht party
    apply (hspec i (fun j => x j i)).mpr
    refine ⟨a i, fun j => ?_⟩
    obtain ⟨a', ha', hx⟩ := ht j
    have h : a' = a := enc.injective (ha'.trans ha.symm)
    simpa [h] using hx i

end PEqualNP.Outside.L_pcx_517
theorem PEqualNP.Outside.L_pcx_517 : (∀ (k g : Nat) (rows cols : Fin g → Nat) (full : Fin g → Bool),
  2 ≤ k → (∀ i, 0 < rows i ∧ 0 < cols i) →
  let X := (i : Fin g) → Finset (Fin (rows i) × Fin (cols i))
  let accepts := fun x : Fin k → X => ∀ i : Fin g,
    let denied := fun u : Fin (rows i) =>
      ∀ v : Fin (cols i), ∃ j : Fin k, (u, v) ∈ x j i
    if full i then ∀ u, denied u else ∃ u, denied u
  let Q := Finset.univ.prod (fun i : Fin g =>
    if full i then k ^ (rows i * cols i)
    else rows i * (k ^ cols i - k) + k)
  ∀ s : Nat,
    (∃ P : Fin s → Fin k → X → Prop, ∀ x, accepts x ↔ ∃ h, ∀ j, P h j (x j))
      ↔ Q ≤ s) := by
  classical
  intro k g rows cols flags hk hpos X accepts Q s
  change (∃ P : Fin s → Fin k → PEqualNP.Outside.L_pcx_517.Board rows cols → Prop,
      ∀ x, PEqualNP.Outside.L_pcx_517.Wins flags x ↔ ∃ t, ∀ j, P t j (x j)) ↔ Q ≤ s
  let anc (i : Fin g) : Fin (rows i) := ⟨0, (hpos i).1⟩
  have card : Nat.card (PEqualNP.Outside.L_pcx_517.Codes k rows cols flags) = Q := by
    unfold PEqualNP.Outside.L_pcx_517.Codes Q
    rw [Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => PEqualNP.Outside.L_pcx_517.card_label (flags i) (hpos i).2
  rw [← card]
  constructor
  · rintro ⟨P, hP⟩
    apply PEqualNP.Outside.L_pcx_517.product_lower rows cols flags anc _ P hP
    intro i
    cases h : flags i with
    | false => exact PEqualNP.Outside.L_pcx_517.one_conflict (anc i) (hpos i).2
    | true => exact PEqualNP.Outside.L_pcx_517.full_conflict (anc i)
  · intro bound
    exact PEqualNP.Outside.L_pcx_517.product_upper rows cols flags ⟨0, by omega⟩
      (fun i => PEqualNP.Outside.L_pcx_517.allowed (flags i)) (fun i => PEqualNP.Outside.L_pcx_517.local_cover (flags i)) bound
