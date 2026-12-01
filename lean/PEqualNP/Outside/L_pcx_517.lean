import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_517

def Local {k r c : Nat} (b : Bool) (x : Fin k → Finset (Fin r × Fin c)) : Prop :=
  if b then ∀ u, ∀ v, ∃ j, (u,v) ∈ x j else ∃ u, ∀ v, ∃ j, (u,v) ∈ x j

def NC (k c : Nat) := {f : Fin c → Fin k // ¬ ∃ j, ∀ v, f v = j}

def Cert (k r c : Nat) (b : Bool) :=
  if b then (Fin r × Fin c → Fin k) else (Fin r × NC k c) ⊕ Fin k

noncomputable def certFintype (k r c : Nat) (b : Bool) : Fintype (Cert k r c b) := by
  classical
  cases b <;> dsimp [Cert, NC] <;> infer_instance

lemma card_nc (k c : Nat) (hc : 0 < c) : Nat.card (NC k c) = k^c-k := by
  classical
  let C := fun f : Fin c → Fin k => ∃ j, ∀ v, f v = j
  let e : Fin k ≃ {f : Fin c → Fin k // C f} :=
    { toFun := fun j => ⟨fun _ => j, j, fun _ => rfl⟩
      invFun := fun f => f.1 ⟨0,hc⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨f,j,hj⟩
        apply Subtype.ext
        funext v
        exact (hj ⟨0,hc⟩).trans (hj v).symm }
  have hC : Fintype.card {f : Fin c → Fin k // C f} = k := by
    simpa using (Fintype.card_congr e).symm
  change Nat.card {f : Fin c → Fin k // ¬ C f} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hC]
  simp

lemma card_cert (k r c : Nat) (b : Bool) (hc : 0 < c) :
    Nat.card (Cert k r c b) = if b then k^(r*c) else r*(k^c-k)+k := by
  classical
  letI : Fintype (NC k c) := by unfold NC; infer_instance
  cases b
  · simp only [Cert, Bool.false_eq_true, if_false]
    rw [Nat.card_sum, Nat.card_prod, card_nc k c hc]
    simp
  · simp [Cert, Nat.card_fun, Nat.card_prod]
theorem product_cover
    (k g : Nat) (hk : 0 < k) (rows cols : Fin g → Nat) (full : Fin g → Bool)
    (A : Fin g → Type) [∀ i, Fintype (A i)]
    (L : ∀ i, A i → Fin k → Finset (Fin (rows i) × Fin (cols i)) → Prop)
    (rep : ∀ i, A i → Fin k → Finset (Fin (rows i) × Fin (cols i)))
    (cover_i : ∀ i x, Local (full i) x ↔ ∃ a, ∀ j, L i a j (x j))
    (acc_i : ∀ i a, Local (full i) (rep i a))
    (sep_i : ∀ i a a',
      (∀ sw : Fin k → Bool,
        Local (full i) (fun j => if sw j then rep i a j else rep i a' j)) → a = a') :
    ∀ s, (∃ P : Fin s → Fin k → ((i : Fin g) →
        Finset (Fin (rows i) × Fin (cols i))) → Prop,
      ∀ x : Fin k → ((i : Fin g) → Finset (Fin (rows i) × Fin (cols i))),
        (∀ i, Local (full i) (fun j => x j i)) ↔ ∃ h, ∀ j, P h j (x j)) ↔
      (∏ i, Fintype.card (A i)) ≤ s := by
  classical
  intro s
  constructor
  · rintro ⟨P, hP⟩
    have hc : ∀ a : (i : Fin g) → A i,
        ∃ h : Fin s, ∀ j, P h j (fun i => rep i (a i) j) := by
      intro a
      exact (hP (fun j i => rep i (a i) j)).mp (fun i => acc_i i (a i))
    choose f hf using hc
    have hinj : Function.Injective f := by
      intro a b hab
      funext i
      apply sep_i i (a i) (b i)
      intro sw
      have hm : ∀ t, Local (full t)
          (fun j => (if sw j then (fun t => rep t (a t) j)
            else (fun t => rep t (b t) j)) t) := by
        apply (hP (fun j => if sw j then (fun t => rep t (a t) j)
          else (fun t => rep t (b t) j))).mpr
        refine ⟨f a, ?_⟩
        intro j
        cases hs : sw j
        · simpa [hs, hab] using hf b j
        · simpa [hs] using hf a j
      simpa only [ite_apply] using hm i
    have hcard := Fintype.card_le_of_injective f hinj
    simpa only [Fintype.card_pi, Fintype.card_fin] using hcard
  · intro hs
    have hcard : Fintype.card ((i : Fin g) → A i) ≤ s := by
      simpa only [Fintype.card_pi] using hs
    let e : ((i : Fin g) → A i) → Fin s := fun a =>
      ⟨(Fintype.equivFin ((i : Fin g) → A i) a).val,
        lt_of_lt_of_le (Fintype.equivFin ((i : Fin g) → A i) a).isLt hcard⟩
    have he : Function.Injective e := by
      intro a b hab
      apply (Fintype.equivFin ((i : Fin g) → A i)).injective
      apply Fin.ext
      exact congrArg (fun z : Fin s => z.val) hab
    refine ⟨(fun h j x => ∃ a, e a = h ∧ ∀ i, L i (a i) j (x i)), ?_⟩
    intro x
    constructor
    · intro hx
      have ha : ∀ i, ∃ a, ∀ j, L i a j (x j i) :=
        fun i => (cover_i i (fun j => x j i)).mp (hx i)
      choose a ha using ha
      exact ⟨e a, fun j => ⟨a, rfl, fun i => ha i j⟩⟩
    · rintro ⟨h, hh⟩
      obtain ⟨a, hea, _⟩ := hh ⟨0, hk⟩
      intro i
      apply (cover_i i (fun j => x j i)).mpr
      refine ⟨a i, ?_⟩
      intro j
      obtain ⟨b, heb, hb⟩ := hh j
      have hba : b = a := he (heb.trans hea.symm)
      simpa only [hba] using hb i


private def rowRep {k r c : Nat} (u : Fin r) (f : Fin c → Fin k)
    (j : Fin k) : Finset (Fin r × Fin c) :=
  Finset.univ.filter fun p => p.1 = u ∧ f p.2 = j

private lemma row_mix_cover {k r c : Nat} (u u' : Fin r)
    (f g : Fin c → Fin k) (sw : Fin k → Bool)
    (h : Local false (fun j => if sw j then rowRep u f j else rowRep u' g j)) :
    ∃ w, ∀ v, (w = u ∧ sw (f v) = true) ∨ (w = u' ∧ sw (g v) = false) := by
  classical
  change ∃ w, ∀ v, ∃ j, (w, v) ∈ (if sw j then rowRep u f j else rowRep u' g j) at h
  obtain ⟨w, hw⟩ := h
  refine ⟨w, fun v => ?_⟩
  obtain ⟨j, hj⟩ := hw v
  cases hs : sw j with
  | false =>
      have hp : w = u' ∧ g v = j := by simpa [hs, rowRep] using hj
      exact Or.inr ⟨hp.1, hp.2.symm ▸ hs⟩
  | true =>
      have hp : w = u ∧ f v = j := by simpa [hs, rowRep] using hj
      exact Or.inl ⟨hp.1, hp.2.symm ▸ hs⟩

private lemma row_mix_constant {k r c : Nat} (hc : 0 < c)
    (u u' : Fin r) (f g : Fin c → Fin k) (hne : u ≠ u')
    (h : ∀ sw : Fin k → Bool,
      Local false (fun j => if sw j then rowRep u f j else rowRep u' g j)) :
    ∃ j, ∀ v, f v = j := by
  classical
  let v₀ : Fin c := ⟨0, hc⟩
  obtain ⟨w, hw⟩ := row_mix_cover u u' f g (fun j => decide (j = g v₀))
    (h (fun j => decide (j = g v₀)))
  have hwu : w = u := by
    rcases hw v₀ with hh | hh
    · exact hh.1
    · simp at hh
  refine ⟨g v₀, fun v => ?_⟩
  rcases hw v with hh | hh
  · simpa using hh.2
  · exact False.elim (hne (hwu.symm.trans hh.1))

private lemma row_mix_same {k r c : Nat} (hc : 0 < c)
    (u : Fin r) (f g : Fin c → Fin k)
    (h : ∀ sw : Fin k → Bool,
      Local false (fun j => if sw j then rowRep u f j else rowRep u g j)) : f = g := by
  classical
  funext v
  obtain ⟨w, hw⟩ := row_mix_cover u u f g (fun j => decide (j = g v))
    (h (fun j => decide (j = g v)))
  rcases hw v with hh | hh
  · simpa using hh.2
  · simp at hh

private def falseData {k r c : Nat} (hr : 0 < r)
    (a : (Fin r × NC k c) ⊕ Fin k) : Fin r × (Fin c → Fin k) :=
  match a with
  | .inl (u, f) => (u, f.val)
  | .inr j => (⟨0, hr⟩, fun _ => j)

private def falseL {k r c : Nat} (a : (Fin r × NC k c) ⊕ Fin k)
    (j : Fin k) (s : Finset (Fin r × Fin c)) : Prop :=
  match a with
  | .inl (u, f) => ∀ v, f.val v = j → (u, v) ∈ s
  | .inr owner => j = owner → ∃ u, ∀ v, (u, v) ∈ s

private lemma false_package {k r c : Nat} (hr : 0 < r) (hc : 0 < c) :
    ∃ (L : ((Fin r × NC k c) ⊕ Fin k) → Fin k → Finset (Fin r × Fin c) → Prop)
      (rep : ((Fin r × NC k c) ⊕ Fin k) → Fin k → Finset (Fin r × Fin c)),
      (∀ x, Local false x ↔ ∃ a, ∀ j, L a j (x j)) ∧
      (∀ a, Local false (rep a)) ∧
      (∀ a a', (∀ sw : Fin k → Bool,
        Local false (fun j => if sw j then rep a j else rep a' j)) → a = a') := by
  classical
  let rep := fun a : (Fin r × NC k c) ⊕ Fin k =>
    rowRep (falseData hr a).1 (falseData hr a).2
  refine ⟨falseL, rep, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      change ∃ u, ∀ v, ∃ j, (u, v) ∈ x j at hx
      obtain ⟨u, hu⟩ := hx
      choose f hf using hu
      by_cases hconst : ∃ j, ∀ v, f v = j
      · obtain ⟨j, hj⟩ := hconst
        refine ⟨Sum.inr j, ?_⟩
        intro owner heq
        subst owner
        exact ⟨u, fun v => hj v ▸ hf v⟩
      · refine ⟨Sum.inl (u, ⟨f, hconst⟩), ?_⟩
        intro j v hv
        exact hv ▸ hf v
    · rintro ⟨a, ha⟩
      cases a with
      | inl a =>
          rcases a with ⟨u, f⟩
          exact ⟨u, fun v => ⟨f.val v, ha (f.val v) v rfl⟩⟩
      | inr j =>
          obtain ⟨u, hu⟩ := ha j rfl
          exact ⟨u, fun v => ⟨j, hu v⟩⟩
  · intro a
    refine ⟨(falseData hr a).1, fun v => ⟨(falseData hr a).2 v, ?_⟩⟩
    simp [rep, rowRep]
  · intro a a' h
    have hh : ∀ sw : Fin k → Bool,
        Local false (fun j => if sw j then
          rowRep (falseData hr a).1 (falseData hr a).2 j
          else rowRep (falseData hr a').1 (falseData hr a').2 j) := h
    have hrev : ∀ sw : Fin k → Bool,
        Local false (fun j => if sw j then
          rowRep (falseData hr a').1 (falseData hr a').2 j
          else rowRep (falseData hr a).1 (falseData hr a).2 j) := by
      intro sw
      have ht := hh (fun j => !(sw j))
      have heq :
          (fun j => if !(sw j) then
            rowRep (falseData hr a).1 (falseData hr a).2 j
            else rowRep (falseData hr a').1 (falseData hr a').2 j) =
          (fun j => if sw j then
            rowRep (falseData hr a').1 (falseData hr a').2 j
            else rowRep (falseData hr a).1 (falseData hr a).2 j) := by
        funext j
        cases sw j <;> rfl
      rw [heq] at ht
      exact ht
    have hu : (falseData hr a).1 = (falseData hr a').1 := by
      by_contra hne
      have hf := row_mix_constant hc _ _ _ _ hne hh
      have hg := row_mix_constant hc _ _ _ _ (Ne.symm hne) hrev
      cases a with
      | inl a => exact a.2.property hf
      | inr j =>
          cases a' with
          | inl a' => exact a'.2.property hg
          | inr j' => exact hne rfl
    have hf : (falseData hr a).2 = (falseData hr a').2 := by
      apply row_mix_same hc (falseData hr a).1
      simpa only [hu] using hh
    cases a with
    | inl a =>
        cases a' with
        | inl a' =>
            apply congrArg Sum.inl
            apply Prod.ext
            · exact hu
            · apply Subtype.ext
              exact hf
        | inr j =>
            exact False.elim (a.2.property ⟨j, fun v => congrFun hf v⟩)
    | inr j =>
        cases a' with
        | inl a' =>
            exact False.elim (a'.2.property ⟨j, fun v => (congrFun hf v).symm⟩)
        | inr j' =>
            exact congrArg Sum.inr (congrFun hf ⟨0, hc⟩)

private def fullRep {k r c : Nat} (f : Fin r × Fin c → Fin k)
    (j : Fin k) : Finset (Fin r × Fin c) := Finset.univ.filter fun p => f p = j

lemma local_package {k r c : Nat} (b : Bool) (_hk : 2 ≤ k) (hr : 0 < r) (hc : 0 < c) :
    ∃ (L : Cert k r c b → Fin k → Finset (Fin r × Fin c) → Prop)
      (rep : Cert k r c b → Fin k → Finset (Fin r × Fin c)),
      (∀ x, Local b x ↔ ∃ a, ∀ j, L a j (x j)) ∧
      (∀ a, Local b (rep a)) ∧
      (∀ a a', (∀ sw : Fin k → Bool,
        Local b (fun j => if sw j then rep a j else rep a' j)) → a = a') := by
  classical
  cases b with
  | false => exact false_package hr hc
  | true =>
      change ∃ (L : (Fin r × Fin c → Fin k) → Fin k → Finset (Fin r × Fin c) → Prop)
        (rep : (Fin r × Fin c → Fin k) → Fin k → Finset (Fin r × Fin c)), _
      refine ⟨(fun f j s => ∀ p, f p = j → p ∈ s), fullRep, ?_, ?_, ?_⟩
      · intro x
        constructor
        · intro hx
          change ∀ u v, ∃ j, (u, v) ∈ x j at hx
          choose f hf using hx
          exact ⟨fun p => f p.1 p.2, fun j p hp => hp ▸ hf p.1 p.2⟩
        · rintro ⟨f, hf⟩
          exact fun u v => ⟨f (u, v), hf _ _ rfl⟩
      · intro f u v
        exact ⟨f (u, v), by simp [fullRep]⟩
      · intro f g h
        funext p
        have ht := h (fun j => decide (j = g p))
        obtain ⟨j, hj⟩ := ht p.1 p.2
        cases hs : decide (j = g p) with
        | false =>
            have hp : g p = j := by simpa [hs, fullRep] using hj
            simp [hp] at hs
        | true =>
            have hp : f p = j := by simpa [hs, fullRep] using hj
            have hg : j = g p := by simpa using hs
            exact hp.trans hg

end PEqualNP.Outside.L_pcx_517

theorem PEqualNP.Outside.L_pcx_517 :
∀ (k g : Nat) (rows cols : Fin g → Nat) (full : Fin g → Bool),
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
      ↔ Q ≤ s := by
  classical
  intro k g rows cols full hk hpos
  dsimp only
  let A := fun i : Fin g => PEqualNP.Outside.L_pcx_517.Cert k (rows i) (cols i) (full i)
  letI : ∀ i, Fintype (A i) := fun i =>
    PEqualNP.Outside.L_pcx_517.certFintype k (rows i) (cols i) (full i)
  choose L rep hcov hacc hsep using fun i : Fin g =>
    PEqualNP.Outside.L_pcx_517.local_package (k := k) (r := rows i) (c := cols i) (full i) hk (hpos i).1 (hpos i).2
  have hcard : ∀ i, Fintype.card (A i) =
      if full i then k^(rows i*cols i) else rows i*(k^cols i-k)+k := by
    intro i
    rw [← Nat.card_eq_fintype_card]
    exact PEqualNP.Outside.L_pcx_517.card_cert k (rows i) (cols i) (full i) (hpos i).2
  simpa only [PEqualNP.Outside.L_pcx_517.Local, hcard] using
    PEqualNP.Outside.L_pcx_517.product_cover k g (by omega) rows cols full A L rep hcov hacc hsep
