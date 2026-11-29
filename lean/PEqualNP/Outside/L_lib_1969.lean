import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1969

open PEqualNP.CircuitLowerBounds

/- Straight line programs -/

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (x : List Bool) : List Bool := gs.foldl step x

def OKg (I j : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 ∧
    ∀ i ∈ g.inputs, i < I + j

def WF (I : ℕ) (gs : List Gate) : Prop := ∀ j (h : j < gs.length), OKg I j gs[j]

def Ext (I k : ℕ) (gs gs' : List Gate) : Prop :=
  WF I gs' ∧ gs <+: gs' ∧ gs'.length ≤ gs.length + k

lemma W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [W]
  | cons g gs ih =>
    have := ih (step x g)
    simp only [W, List.foldl_cons] at this ⊢
    rw [this]; simp [step]; omega

lemma W_prefix (gs ext : List Gate) (x : List Bool) : W gs x <+: W (gs ++ ext) x := by
  have key : ∀ (e : List Gate) (y : List Bool), y <+: e.foldl step y := by
    intro e
    induction e with
    | nil => intro y; simp
    | cons g e ih =>
      intro y
      exact (List.prefix_append y _).trans (ih (step y g))
  simp only [W, List.foldl_append]
  exact key ext _

lemma getD_prefix {l l' : List Bool} (h : l <+: l') {i : ℕ} (hi : i < l.length) :
    l'.getD i false = l.getD i false := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

section
variable {α : Type} (I : ℕ) (enc : α → List Bool)

def Sig (gs : List Gate) (w : ℕ) (f : α → Bool) : Prop :=
  w < I + gs.length ∧ ∀ a, (W gs (enc a)).getD w false = f a

def Has (gs : List Gate) (f : α → Bool) : Prop := ∃ w, Sig I enc gs w f

variable {I enc}

lemma Sig.mono (hlen : ∀ a, (enc a).length = I) {gs gs' : List Gate} {w : ℕ} {f : α → Bool}
    (h : Sig I enc gs w f) (p : gs <+: gs') : Sig I enc gs' w f := by
  obtain ⟨t, rfl⟩ := p
  refine ⟨?_, fun a => ?_⟩
  · have := h.1; rw [List.length_append]; omega
  · rw [getD_prefix (W_prefix gs t (enc a)) (by rw [W_length, hlen]; exact h.1)]
    exact h.2 a

lemma Has.mono (hlen : ∀ a, (enc a).length = I) {gs gs' : List Gate} {f : α → Bool}
    (h : Has I enc gs f) (p : gs <+: gs') : Has I enc gs' f := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.mono hlen p⟩

lemma Has.congr {gs : List Gate} {f f' : α → Bool} (h : Has I enc gs f) (e : ∀ a, f a = f' a) :
    Has I enc gs f' := by
  have : f = f' := funext e
  exact this ▸ h

lemma Ext.refl {gs : List Gate} (h : WF I gs) (k : ℕ) : Ext I k gs gs :=
  ⟨h, List.prefix_refl _, by omega⟩

lemma Ext.trans {a b c : ℕ} {g1 g2 g3 : List Gate} (h : Ext I a g1 g2) (h' : Ext I b g2 g3)
    (hc : a + b ≤ c) : Ext I c g1 g3 :=
  ⟨h'.1, h.2.1.trans h'.2.1, by have := h.2.2; have := h'.2.2; omega⟩

lemma Ext.le {a c : ℕ} {g1 g2 : List Gate} (h : Ext I a g1 g2) (hc : a ≤ c) : Ext I c g1 g2 :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

lemma gate (hlen : ∀ a, (enc a).length = I) {gs : List Gate} (hw : WF I gs) (g : Gate)
    (hg : OKg I gs.length g) :
    ∃ gs', Ext I 1 gs gs' ∧
      Has I enc gs' (fun a => g.op.eval (g.inputs.map fun i => (W gs (enc a)).getD i false)) := by
  refine ⟨gs ++ [g], ⟨?_, List.prefix_append _ _, by simp⟩, I + gs.length, by simp, fun a => ?_⟩
  · intro j hj
    rw [List.getElem_append]
    split
    · rename_i h; exact hw j h
    · have : j = gs.length := by simp at hj; omega
      subst this
      simpa using hg
  · have : W (gs ++ [g]) (enc a) = step (W gs (enc a)) g := by simp [W]
    rw [this]
    have hl : (W gs (enc a)).length = I + gs.length := by rw [W_length, hlen]
    simp [step, List.getD_eq_getElem?_getD, hl]

lemma and2 (hlen : ∀ a, (enc a).length = I) {gs : List Gate} (hw : WF I gs) {f h : α → Bool}
    (hf : Has I enc gs f) (hh : Has I enc gs h) :
    ∃ gs', Ext I 1 gs gs' ∧ Has I enc gs' (fun a => f a && h a) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hh
  obtain ⟨gs', e, r⟩ := gate hlen hw ⟨GateOp.and, [u, v]⟩
    ⟨Or.inl rfl, by simp, by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl
      exacts [hu.1, hv.1]⟩
  refine ⟨gs', e, r.congr fun a => ?_⟩
  simp only [GateOp.eval, List.map_cons, List.map_nil, hu.2, hv.2]
  simp

lemma or2 (hlen : ∀ a, (enc a).length = I) {gs : List Gate} (hw : WF I gs) {f h : α → Bool}
    (hf : Has I enc gs f) (hh : Has I enc gs h) :
    ∃ gs', Ext I 1 gs gs' ∧ Has I enc gs' (fun a => f a || h a) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hh
  obtain ⟨gs', e, r⟩ := gate hlen hw ⟨GateOp.or, [u, v]⟩
    ⟨Or.inr (Or.inl rfl), by simp, by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl
      exacts [hu.1, hv.1]⟩
  refine ⟨gs', e, r.congr fun a => ?_⟩
  simp only [GateOp.eval, List.map_cons, List.map_nil, hu.2, hv.2]
  simp

lemma not1 (hlen : ∀ a, (enc a).length = I) {gs : List Gate} (hw : WF I gs) {f : α → Bool}
    (hf : Has I enc gs f) :
    ∃ gs', Ext I 1 gs gs' ∧ Has I enc gs' (fun a => !f a) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨gs', e, r⟩ := gate hlen hw ⟨GateOp.not, [u]⟩
    ⟨Or.inr (Or.inr rfl), by simp, by
      intro i hi
      simp at hi
      subst hi
      exact hu.1⟩
  refine ⟨gs', e, r.congr fun a => ?_⟩
  simp only [GateOp.eval, List.map_cons, List.map_nil, hu.2]
  simp

lemma many (hlen : ∀ a, (enc a).length = I) {ι : Type} (F : ι → α → Bool) (k : ℕ)
    (gs0 : List Gate)
    (step1 : ∀ i gs, WF I gs → gs0 <+: gs → ∃ gs', Ext I k gs gs' ∧ Has I enc gs' (F i))
    (s : Finset ι) (hw : WF I gs0) :
    ∃ gs', Ext I (k * s.card) gs0 gs' ∧ ∀ i ∈ s, Has I enc gs' (F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨gs0, Ext.refl hw _, by simp⟩
  | insert i s hi ih =>
    obtain ⟨g1, e1, h1⟩ := ih
    obtain ⟨g2, e2, h2⟩ := step1 i g1 e1.1 e1.2.1
    refine ⟨g2, e1.trans e2 (by rw [Finset.card_insert_of_notMem hi, Nat.mul_add]; omega), ?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h2
    · exact (h1 j hj).mono hlen e2.2.1

lemma manyAll (hlen : ∀ a, (enc a).length = I) {ι : Type} [Fintype ι] (F : ι → α → Bool)
    (k : ℕ) (gs0 : List Gate)
    (step1 : ∀ i gs, WF I gs → gs0 <+: gs → ∃ gs', Ext I k gs gs' ∧ Has I enc gs' (F i))
    (hw : WF I gs0) :
    ∃ gs', Ext I (k * Fintype.card ι) gs0 gs' ∧ ∀ i, Has I enc gs' (F i) := by
  obtain ⟨g, e, h⟩ := many hlen F k gs0 step1 Finset.univ hw
  exact ⟨g, e, fun i => h i (Finset.mem_univ i)⟩

end

/- Two satisfiability -/

section
variable {L : Type} [Finite L] (ng : L → L) (E : L → L → Prop)

def Model (S : L → Prop) : Prop :=
  (∀ x y, E x y → S x → S y) ∧ ∀ x, S (ng x) ↔ ¬ S x

variable {ng E}

lemma Model.reach {S : L → Prop} (h : Model ng E S) {x y : L}
    (r : Relation.ReflTransGen E x y) (hx : S x) : S y := by
  induction r with
  | refl => exact hx
  | tail _ e ih => exact h.1 _ _ e ih

lemma contra (nn : ∀ x, ng (ng x) = x) (cp : ∀ x y, E x y → E (ng y) (ng x)) {x y : L}
    (r : Relation.ReflTransGen E x y) : Relation.ReflTransGen E (ng y) (ng x) := by
  induction r with
  | refl => exact .refl
  | tail _ e ih => exact .head (cp _ _ e) ih

lemma model_exists (nn : ∀ x, ng (ng x) = x) (ne : ∀ x, ng x ≠ x)
    (cp : ∀ x y, E x y → E (ng y) (ng x))
    (H : ∀ x, ¬(Relation.ReflTransGen E x (ng x) ∧ Relation.ReflTransGen E (ng x) x)) :
    ∃ S, Model ng E S := by
  classical
  let good : Set (Set L) := {S | (∀ x y, E x y → x ∈ S → y ∈ S) ∧ ∀ x, x ∈ S → ng x ∉ S}
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨S, hS⟩ := (Set.toFinite good).exists_maximal hne
  have hc := hS.1.1
  have hk := hS.1.2
  have total : ∀ x, x ∈ S ∨ ng x ∈ S := by
    intro x
    by_contra hx
    rw [not_or] at hx
    have pick : ∃ l, l ∉ S ∧ ng l ∉ S ∧ ¬ Relation.ReflTransGen E l (ng l) := by
      by_cases h : Relation.ReflTransGen E x (ng x)
      · refine ⟨ng x, hx.2, by rw [nn]; exact hx.1, fun h' => ?_⟩
        rw [nn] at h'
        exact H x ⟨h, h'⟩
      · exact ⟨x, hx.1, hx.2, h⟩
    obtain ⟨l, l1, l2, l3⟩ := pick
    have closedS : ∀ a b, Relation.ReflTransGen E a b → a ∈ S → b ∈ S := by
      intro a b r ha
      induction r with
      | refl => exact ha
      | tail _ e ih => exact hc _ _ e ih
    let T : Set L := S ∪ {y | Relation.ReflTransGen E l y}
    have hT : T ∈ good := by
      constructor
      · intro a b e ha
        rcases ha with ha | ha
        · exact Or.inl (hc a b e ha)
        · exact Or.inr (Relation.ReflTransGen.tail ha e)
      · intro a ha hb
        have mix : ∀ z, z ∈ S → Relation.ReflTransGen E l (ng z) → False := by
          intro z hz r
          have r' := contra nn cp r
          rw [nn] at r'
          exact l2 (closedS _ _ r' hz)
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact hk a ha hb
        · exact mix a ha hb
        · exact mix (ng a) hb (by rw [nn]; exact ha)
        · have r' := contra nn cp (show Relation.ReflTransGen E l (ng a) from hb)
          rw [nn] at r'
          exact l3 (Relation.ReflTransGen.trans ha r')
    have : T ⊆ S := hS.2 hT Set.subset_union_left
    exact l1 (this (Or.inr Relation.ReflTransGen.refl))
  refine ⟨fun x => x ∈ S, hc, fun x => ⟨fun h h' => hk x h' h, fun h => ?_⟩⟩
  rcases total x with h' | h'
  · exact absurd h' h
  · exact h'

lemma pinned (nn : ∀ x, ng (ng x) = x) (ne : ∀ x, ng x ≠ x)
    (cp : ∀ x y, E x y → E (ng y) (ng x)) (l m : L) :
    (∃ S, Model ng E S ∧ S l ∧ S m) ↔
      (∀ x, ¬(Relation.ReflTransGen E x (ng x) ∧ Relation.ReflTransGen E (ng x) x)) ∧
      ¬ Relation.ReflTransGen E l (ng l) ∧ ¬ Relation.ReflTransGen E m (ng m) ∧
      ¬ Relation.ReflTransGen E l (ng m) := by
  classical
  constructor
  · rintro ⟨S, hS, hl, hm⟩
    have no : ∀ a b, S a → S b → ¬ Relation.ReflTransGen E a (ng b) := fun a b ha hb r =>
      (hS.2 b).1 (hS.reach r ha) hb
    refine ⟨fun x h => ?_, no l l hl hl, no m m hm hm, no l m hl hm⟩
    by_cases hx : S x
    · exact (hS.2 x).1 (hS.reach h.1 hx) hx
    · exact hx (hS.reach h.2 ((hS.2 x).2 hx))
  · rintro ⟨H, h1, h2, h3⟩
    obtain ⟨σ, hσ⟩ := model_exists nn ne cp H
    let P : L → Prop := fun y => Relation.ReflTransGen E l y ∨ Relation.ReflTransGen E m y
    have Pcl : ∀ x y, E x y → P x → P y := by
      intro x y e h
      rcases h with h | h
      · exact Or.inl (h.tail e)
      · exact Or.inr (h.tail e)
    have Pk : ∀ x, P x → ¬ P (ng x) := by
      intro x hx hy
      have cr : ∀ a b : L, Relation.ReflTransGen E a x → Relation.ReflTransGen E b (ng x) →
          Relation.ReflTransGen E a (ng b) := by
        intro a b r s
        have s' := contra nn cp s
        rw [nn] at s'
        exact r.trans s'
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact h1 (cr l l hx hy)
      · exact h3 (cr l m hx hy)
      · have := contra nn cp (cr m l hx hy)
        rw [nn] at this
        exact h3 this
      · exact h2 (cr m m hx hy)
    refine ⟨fun x => P x ∨ (¬ P (ng x) ∧ σ x), ⟨?_, ?_⟩, Or.inl (Or.inl .refl),
      Or.inl (Or.inr .refl)⟩
    · intro x y e h
      rcases h with h | ⟨h, s⟩
      · exact Or.inl (Pcl x y e h)
      · by_cases hy : P y
        · exact Or.inl hy
        · refine Or.inr ⟨fun hn => h (Pcl _ _ (cp x y e) hn), hσ.1 x y e s⟩
    · intro x
      show P (ng x) ∨ (¬ P (ng (ng x)) ∧ σ (ng x)) ↔ ¬ (P x ∨ (¬ P (ng x) ∧ σ x))
      rw [nn, hσ.2]
      have k := Pk x
      tauto

end

/- The clause system -/

abbrev Lit (n : ℕ) := Fin n × Fin 3 × Bool

variable {n : ℕ}

def ng (l : Lit n) : Lit n := (l.1, l.2.1, !l.2.2)

lemma ng_ng (l : Lit n) : ng (ng l) = l := by
  simp [ng]

lemma ng_ne (l : Lit n) : ng l ≠ l := by
  intro h
  have := congrArg (fun p : Lit n => p.2.2) h
  simp [ng] at this

def excl (g : Fin n → Fin 3) (A : Fin n → Fin 3 → Bool) (v : Fin n) (e : Fin 3) : Bool :=
  !A v e || (decide (∀ c, A v c = true) && decide (g v = e))

def third (c d : Fin 3) : Fin 3 := -(c + d)

lemma third_spec : ∀ c d e : Fin 3, c ≠ d → (e = third c d ↔ e ≠ c ∧ e ≠ d) := by
  unfold third; decide

lemma others : ∀ e : Fin 3, ∃ c d : Fin 3, c ≠ d ∧ third c d = e ∧
    ∀ x : Fin 3, x ≠ e → x = c ∨ x = d := by
  unfold third; decide

open Classical in
noncomputable def cl (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (A : Fin n → Fin 3 → Bool) (p q : Lit n) : Bool :=
  if p.2.2 = false ∧ q.2.2 = false then
    if p.1 = q.1 then
      if p.2.1 = q.2.1 then excl g A p.1 p.2.1 || decide (edge p.1 q.1) else true
    else decide (p.2.1 = q.2.1 ∧ edge p.1 q.1)
  else if p.2.2 = true ∧ q.2.2 = true ∧ p.1 = q.1 ∧ p.2.1 ≠ q.2.1 then
    excl g A p.1 (third p.2.1 q.2.1)
  else false

def Ed (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3) (A : Fin n → Fin 3 → Bool)
    (x y : Lit n) : Prop :=
  cl edge g A (ng x) y = true ∨ cl edge g A y (ng x) = true

lemma Ed_cp (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3) (A : Fin n → Fin 3 → Bool)
    (x y : Lit n) (h : Ed edge g A x y) : Ed edge g A (ng y) (ng x) := by
  unfold Ed at *
  rw [ng_ng]
  exact h.symm

def Fits (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3) (A : Fin n → Fin 3 → Bool)
    (f : Fin n → Fin 3) : Prop :=
  (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, excl g A v (f v) = false

lemma model_of_fits (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (A : Fin n → Fin 3 → Bool) (f : Fin n → Fin 3) (hf : Fits edge g A f) :
    Model ng (Ed edge g A) (fun l : Lit n => decide (f l.1 = l.2.1) = l.2.2) := by
  classical
  have hn : ∀ x : Lit n, (decide (f (ng x).1 = (ng x).2.1) = (ng x).2.2) ↔
      ¬ (decide (f x.1 = x.2.1) = x.2.2) := by
    intro x
    obtain ⟨v, c, s⟩ := x
    cases s <;> simp [ng]
  have sat : ∀ p q : Lit n, cl edge g A p q = true →
      (decide (f p.1 = p.2.1) = p.2.2) ∨ (decide (f q.1 = q.2.1) = q.2.2) := by
    rintro ⟨u, c, s⟩ ⟨v, d, t⟩ h
    unfold cl at h
    dsimp only at h ⊢
    split_ifs at h with h1 h2 h3 h4
    · obtain ⟨rfl, rfl⟩ := h1
      subst h2 h3
      simp only [decide_eq_false_iff_not]
      by_cases hc : f u = c
      · rcases Bool.or_eq_true_iff.1 h with h | h
        · have := hf.2 u
          rw [hc, h] at this
          exact absurd this (by simp)
        · exact absurd rfl (hf.1 u u (of_decide_eq_true h))
      · exact Or.inl hc
    · obtain ⟨rfl, rfl⟩ := h1
      subst h2
      simp only [decide_eq_false_iff_not]
      by_cases hc : f u = c
      · exact Or.inr (fun hd => h3 (hc.symm.trans hd))
      · exact Or.inl hc
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, he⟩ := of_decide_eq_true h
      simp only [decide_eq_false_iff_not]
      by_cases hc : f u = c
      · exact Or.inr (fun hd => hf.1 u v he (hc.trans hd.symm))
      · exact Or.inl hc
    · obtain ⟨rfl, rfl, rfl, hcd⟩ := h4
      simp only [decide_eq_true_eq]
      by_contra hc
      rw [not_or] at hc
      have : f u = third c d := (third_spec c d (f u) hcd).2 hc
      have hx := hf.2 u
      rw [this, h] at hx
      exact absurd hx (by simp)
  refine ⟨fun x y e hx => ?_, hn⟩
  rcases e with e | e
  · rcases sat _ _ e with h | h
    · exact absurd hx ((hn x).1 h)
    · exact h
  · rcases sat _ _ e with h | h
    · exact h
    · exact absurd hx ((hn x).1 h)

lemma fits_of_model (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (A : Fin n → Fin 3 → Bool) (S : Lit n → Prop) (hS : Model ng (Ed edge g A) S) :
    ∃ f, Fits edge g A f ∧ ∀ v c, S (v, c, true) → f v = c := by
  classical
  have sat : ∀ p q : Lit n, cl edge g A p q = true → S p ∨ S q := by
    intro p q h
    by_cases hp : S p
    · exact Or.inl hp
    · refine Or.inr (hS.1 (ng p) q (Or.inl ?_) ((hS.2 p).2 hp))
      rw [ng_ng]; exact h
  have fl : ∀ v c, S (v, c, false) ↔ ¬ S (v, c, true) := fun v c => hS.2 (v, c, true)
  have ex : ∀ v, ∃ e, excl g A v e = true := by
    intro v
    by_cases h : ∀ c, A v c = true
    · exact ⟨g v, by simp [excl, h]⟩
    · obtain ⟨c, hc⟩ := not_forall.1 h
      exact ⟨c, by simp [excl, Bool.eq_false_iff.2 hc]⟩
  have one : ∀ v, ∃ c, S (v, c, true) := by
    intro v
    obtain ⟨e, he⟩ := ex v
    obtain ⟨c, d, hcd, ht, _⟩ := others e
    have : cl edge g A (v, c, true) (v, d, true) = true := by
      simp [cl, hcd, ht, he]
    rcases sat _ _ this with h | h
    exacts [⟨c, h⟩, ⟨d, h⟩]
  choose f hf using one
  have uniq : ∀ v c, S (v, c, true) → f v = c := by
    intro v c hc
    by_contra hne
    have : cl edge g A (v, f v, false) (v, c, false) = true := by
      simp [cl, hne]
    rcases sat _ _ this with h | h
    · exact (fl _ _).1 h (hf v)
    · exact (fl _ _).1 h hc
  refine ⟨f, ⟨fun u v he heq => ?_, fun v => ?_⟩, uniq⟩
  · have : cl edge g A (u, f u, false) (v, f u, false) = true := by
      by_cases huv : u = v
      · subst huv; simp [cl, he]
      · simp [cl, huv, he]
    rcases sat _ _ this with h | h
    · exact (fl _ _).1 h (hf u)
    · rw [heq] at h
      exact (fl _ _).1 h (hf v)
  · by_contra h
    rw [Bool.not_eq_false] at h
    have : cl edge g A (v, f v, false) (v, f v, false) = true := by
      simp [cl, h]
    rcases sat _ _ this with h | h <;> exact (fl _ _).1 h (hf v)

open Classical in
noncomputable def satg (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (A : Fin n → Fin 3 → Bool) : Bool :=
  !decide (∃ x : Lit n, Relation.ReflTransGen (Ed edge g A) x (ng x) ∧
    Relation.ReflTransGen (Ed edge g A) (ng x) x)

open Classical in
noncomputable def reachb (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (A : Fin n → Fin 3 → Bool) (x y : Lit n) : Bool :=
  decide (Relation.ReflTransGen (Ed edge g A) x y)

noncomputable def tapg (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (A : Fin n → Fin 3 → Bool) (u : Fin n) (a : Fin 3) (v : Fin n) (b : Fin 3) : Bool :=
  ((satg edge g A && !reachb edge g A (u, a, true) (ng (u, a, true))) &&
    !reachb edge g A (v, b, true) (ng (v, b, true))) &&
    !reachb edge g A (u, a, true) (ng (v, b, true))

lemma tapg_iff (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (A : Fin n → Fin 3 → Bool) (u : Fin n) (a : Fin 3) (v : Fin n) (b : Fin 3) :
    tapg edge g A u a v b = true ↔ ∃ f, Fits edge g A f ∧ f u = a ∧ f v = b := by
  have P := pinned (ng := ng) (E := Ed edge g A) ng_ng ng_ne (Ed_cp edge g A)
    (u, a, true) (v, b, true)
  have e : tapg edge g A u a v b = true ↔
      ∃ S, Model ng (Ed edge g A) S ∧ S (u, a, true) ∧ S (v, b, true) := by
    rw [P]
    simp [tapg, satg, reachb, and_assoc]
  rw [e]
  constructor
  · rintro ⟨S, hS, h1, h2⟩
    obtain ⟨f, hf, hu⟩ := fits_of_model edge g A S hS
    exact ⟨f, hf, hu _ _ h1, hu _ _ h2⟩
  · rintro ⟨f, hf, h1, h2⟩
    exact ⟨_, model_of_fits edge g A f hf, by simp [h1], by simp [h2]⟩

lemma satg_iff (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (A : Fin n → Fin 3 → Bool) : satg edge g A = true ↔ ∃ f, Fits edge g A f := by
  constructor
  · intro h
    simp only [satg, Bool.not_eq_true', decide_eq_false_iff_not, not_exists] at h
    obtain ⟨S, hS⟩ := model_exists (ng := ng) (E := Ed edge g A) ng_ng ng_ne (Ed_cp edge g A) h
    obtain ⟨f, hf, _⟩ := fits_of_model edge g A S hS
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    have M := model_of_fits edge g A f hf
    simp only [satg, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
    intro x h
    by_cases hx : decide (f x.1 = x.2.1) = x.2.2
    · exact (M.2 x).1 (M.reach h.1 hx) hx
    · exact hx (M.reach h.2 ((M.2 x).2 hx))

/- The circuit of one branch -/

section
variable {α : Type} {I : ℕ} {enc : α → List Bool}

lemma closure (hlen : ∀ a, (enc a).length = I) {V : Type} [Fintype V]
    (E : α → V → V → Prop) (gs : List Gate) (hw : WF I gs) (R0 : α → V → V → Bool)
    (h0 : ∀ x y, Has I enc gs (fun a => R0 a x y))
    (hr : ∀ a x, R0 a x x = true)
    (he : ∀ a x y, E a x y → R0 a x y = true)
    (hs : ∀ a x y, R0 a x y = true → Relation.ReflTransGen (E a) x y)
    (l : List V) :
    ∃ (gs' : List Gate) (R : α → V → V → Bool), Ext I (l.length * (2 * (Fintype.card V * Fintype.card V))) gs gs' ∧
      (∀ x y, Has I enc gs' (fun a => R a x y)) ∧
      (∀ a x y, R0 a x y = true → R a x y = true) ∧
      (∀ a x y, R a x y = true → Relation.ReflTransGen (E a) x y) ∧
      (∀ a k, k ∈ l → ∀ x y, R a x k = true → R a k y = true → R a x y = true) := by
  induction l with
  | nil =>
    exact ⟨gs, R0, Ext.refl hw _, h0, fun _ _ _ h => h, hs, by simp⟩
  | cons t l ih =>
    obtain ⟨g1, R, e1, h1, hmono, hsound, hcl⟩ := ih
    let R' : α → V → V → Bool := fun a x y => R a x y || (R a x t && R a t y)
    have one : ∀ (p : V × V) g, WF I g → g1 <+: g →
        ∃ g', Ext I 2 g g' ∧ Has I enc g' (fun a => R' a p.1 p.2) := by
      intro p g hg pre
      obtain ⟨g2, e2, r2⟩ := and2 hlen hg ((h1 p.1 t).mono hlen pre) ((h1 t p.2).mono hlen pre)
      obtain ⟨g3, e3, r3⟩ := or2 hlen e2.1 ((h1 p.1 p.2).mono hlen (pre.trans e2.2.1)) r2
      exact ⟨g3, e2.trans e3 (by omega), r3⟩
    obtain ⟨g2, e2, h2⟩ := manyAll hlen (fun p : V × V => fun a => R' a p.1 p.2) 2 g1 one e1.1
    refine ⟨g2, R', e1.trans e2 ?_, fun x y => h2 (x, y), ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, List.length_cons, Nat.add_mul, Nat.one_mul]
    · intro a x y h
      simp [R', hmono a x y h]
    · intro a x y h
      simp only [R', Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · exact hsound a x y h
      · exact (hsound a _ _ h.1).trans (hsound a _ _ h.2)
    · intro a k hk x y p q
      simp only [R', Bool.or_eq_true, Bool.and_eq_true] at p q ⊢
      rcases List.mem_cons.1 hk with rfl | hk
      · have p' : R a x k = true := by
          rcases p with p | p
          exacts [p, p.1]
        have q' : R a k y = true := by
          rcases q with q | q
          exacts [q, q.2]
        exact Or.inr ⟨p', q'⟩
      · have c := hcl a k hk
        rcases p with p | p <;> rcases q with q | q
        · exact Or.inl (c _ _ p q)
        · exact Or.inr ⟨c _ _ p q.1, q.2⟩
        · exact Or.inr ⟨p.1, c _ _ p.2 q⟩
        · exact Or.inr ⟨p.1, q.2⟩

end

lemma branch {I : ℕ} {enc : (Fin n → Fin 3 → Bool) → List Bool}
    (hlen : ∀ a, (enc a).length = I) (edge : Fin n → Fin n → Prop) (g : Fin n → Fin 3)
    (gs : List Gate) (hw : WF I gs)
    (hA : ∀ v c, Has I enc gs (fun A => A v c))
    (hF : Has I enc gs (fun _ => false)) (hT : Has I enc gs (fun _ => true)) :
    ∃ gs', Ext I (510 * (n+1)^3) gs gs' ∧ Has I enc gs' (satg edge g) ∧
      ∀ q : Fin n × Fin 3 × Fin n × Fin 3,
        Has I enc gs' (fun A => tapg edge g A q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  classical
  -- excluded colours
  have exs : ∀ (p : Fin n × Fin 3) h, WF I h → gs <+: h →
      ∃ h', Ext I 5 h h' ∧ Has I enc h' (fun A => excl g A p.1 p.2) := by
    rintro ⟨v, e⟩ h hh pre
    obtain ⟨h1, e1, r1⟩ := and2 hlen hh ((hA v 0).mono hlen pre) ((hA v 1).mono hlen pre)
    obtain ⟨h2, e2, r2⟩ := and2 hlen e1.1 r1 ((hA v 2).mono hlen (pre.trans e1.2.1))
    have p2 := (pre.trans e1.2.1).trans e2.2.1
    have hc : Has I enc h2 (fun _ => decide (g v = e)) := by
      by_cases hg : g v = e
      · exact (hT.mono hlen p2).congr (by simp [hg])
      · exact (hF.mono hlen p2).congr (by simp [hg])
    obtain ⟨h3, e3, r3⟩ := and2 hlen e2.1 r2 hc
    obtain ⟨h4, e4, r4⟩ := not1 hlen e3.1 ((hA v e).mono hlen (p2.trans e3.2.1))
    obtain ⟨h5, e5, r5⟩ := or2 hlen e4.1 r4 (r3.mono hlen e4.2.1)
    refine ⟨h5, (((e1.trans e2 (le_refl _)).trans e3 (le_refl _)).trans e4 (le_refl _)).trans e5
      (le_refl _), r5.congr fun A => ?_⟩
    have : (A v 0 && A v 1 && A v 2) = decide (∀ c, A v c = true) := by
      rw [Bool.eq_iff_iff]
      simp [Fin.forall_fin_succ, and_assoc]
    simp only [excl, this]
  obtain ⟨g1, e1, h1⟩ := manyAll hlen (fun p : Fin n × Fin 3 => fun A => excl g A p.1 p.2)
    5 gs exs hw
  have F1 := hF.mono hlen e1.2.1
  have T1 := hT.mono hlen e1.2.1
  have clh : ∀ p q : Lit n, Has I enc g1 (fun A => cl edge g A p q) := by
    intro p q
    unfold cl
    by_cases c1 : p.2.2 = false ∧ q.2.2 = false
    · simp only [if_pos c1]
      by_cases c2 : p.1 = q.1
      · simp only [if_pos c2]
        by_cases c3 : p.2.1 = q.2.1
        · simp only [if_pos c3]
          by_cases c4 : edge p.1 q.1
          · exact T1.congr (by simp [c4])
          · exact (h1 (p.1, p.2.1)).congr (by simp [c4])
        · simp only [if_neg c3]
          exact T1
      · simp only [if_neg c2]
        by_cases c3 : p.2.1 = q.2.1 ∧ edge p.1 q.1
        · exact T1.congr (by simp [c3])
        · exact F1.congr (fun _ => (decide_eq_false c3).symm)
    · simp only [if_neg c1]
      by_cases c2 : p.2.2 = true ∧ q.2.2 = true ∧ p.1 = q.1 ∧ p.2.1 ≠ q.2.1
      · simp only [if_pos c2]
        exact h1 (p.1, third p.2.1 q.2.1)
      · simp only [if_neg c2]
        exact F1
  let R0 : (Fin n → Fin 3 → Bool) → Lit n → Lit n → Bool := fun A x y =>
    decide (x = y) || (cl edge g A (ng x) y || cl edge g A y (ng x))
  have r0s : ∀ (p : Lit n × Lit n) h, WF I h → g1 <+: h →
      ∃ h', Ext I 1 h h' ∧ Has I enc h' (fun A => R0 A p.1 p.2) := by
    rintro ⟨x, y⟩ h hh pre
    by_cases c : x = y
    · exact ⟨h, Ext.refl hh _, (T1.mono hlen pre).congr (by simp [R0, c])⟩
    · obtain ⟨h', e', r'⟩ := or2 hlen hh ((clh (ng x) y).mono hlen pre)
        ((clh y (ng x)).mono hlen pre)
      exact ⟨h', e', r'.congr (by simp [R0, c])⟩
  obtain ⟨g2, e2, h2⟩ := manyAll hlen (fun p : Lit n × Lit n => fun A => R0 A p.1 p.2)
    1 g1 r0s e1.1
  obtain ⟨g3, R, e3, h3, hmono, hsound, hcl⟩ := closure hlen (V := Lit n)
    (fun A => Ed edge g A) g2 e2.1 R0 (fun x y => h2 (x, y))
    (by intro a x; simp [R0])
    (by
      intro a x y h
      simp only [R0, Bool.or_eq_true]
      exact Or.inr h)
    (by
      intro a x y h
      simp only [R0, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · exact .refl
      · exact .single h)
    (Finset.univ : Finset (Lit n)).toList
  have Req : ∀ a x y, R a x y = reachb edge g a x y := by
    intro a x y
    rw [Bool.eq_iff_iff]
    simp only [reachb, decide_eq_true_eq]
    refine ⟨hsound a x y, fun r => ?_⟩
    induction r with
    | refl => exact hmono a x x (by simp [R0])
    | @tail b c _ e ih =>
      refine hcl a b (by simp) x c ih (hmono a b c ?_)
      simp only [R0, Bool.or_eq_true]
      exact Or.inr e
  have reach3 : ∀ x y : Lit n, Has I enc g3 (fun a => reachb edge g a x y) :=
    fun x y => (h3 x y).congr (fun a => Req a x y)
  have F3 := (F1.mono hlen e2.2.1).mono hlen e3.2.1
  -- inconsistency flag
  have bads : ∀ (x : Lit n) h, WF I h → g3 <+: h → ∃ h', Ext I 1 h h' ∧
      Has I enc h' (fun a => reachb edge g a x (ng x) && reachb edge g a (ng x) x) := by
    intro x h hh pre
    exact and2 hlen hh ((reach3 _ _).mono hlen pre) ((reach3 _ _).mono hlen pre)
  obtain ⟨g4, e4, h4⟩ := manyAll hlen
    (fun x : Lit n => fun a => reachb edge g a x (ng x) && reachb edge g a (ng x) x)
    1 g3 bads e3.1
  have ors : ∀ l : List (Lit n), ∃ g5, Ext I l.length g4 g5 ∧ Has I enc g5
      (fun a => l.any (fun x => reachb edge g a x (ng x) && reachb edge g a (ng x) x)) := by
    intro l
    induction l with
    | nil => exact ⟨g4, Ext.refl e4.1 _, (F3.mono hlen e4.2.1).congr (by simp)⟩
    | cons x l ih =>
      obtain ⟨g5, e5, r5⟩ := ih
      obtain ⟨g6, e6, r6⟩ := or2 hlen e5.1 ((h4 x).mono hlen e5.2.1) r5
      exact ⟨g6, e5.trans e6 (by simp), r6.congr (by simp [List.any_cons])⟩
  obtain ⟨g5, e5, r5⟩ := ors (Finset.univ : Finset (Lit n)).toList
  obtain ⟨g6, e6, r6⟩ := not1 hlen e5.1 r5
  have sat6 : Has I enc g6 (satg edge g) := by
    refine r6.congr fun a => ?_
    unfold satg
    congr 1
    rw [Bool.eq_iff_iff]
    simp [reachb]
  have p36 : g3 <+: g6 := (e4.2.1.trans e5.2.1).trans e6.2.1
  have taps : ∀ (q : Fin n × Fin 3 × Fin n × Fin 3) h, WF I h → g6 <+: h →
      ∃ h', Ext I 6 h h' ∧
        Has I enc h' (fun A => tapg edge g A q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    rintro ⟨u, a, v, b⟩ h hh pre
    have p3 := p36.trans pre
    obtain ⟨k1, f1, s1⟩ := not1 hlen hh
      ((reach3 (u, a, true) (ng (u, a, true))).mono hlen p3)
    obtain ⟨k2, f2, s2⟩ := and2 hlen f1.1 ((sat6.mono hlen pre).mono hlen f1.2.1) s1
    have p32 := (p3.trans f1.2.1).trans f2.2.1
    obtain ⟨k3, f3, s3⟩ := not1 hlen f2.1
      ((reach3 (v, b, true) (ng (v, b, true))).mono hlen p32)
    obtain ⟨k4, f4, s4⟩ := and2 hlen f3.1 (s2.mono hlen f3.2.1) s3
    have p34 := (p32.trans f3.2.1).trans f4.2.1
    obtain ⟨k5, f5, s5⟩ := not1 hlen f4.1
      ((reach3 (u, a, true) (ng (v, b, true))).mono hlen p34)
    obtain ⟨k6, f6, s6⟩ := and2 hlen f5.1 (s4.mono hlen f5.2.1) s5
    exact ⟨k6, ((((f1.trans f2 (le_refl _)).trans f3 (le_refl _)).trans f4 (le_refl _)).trans f5
      (le_refl _)).trans f6 (le_refl _), s6⟩
  obtain ⟨g7, e7, h7⟩ := manyAll hlen
    (fun q : Fin n × Fin 3 × Fin n × Fin 3 => fun A => tapg edge g A q.1 q.2.1 q.2.2.1 q.2.2.2)
    6 g6 taps e6.1
  refine ⟨g7, ?_, sat6.mono hlen e7.2.1, h7⟩
  have E := (((((e1.trans e2 (le_refl _)).trans e3 (le_refl _)).trans e4 (le_refl _)).trans e5
    (le_refl _)).trans e6 (le_refl _)).trans e7 (le_refl _)
  refine E.le ?_
  have cL : Fintype.card (Lit n) = 6 * n := by
    simp [Fintype.card_prod]; ring
  have c3 : Fintype.card (Fin n × Fin 3) = 3 * n := by
    simp [Fintype.card_prod]; ring
  have cq : Fintype.card (Fin n × Fin 3 × Fin n × Fin 3) = 9 * (n * n) := by
    simp [Fintype.card_prod]; ring
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod (Lit n) (Lit n), cL, c3, cq]
  ring_nf
  omega

/- The covering family -/

lemma family (n r K : ℕ) (hK : K = (2*n+1) * ((3^r + 2^r - 1) / 2^r)) :
    ∃ G : Fin K → Fin n → Fin 3, ∀ h : Fin n → Fin 3, ∀ T : Finset (Fin n), T.card ≤ r →
      ∃ k, ∀ v ∈ T, G k v ≠ h v := by
  classical
  set M := (3^r + 2^r - 1) / 2^r with hM
  have h2 : 0 < 2^r := by positivity
  have hMge : 3^r ≤ M * 2^r := by
    have a := Nat.div_add_mod (3^r + 2^r - 1) (2^r)
    have b := Nat.mod_lt (3^r + 2^r - 1) h2
    rw [← hM, Nat.mul_comm] at a
    omega
  -- the maps that hit a partial prescription
  let bad : (Fin n → Option (Fin 3)) → Finset (Fin n → Fin 3) := fun p =>
    Finset.univ.filter (fun g => ∃ v, p v = some (g v))
  let dom : (Fin n → Option (Fin 3)) → Finset (Fin n) := fun p =>
    Finset.univ.filter (fun v => p v ≠ none)
  let P := (Finset.univ : Finset (Fin n → Option (Fin 3))).filter (fun p => (dom p).card ≤ r)
  have hbad : ∀ p ∈ P, (bad p).card * 3^r + 2^r * 3^n ≤ 3^n * 3^r := by
    intro p hp
    have hd : (dom p).card ≤ r := (Finset.mem_filter.1 hp).2
    let good := Fintype.piFinset (fun v => Finset.univ.filter (fun c : Fin 3 => p v ≠ some c))
    have split : (bad p).card + good.card = 3^n := by
      have e : good = Finset.univ.filter (fun g : Fin n → Fin 3 => ¬ ∃ v, p v = some (g v)) := by
        ext g
        simp [good, Fintype.mem_piFinset]
      rw [e]
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Fin 3))) (fun g => ∃ v, p v = some (g v))
      simpa [bad] using this
    have gc : good.card = ∏ v : Fin n, (if v ∈ dom p then 2 else 3) := by
      rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl (fun v _ => ?_)
      rcases hv : p v with _ | c
      · simp [dom, hv]
      · have : (Finset.univ.filter (fun d : Fin 3 => some c ≠ some d)) = Finset.univ.erase c := by
          ext d
          simp [eq_comm]
        rw [this]
        simp [dom, hv]
    have low : 2^r * 3^n ≤ good.card * 3^r := by
      set d := (dom p).card with hdd
      have hdn : d ≤ n := by
        have := Finset.card_le_univ (dom p)
        simpa using this
      have val : good.card = 2^d * 3^(n-d) := by
        rw [gc, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have a : Finset.univ.filter (fun v => v ∈ dom p) = dom p := by
          ext v; simp
        have b : Finset.univ.filter (fun v => v ∉ dom p) = (dom p)ᶜ := by
          ext v; simp
        rw [a, b, Finset.card_compl, Fintype.card_fin]
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hd
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hdn
      have hs3 : 2^s ≤ 3^s := Nat.pow_le_pow_left (by omega) s
      have ht' : n - d = t := by omega
      rw [val, ht', hs, ht]
      simp only [pow_add]
      calc 2^d * 2^s * (3^d * 3^t) = (2^d * 3^t * 3^d) * 2^s := by ring
        _ ≤ (2^d * 3^t * 3^d) * 3^s := Nat.mul_le_mul_left _ hs3
        _ = 2^d * 3^t * (3^d * 3^s) := by ring
    calc (bad p).card * 3^r + 2^r * 3^n ≤ (bad p).card * 3^r + good.card * 3^r := by omega
      _ = 3^n * 3^r := by rw [← Nat.add_mul, split]
  -- raising to the power M halves
  have half : ∀ p ∈ P, 2 * (bad p).card ^ M ≤ (3^n)^M := by
    intro p hp
    set b := (bad p).card
    have key := hbad p hp
    have bern : ∀ m : ℕ, b^m * (3^r)^m + m * (2^r * 3^n) * (b * 3^r)^(m-1) ≤ (3^n * 3^r)^m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have step1 : (b * 3^r)^(m+1) + (m+1) * (2^r * 3^n) * (b * 3^r)^m ≤
            (b * 3^r + 2^r * 3^n) * ((b * 3^r)^m + m * (2^r * 3^n) * (b * 3^r)^(m-1)) := by
          have shift : m * (b * 3^r)^(m-1) * (b * 3^r) = m * (b * 3^r)^m := by
            cases m with
            | zero => simp
            | succ j => rw [Nat.add_sub_cancel, pow_succ _ j]; ring
          have : (b * 3^r + 2^r * 3^n) * ((b * 3^r)^m + m * (2^r * 3^n) * (b * 3^r)^(m-1)) =
              (b * 3^r)^(m+1) + (m+1) * (2^r * 3^n) * (b * 3^r)^m +
                (2^r * 3^n) * (m * (2^r * 3^n) * (b * 3^r)^(m-1)) := by
            have : (b * 3^r) * (m * (2^r * 3^n) * (b * 3^r)^(m-1)) =
                (2^r * 3^n) * (m * (b * 3^r)^m) := by
              rw [← shift]; ring
            rw [Nat.add_mul, Nat.mul_add (b * 3^r), this, pow_succ (b * 3^r) m]
            ring
          omega
        rw [Nat.add_sub_cancel, ← mul_pow, pow_succ (3^n * 3^r), Nat.mul_comm ((3^n * 3^r)^m)]
        rw [← mul_pow] at ih
        exact step1.trans (Nat.mul_le_mul key ih)
    have main := bern M
    have hM1 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h, Nat.zero_mul] at hMge
        have : 0 < 3^r := by positivity
        omega
      · exact h
    have second : b^M * (3^r)^M ≤ M * (2^r * 3^n) * (b * 3^r)^(M-1) := by
      have e : b^M * (3^r)^M = (b * 3^r) * (b * 3^r)^(M-1) := by
        rw [← mul_pow, ← pow_succ']
        congr 1
        omega
      rw [e]
      refine Nat.mul_le_mul_right _ ?_
      have : b ≤ 3^n := by
        have := Finset.card_le_univ (bad p)
        simpa [b] using this
      calc b * 3^r ≤ 3^n * (M * 2^r) := Nat.mul_le_mul this hMge
        _ = M * (2^r * 3^n) := by ring
    have tot : (2 * b^M) * (3^r)^M ≤ (3^n)^M * (3^r)^M := by
      rw [← mul_pow (3^n)]
      have : (2 * b^M) * (3^r)^M = b^M * (3^r)^M + b^M * (3^r)^M := by ring
      omega
    exact Nat.le_of_mul_le_mul_right tot (by positivity)
  have powK : ∀ p ∈ P, 2 * 4^n * (bad p).card ^ K ≤ 3^(n*K) := by
    intro p hp
    have h := Nat.pow_le_pow_left (half p hp) (2*n+1)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
    have e1 : M * (2*n+1) = K := by rw [hK, Nat.mul_comm]
    have e2 : 2^(2*n+1) = 2 * 4^n := by
      rw [pow_succ, pow_mul]; norm_num [Nat.mul_comm]
    rw [e1, e2] at h
    exact h
  let Bad := P.biUnion (fun p => Fintype.piFinset (fun _ : Fin K => bad p))
  have small : Bad.card < 3^(n*K) := by
    have a : Bad.card ≤ ∑ p ∈ P, (bad p).card ^ K := by
      refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
      simp [Fintype.card_piFinset]
    have b : 2 * 4^n * Bad.card ≤ P.card * 3^(n*K) := by
      refine (Nat.mul_le_mul_left _ a).trans ?_
      rw [Finset.mul_sum]
      have := Finset.sum_le_card_nsmul P (fun p => 2 * 4^n * (bad p).card ^ K) _ powK
      simpa using this
    have c : P.card ≤ 4^n := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      simp
    have d : (2 * Bad.card) * 4^n ≤ 3^(n*K) * 4^n := by
      have := b.trans (Nat.mul_le_mul_right _ c)
      calc (2 * Bad.card) * 4^n = 2 * 4^n * Bad.card := by ring
        _ ≤ 4^n * 3^(n*K) := this
        _ = 3^(n*K) * 4^n := by ring
    have f := Nat.le_of_mul_le_mul_right d (by positivity)
    have : 0 < 3^(n*K) := by positivity
    omega
  have : ∃ G : Fin K → Fin n → Fin 3, G ∉ Bad := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    have : Bad = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ] at small
    simp [← pow_mul] at small
  obtain ⟨G, hG⟩ := this
  refine ⟨G, fun h T hT => ?_⟩
  let p : Fin n → Option (Fin 3) := fun v => if v ∈ T then some (h v) else none
  have hp : p ∈ P := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have : dom p = T := by
      ext v
      by_cases hv : v ∈ T <;> simp [dom, p, hv]
    rw [this]; exact hT
  by_contra hc
  apply hG
  refine Finset.mem_biUnion.2 ⟨p, hp, Fintype.mem_piFinset.2 fun k => ?_⟩
  obtain ⟨v, hv⟩ := not_forall.1 (not_exists.1 hc k)
  obtain ⟨hvT, hv⟩ := Classical.not_imp.1 hv
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, v, ?_⟩
  simp only [p, if_pos hvT]
  rw [not_not.1 hv]

/- The input encoding -/

lemma block_get (A : Fin n → Fin 3 → Bool) (l : List (Fin n)) (t : List Bool) (i : ℕ)
    (hi : i < l.length) (c : Fin 3) :
    (l.flatMap (fun v => List.ofFn (A v)) ++ t).getD (3*i+c.val) false = A l[i] c := by
  induction l generalizing i with
  | nil => simp at hi
  | cons v l ih =>
    rw [List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by simp)]
      fin_cases c <;> rfl
    | succ i =>
      rw [List.getElem?_append_right (by simp; omega)]
      have : 3*(i+1)+c.val - (List.ofFn (A v)).length = 3*i+c.val := by simp; omega
      rw [this, ← List.getD_eq_getElem?_getD, ih i (by simpa using hi)]
      simp

lemma block_len (A : Fin n → Fin 3 → Bool) (l : List (Fin n)) :
    (l.flatMap (fun v => List.ofFn (A v))).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons v l ih => simp [List.flatMap_cons, ih]; omega

def enc (A : Fin n → Fin 3 → Bool) : List Bool :=
  ((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false,true]

lemma enc_len (A : Fin n → Fin 3 → Bool) : (enc A).length = 3*n+2 := by
  rw [enc, List.length_append, block_len, List.length_finRange]
  rfl

lemma main (n r : ℕ) (edge : Fin n → Fin n → Prop) :
    ∃ (C : Circuit) (tap : Fin n → Fin 3 → Fin n → Fin 3 → ℕ),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*n+2) C ∧
      C.size ≤ 10000 * ((3^r + 2^r - 1) / 2^r) * (n+1)^4 ∧ C.output < 3*n+2 + C.size ∧
      (∀ u a v b, tap u a v b < 3*n+2 + C.size) ∧
      ∀ A : Fin n → Fin 3 → Bool,
        (∀ T : Finset (Fin n), (∀ v, v ∈ T ↔ ∀ c, A v c = true) → T.card ≤ r) →
        ((C.wires (enc A)).getD C.output false = true ↔
          ∃ f : Fin n → Fin 3, (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true) ∧
        ∀ u a v b, ((C.wires (enc A)).getD (tap u a v b) false = true ↔
          ∃ f : Fin n → Fin 3, ((∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true) ∧
            f u = a ∧ f v = b) := by
  classical
  set M := (3^r + 2^r - 1) / 2^r with hM
  set K := (2*n+1) * M with hK
  obtain ⟨G, hG⟩ := family n r K (by rw [hK, hM])
  have hlen : ∀ A : Fin n → Fin 3 → Bool, (enc A).length = 3*n+2 := enc_len
  have wf0 : WF (3*n+2) [] := fun j h => by simp at h
  have hA : ∀ v c, Has (3*n+2) enc [] (fun A : Fin n → Fin 3 → Bool => A v c) := by
    intro v c
    refine ⟨3*v.val+c.val, by have := v.isLt; have := c.isLt; simp; omega, fun A => ?_⟩
    have := block_get A (List.finRange n) [false,true] v.val (by simp) c
    simpa [W, enc] using this
  have hconst : ∀ (j : ℕ) (b : Bool), j < 2 → [false,true].getD j false = b →
      Has (3*n+2) enc [] (fun _ : Fin n → Fin 3 → Bool => b) := by
    intro j b hj hb
    refine ⟨3*n+j, by simp; omega, fun A => ?_⟩
    have l : ((List.finRange n).flatMap (fun v => List.ofFn (A v))).length = 3*n := by
      rw [block_len, List.length_finRange]
    simp only [W, List.foldl_nil, enc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact hb
  have hF := hconst 0 false (by omega) rfl
  have hT := hconst 1 true (by omega) rfl
  let Q := Fin n × Fin 3 × Fin n × Fin 3
  have build : ∀ l : List (Fin K), ∃ gs, Ext (3*n+2) (l.length * (520 * (n+1)^3)) [] gs ∧
      Has (3*n+2) enc gs (fun A => l.any (fun k => satg edge (G k) A)) ∧
      ∀ q : Q, Has (3*n+2) enc gs
        (fun A => l.any (fun k => tapg edge (G k) A q.1 q.2.1 q.2.2.1 q.2.2.2)) := by
    intro l
    induction l with
    | nil =>
      exact ⟨[], Ext.refl wf0 _, hF.congr (by simp), fun q => hF.congr (by simp)⟩
    | cons k l ih =>
      obtain ⟨g1, e1, s1, t1⟩ := ih
      have pre := e1.2.1
      obtain ⟨g2, e2, s2, t2⟩ := branch hlen edge (G k) g1 e1.1
        (fun v c => (hA v c).mono hlen pre) (hF.mono hlen pre) (hT.mono hlen pre)
      obtain ⟨g3, e3, s3⟩ := or2 hlen e2.1 s2 (s1.mono hlen e2.2.1)
      have ors : ∀ (q : Q) h, WF (3*n+2) h → g3 <+: h → ∃ h', Ext (3*n+2) 1 h h' ∧
          Has (3*n+2) enc h' (fun A => tapg edge (G k) A q.1 q.2.1 q.2.2.1 q.2.2.2 ||
            l.any (fun k => tapg edge (G k) A q.1 q.2.1 q.2.2.1 q.2.2.2)) := by
        intro q h hh p
        have p2 := e3.2.1.trans p
        exact or2 hlen hh ((t2 q).mono hlen p2) (((t1 q).mono hlen e2.2.1).mono hlen p2)
      obtain ⟨g4, e4, s4⟩ := manyAll hlen
        (fun q : Q => fun A => tapg edge (G k) A q.1 q.2.1 q.2.2.1 q.2.2.2 ||
          l.any (fun k => tapg edge (G k) A q.1 q.2.1 q.2.2.1 q.2.2.2)) 1 g3 ors e3.1
      refine ⟨g4, ?_, (s3.mono hlen e4.2.1).congr (by simp [List.any_cons]),
        fun q => (s4 q).congr (by simp [List.any_cons])⟩
      have E := ((e1.trans e2 (le_refl _)).trans e3 (le_refl _)).trans e4 (le_refl _)
      refine E.le ?_
      have cq : Fintype.card Q = 9 * (n * n) := by
        simp [Q, Fintype.card_prod]; ring
      have small : 9 * (n*n) + 1 ≤ 10 * (n+1)^3 := by
        ring_nf
        omega
      rw [cq, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨gs, e, ⟨out, hout⟩, ht⟩ := build (List.finRange K)
  choose tp htp using ht
  refine ⟨⟨gs, out⟩, fun u a v b => tp (u, a, v, b), ?_, ?_, ?_, hout.1,
    fun u a v b => (htp (u, a, v, b)).1, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hg
    obtain ⟨a, b, _⟩ := e.1 j hj
    refine ⟨?_, b⟩
    simpa using a
  · intro j hj i hi
    change j < gs.length at hj
    have : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, out⟩ j = gs[j] := by
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, hj]
    rw [this] at hi
    exact (e.1 j hj).2.2 i hi
  · have h := e.2.2
    simp only [List.length_nil, Nat.zero_add, List.length_finRange] at h
    refine h.trans ?_
    have a : K ≤ 2 * (n+1) * M := by
      rw [hK]; exact Nat.mul_le_mul_right _ (by omega)
    calc K * (520 * (n+1)^3) ≤ (2 * (n+1) * M) * (520 * (n+1)^3) := Nat.mul_le_mul_right _ a
      _ = 1040 * (M * (n+1)^4) := by ring
      _ ≤ 10000 * (M * (n+1)^4) := Nat.mul_le_mul_right _ (by omega)
      _ = 10000 * M * (n+1)^4 := by ring
  · intro A hfull
    -- a coloring survives some branch
    have surv : ∀ f : Fin n → Fin 3, (∀ u v, edge u v → f u ≠ f v) → (∀ v, A v (f v) = true) →
        ∃ k, Fits edge (G k) A f := by
      intro f h1 h2
      let T := Finset.univ.filter (fun v => ∀ c, A v c = true)
      obtain ⟨k, hk⟩ := hG f T (hfull T (by simp [T]))
      refine ⟨k, h1, fun v => ?_⟩
      unfold excl
      rw [h2 v]
      by_cases hv : ∀ c, A v c = true
      · have := hk v (by simpa [T] using hv)
        simp [this]
      · simp [hv]
    have back : ∀ k f, Fits edge (G k) A f →
        (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true := by
      intro k f h
      refine ⟨h.1, fun v => ?_⟩
      have := h.2 v
      unfold excl at this
      rw [Bool.or_eq_false_iff] at this
      simpa using this.1
    refine ⟨?_, fun u a v b => ?_⟩
    · change (W gs (enc A)).getD out false = true ↔ _
      rw [hout.2 A, List.any_eq_true]
      constructor
      · rintro ⟨k, _, h⟩
        obtain ⟨f, hf⟩ := (satg_iff edge (G k) A).1 h
        exact ⟨f, back k f hf⟩
      · rintro ⟨f, h1, h2⟩
        obtain ⟨k, hk⟩ := surv f h1 h2
        exact ⟨k, List.mem_finRange k, (satg_iff edge (G k) A).2 ⟨f, hk⟩⟩
    · change (W gs (enc A)).getD (tp (u, a, v, b)) false = true ↔ _
      rw [(htp (u, a, v, b)).2 A, List.any_eq_true]
      constructor
      · rintro ⟨k, _, h⟩
        obtain ⟨f, hf, hu⟩ := (tapg_iff edge (G k) A u a v b).1 h
        exact ⟨f, back k f hf, hu⟩
      · rintro ⟨f, ⟨h1, h2⟩, hu⟩
        obtain ⟨k, hk⟩ := surv f h1 h2
        exact ⟨k, List.mem_finRange k, (tapg_iff edge (G k) A u a v b).2 ⟨f, hk, hu⟩⟩

end PEqualNP.Outside.L_lib_1969

theorem PEqualNP.Outside.L_lib_1969 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n r : Nat) (edge : Fin n → Fin n → Prop),
  let M := (3^r + 2^r - 1) / 2^r
  let I := 3*n+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin n → Fin 3 → Fin n → Fin 3 → Nat),
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.size ≤ 10000*M*(n+1)^4 ∧ C.output < I+C.size ∧
    (∀ u a v b, tap u a v b < I+C.size) ∧
    ∀ A : Fin n → Fin 3 → Bool,
      ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, A v c = true)).card ≤ r →
      let ws := C.wires (((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false,true])
      let fits := fun (f : Fin n → Fin 3) =>
        (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true
      (ws.getD C.output false = true ↔ ∃ f, fits f) ∧
      ∀ u a v b, (ws.getD (tap u a v b) false = true ↔ ∃ f, fits f ∧ f u = a ∧ f v = b) := by
  intro n r edge M I
  obtain ⟨C, tap, h1, h2, h3, h4, h5, h6⟩ := PEqualNP.Outside.L_lib_1969.main n r edge
  refine ⟨C, tap, h1, h2, h3, h4, h5, fun A hA => ?_⟩
  refine h6 A (fun T hT => ?_)
  convert hA using 2
  ext v
  simp [hT]
