import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_pcx_517

def accB (k r c : Nat) (full : Bool) (y : Fin k → Finset (Fin r × Fin c)) : Prop :=
  let denied := fun u : Fin r => ∀ v : Fin c, ∃ j : Fin k, (u, v) ∈ y j
  if full then ∀ u, denied u else ∃ u, denied u

def BlockSpec (k r c : Nat) (full : Bool) (n : Nat) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (R : I → Fin k → Finset (Fin r × Fin c) → Prop)
    (F : I → Fin k → Finset (Fin r × Fin c)),
    Fintype.card I = n ∧ (∀ y, accB k r c full y ↔ ∃ a, ∀ j, R a j (y j)) ∧
    (∀ a, accB k r c full (F a)) ∧
    (∀ a b, a ≠ b → ∃ S : Fin k → Bool, ¬ accB k r c full (fun j => if S j then F a j else F b j))

def NC (k c : Nat) (f : Fin c → Fin k) : Prop := ¬ ∃ j, ∀ v, f v = j

theorem spec_true (k r c : Nat) : BlockSpec k r c true (k ^ (r * c)) := by
  refine ⟨Fin r × Fin c → Fin k, inferInstance, fun f j y => ∀ p, f p = j → p ∈ y,
    fun f j => Finset.univ.filter (fun p => f p = j), ?_, ?_, ?_, ?_⟩
  · simp [Fintype.card_fun]
  · intro y
    simp only [accB, if_true]
    constructor
    · intro h
      choose g hg using fun p : Fin r × Fin c => h p.1 p.2
      exact ⟨g, fun j p hp => hp ▸ hg p⟩
    · rintro ⟨f, hf⟩ u v
      exact ⟨f (u, v), hf _ _ rfl⟩
  · intro f
    simp only [accB, if_true]
    intro u v
    exact ⟨f (u, v), by simp⟩
  · intro f f' hne
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    refine ⟨fun j => decide (j = f' p), ?_⟩
    simp only [accB, if_true]
    intro h
    obtain ⟨j, hj⟩ := h p.1 p.2
    by_cases hjj : j = f' p
    · simp [hjj] at hj; exact hp hj
    · simp [hjj] at hj
      exact hjj hj.symm

theorem spec_false (k r c : Nat) (hk : 2 ≤ k) (hr : 0 < r) (hc : 0 < c) :
    BlockSpec k r c false (r * (k ^ c - k) + k) := by
  classical
  let u0 : Fin r := ⟨0, hr⟩
  let v0 : Fin c := ⟨0, hc⟩
  refine ⟨Fin k ⊕ (Fin r × {f : Fin c → Fin k // NC k c f}), inferInstance,
    fun a j y => match a with
      | Sum.inl j0 => j = j0 → ∃ u, ∀ v, (u, v) ∈ y
      | Sum.inr (u, f) => ∀ v, f.1 v = j → (u, v) ∈ y,
    fun a j => match a with
      | Sum.inl j0 => if j = j0 then Finset.univ.filter (fun p => p.1 = u0) else ∅
      | Sum.inr (u, f) => Finset.univ.filter (fun p => p.1 = u ∧ f.1 p.2 = j),
    ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod]
    have h1 : Fintype.card {f : Fin c → Fin k // ∃ j, ∀ v, f v = j} = k := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter (fun f : Fin c → Fin k => ∃ j, ∀ v, f v = j))
          = Finset.univ.image (fun j : Fin k => fun _ : Fin c => j) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j, funext fun v => (hj v).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨j, fun v => rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun a b h => congrFun h v0)]
      simp
    have h2 : Fintype.card {f : Fin c → Fin k // NC k c f} = k ^ c - k := by
      unfold NC
      rw [Fintype.card_subtype_compl, h1]
      simp [Fintype.card_fun]
    rw [h2]
    simp [add_comm]
  · intro y
    simp only [accB, Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨u, hu⟩
      choose g hg using hu
      by_cases hcn : ∃ j, ∀ v, g v = j
      · obtain ⟨j0, hj0⟩ := hcn
        refine ⟨Sum.inl j0, fun j hj => ?_⟩
        subst hj
        exact ⟨u, fun v => by have := hg v; rwa [hj0 v] at this⟩
      · refine ⟨Sum.inr (u, ⟨g, hcn⟩), fun j v hv => ?_⟩
        subst hv
        exact hg v
    · rintro ⟨a, ha⟩
      rcases a with j0 | ⟨u, f⟩
      · obtain ⟨u, hu⟩ := ha j0 rfl
        exact ⟨u, fun v => ⟨j0, hu v⟩⟩
      · exact ⟨u, fun v => ⟨f.1 v, ha _ v rfl⟩⟩
  · intro a
    simp only [accB, Bool.false_eq_true, if_false]
    rcases a with j0 | ⟨u, f⟩
    · exact ⟨u0, fun v => ⟨j0, by simp⟩⟩
    · exact ⟨u, fun v => ⟨f.1 v, by simp⟩⟩
  · intro a b hab
    have hnc : ∀ f : {f : Fin c → Fin k // NC k c f}, ∀ j, ∃ v, f.1 v ≠ j := by
      intro f j
      by_contra h
      push_neg at h
      exact f.2 ⟨j, h⟩
    simp only [accB, Bool.false_eq_true, if_false, not_exists, not_forall]
    rcases a with j0 | ⟨u, f⟩ <;> rcases b with j1 | ⟨u', f'⟩
    · have hne : j0 ≠ j1 := fun h => hab (h ▸ rfl)
      refine ⟨fun j => decide (j ≠ j0), fun x => ⟨v0, fun j => ?_⟩⟩
      by_cases hj : j = j0
      · subst hj; simp [hne]
      · simp [hj]
    · obtain ⟨v, hv⟩ := hnc f' j0
      refine ⟨fun j => decide (j ≠ j0), fun x => ⟨v, fun j => ?_⟩⟩
      by_cases hj : j = j0
      · subst hj; simp [hv]
      · simp [hj]
    · obtain ⟨v, hv⟩ := hnc f j1
      refine ⟨fun j => decide (j = j1), fun x => ⟨v, fun j => ?_⟩⟩
      by_cases hj : j = j1
      · subst hj; simp [hv]
      · simp [hj]
    · have hvs : ∃ vs : Fin c, u = u' → f.1 vs ≠ f'.1 vs := by
        by_cases huu : u = u'
        · subst huu
          have hff : f ≠ f' := fun h => hab (h ▸ rfl)
          obtain ⟨vs, hvs⟩ := Function.ne_iff.mp (fun h => hff (Subtype.ext h))
          exact ⟨vs, fun _ => hvs⟩
        · exact ⟨v0, fun h => absurd h huu⟩
      obtain ⟨vs, hvs⟩ := hvs
      refine ⟨fun j => decide (j = f'.1 vs), fun x => ?_⟩
      by_cases hx : x = u ∧ u ≠ u'
      · obtain ⟨hx1, hx2⟩ := hx
        subst hx1
        obtain ⟨v, hv⟩ := hnc f (f'.1 vs)
        refine ⟨v, fun j => ?_⟩
        by_cases hj : j = f'.1 vs
        · subst hj; simp [hv]
        · simp [hj, hx2]
      · refine ⟨vs, fun j => ?_⟩
        by_cases hj : j = f'.1 vs
        · subst hj
          simp only [decide_true, if_true, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro hxu
          subst hxu
          exact hvs (by by_contra h; exact hx ⟨rfl, h⟩)
        · simp only [hj, decide_false, Bool.false_eq_true, if_false, Finset.mem_filter,
            Finset.mem_univ, true_and, not_and]
          intro _ h
          exact hj h.symm


theorem block_spec (k r c : Nat) (hk : 2 ≤ k) (hr : 0 < r) (hc : 0 < c) (full : Bool) :
    BlockSpec k r c full (if full then k ^ (r * c) else r * (k ^ c - k) + k) := by
  cases full
  · simpa using spec_false k r c hk hr hc
  · simpa using spec_true k r c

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
  intro k g rows cols full hk hpos X accepts Q s
  classical
  have spec : ∀ i, PEqualNP.Outside.L_pcx_517.BlockSpec k (rows i) (cols i) (full i)
      (if full i then k ^ (rows i * cols i) else rows i * (k ^ cols i - k) + k) :=
    fun i => PEqualNP.Outside.L_pcx_517.block_spec k (rows i) (cols i) hk (hpos i).1 (hpos i).2 (full i)
  choose I hI R F hcard hacc hFacc hFool using spec
  letI : ∀ i, Fintype (I i) := hI
  have hQ : Q = Fintype.card ((i : Fin g) → I i) := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl (fun i _ => (hcard i).symm)
  have hiff : ∀ x : Fin k → X, accepts x ↔ ∀ i, PEqualNP.Outside.L_pcx_517.accB k (rows i) (cols i)
      (full i) (fun j => x j i) := fun x => Iff.rfl
  rw [hQ]
  constructor
  · rintro ⟨P, hP⟩
    let Fa : ((i : Fin g) → I i) → Fin k → X := fun a j i => F i (a i) j
    have hFa : ∀ a, accepts (Fa a) := fun a => (hiff _).2 fun i => hFacc i (a i)
    have : ∀ a, ∃ h, ∀ j, P h j (Fa a j) := fun a => (hP _).1 (hFa a)
    choose h hh using this
    have hinj : Function.Injective h := by
      intro a b hab
      by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      obtain ⟨S, hS⟩ := hFool i (a i) (b i) hi
      have hm : ∀ j, P (h a) j ((fun j => if S j then Fa a j else Fa b j) j) := by
        intro j
        by_cases hj : S j
        · simp only [hj, if_true]; exact hh a j
        · simp only [hj]; rw [hab]; exact hh b j
      have hacc' := (hiff _).1 ((hP _).2 ⟨h a, hm⟩) i
      apply hS
      have e : (fun j => (fun j => if S j then Fa a j else Fa b j) j i)
          = fun j => if S j then F i (a i) j else F i (b i) j := by
        funext j; by_cases hj : S j <;> simp [hj, Fa]
      rw [e] at hacc'
      exact hacc'
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective h hinj
  · intro hle
    have hle' : Fintype.card ((i : Fin g) → I i) ≤ Fintype.card (Fin s) := by
      rw [Fintype.card_fin]; exact hle
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle'
    refine ⟨fun h j y => ∃ a, e a = h ∧ ∀ i, R i (a i) j (y i), fun x => ?_⟩
    rw [hiff]
    constructor
    · intro hx
      have : ∀ i, ∃ a, ∀ j, R i a j (x j i) := fun i => (hacc i _).1 (hx i)
      choose a ha using this
      exact ⟨e a, fun j => ⟨a, rfl, fun i => ha i j⟩⟩
    · rintro ⟨h, hh⟩ i
      obtain ⟨a0, ha0, -⟩ := hh ⟨0, by omega⟩
      refine (hacc i _).2 ⟨a0 i, fun j => ?_⟩
      obtain ⟨a1, ha1, hr⟩ := hh j
      have : a1 = a0 := e.injective (ha1.trans ha0.symm)
      subst this
      exact hr i
