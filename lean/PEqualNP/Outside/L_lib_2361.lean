import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2361

open Finset Relation

universe u v

namespace HallMarriageTheorem

variable {ι : Type u} {α : Type v} [DecidableEq α] {t : ι → Finset α}

section Fintype

variable [Fintype ι]

theorem hall_cond_of_erase {x : ι} (a : α)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t))
    (s' : Finset { x' : ι | x' ≠ x }) : #s' ≤ #(s'.biUnion fun x' => (t x').erase a) := by
  have := Classical.decEq ι
  specialize ha (s'.image fun z => z.1)
  rw [image_nonempty, Finset.card_image_of_injective s' Subtype.coe_injective] at ha
  by_cases! he : s'.Nonempty
  · have ha' : #s' < #(s'.biUnion fun x => t x) := by
      convert ha he fun h => by simpa [← h] using mem_univ x using 2
      ext x
      simp only [mem_image, mem_biUnion, SetCoe.exists, exists_and_right,
        exists_eq_right]
    rw [← erase_biUnion]
    by_cases hb : a ∈ s'.biUnion fun x => t x
    · rw [card_erase_of_mem hb]
      exact Nat.le_sub_one_of_lt ha'
    · rw [erase_eq_of_notMem hb]
      exact Nat.le_of_lt ha'
  · subst s'
    simp

/-- First case of the inductive step: assuming that
`∀ (s : Finset ι), s.Nonempty → s ≠ univ → #s < #(s.biUnion t)`
and that the statement of **Hall's Marriage Theorem** is true for all
`ι'` of cardinality ≤ `n`, then it is true for `ι` of cardinality `n + 1`.
-/
theorem hall_hard_inductive_step_A {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.succ_pos _)
  have := Classical.decEq ι
  -- Choose an arbitrary element `x : ι` and `y : t x`.
  let x := Classical.arbitrary ι
  have tx_ne : (t x).Nonempty := by
    rw [← Finset.card_pos]
    calc
      0 < 1 := Nat.one_pos
      _ ≤ #(.biUnion {x} t) := ht {x}
      _ = (t x).card := by rw [Finset.singleton_biUnion]
  choose y hy using tx_ne
  -- Restrict to everything except `x` and `y`.
  let ι' := { x' : ι | x' ≠ x }
  let t' : ι' → Finset α := fun x' => (t x').erase y
  have card_ι' : Fintype.card ι' = n :=
    calc
      Fintype.card ι' = Fintype.card ι - 1 := Set.card_ne_eq _
      _ = n := by rw [hn, Nat.add_succ_sub_one, add_zero]
  rcases ih t' card_ι'.le (hall_cond_of_erase y ha) with ⟨f', hfinj, hfr⟩
  -- Extend the resulting function.
  refine ⟨fun z => if h : z = x then y else f' ⟨z, h⟩, ?_, ?_⟩
  · rintro z₁ z₂
    have key : ∀ {x}, y ≠ f' x := by
      intro x h
      simpa [t', ← h] using hfr x
    by_cases h₁ : z₁ = x <;> by_cases h₂ : z₂ = x <;>
      simp [h₁, h₂, hfinj.eq_iff, key, key.symm]
  · intro z
    simp only
    split_ifs with hz
    · rwa [hz]
    · specialize hfr ⟨z, hz⟩
      rw [mem_erase] at hfr
      exact hfr.2

theorem hall_cond_of_restrict {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t)) (s' : Finset (s : Set ι)) :
    #s' ≤ #(s'.biUnion fun a' => t a') := by
  classical
    rw [← card_image_of_injective s' Subtype.coe_injective]
    convert ht (s'.image fun z => z.1) using 1
    apply congr_arg
    ext y
    simp

theorem hall_cond_of_compl {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (hus : #s = #(s.biUnion t)) (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (s' : Finset (sᶜ : Set ι)) : #s' ≤ #(s'.biUnion fun x' => t x' \ s.biUnion t) := by
  have := Classical.decEq ι
  have disj : Disjoint s (s'.image fun z => z.1) := by
    simp only [disjoint_left, not_exists, mem_image, SetCoe.exists, exists_and_right,
      exists_eq_right]
    intro x hx hc _
    exact absurd hx hc
  have : #s' = #(s ∪ s'.image fun z => z.1) - #s := by
    simp [disj, card_image_of_injective _ Subtype.coe_injective, Nat.add_sub_cancel_left]
  rw [this, hus]
  refine (Nat.sub_le_sub_right (ht _) _).trans ?_
  rw [← card_sdiff_of_subset]
  · gcongr
    intro t
    simp only [mem_biUnion, mem_sdiff, not_exists, mem_image, and_imp, mem_union,
      exists_imp]
    rintro x (hx | ⟨x', hx', rfl⟩) rat hs
    · exact False.elim <| (hs x) <| And.intro hx rat
    · use x', hx', rat, hs
  · apply biUnion_subset_biUnion_of_subset_left
    apply subset_union_left

/-- Second case of the inductive step: assuming that
`∃ (s : Finset ι), s ≠ univ → #s = #(s.biUnion t)`
and that the statement of **Hall's Marriage Theorem** is true for all
`ι'` of cardinality ≤ `n`, then it is true for `ι` of cardinality `n + 1`.
-/
theorem hall_hard_inductive_step_B {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (s : Finset ι) (hs : s.Nonempty) (hns : s ≠ univ) (hus : #s = #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  have := Classical.decEq ι
  -- Restrict to `s`
  rw [Nat.add_one] at hn
  have card_ι'_le : Fintype.card s ≤ n := by
    apply Nat.le_of_lt_succ
    calc
      Fintype.card s = #s := Fintype.card_coe _
      _ < Fintype.card ι := (card_lt_iff_ne_univ _).mpr hns
      _ = n.succ := hn
  let t' : s → Finset α := fun x' => t x'
  rcases ih t' card_ι'_le (hall_cond_of_restrict ht) with ⟨f', hf', hsf'⟩
  -- Restrict to `sᶜ` in the domain and `(s.biUnion t)ᶜ` in the codomain.
  set ι'' := (s : Set ι)ᶜ
  let t'' : ι'' → Finset α := fun a'' => t a'' \ s.biUnion t
  have card_ι''_le : Fintype.card ι'' ≤ n := by
    simp_rw [ι'', ← Nat.lt_succ_iff, ← hn, ← Finset.coe_compl, coe_sort_coe]
    rwa [Fintype.card_coe, card_compl_lt_iff_nonempty]
  rcases ih t'' card_ι''_le (hall_cond_of_compl hus ht) with ⟨f'', hf'', hsf''⟩
  -- Put them together
  have f''_notMem_biUnion : ∀ (x'') (hx'' : x'' ∉ s), f'' ⟨x'', hx''⟩ ∉ s.biUnion t := by
    intro x'' hx''
    have h := hsf'' ⟨x'', hx''⟩
    rw [mem_sdiff] at h
    exact h.2
  have im_disj :
      ∀ (x' x'' : ι) (hx' : x' ∈ s) (hx'' : x'' ∉ s), f' ⟨x', hx'⟩ ≠ f'' ⟨x'', hx''⟩ := by
    grind
  refine ⟨fun x => if h : x ∈ s then f' ⟨x, h⟩ else f'' ⟨x, h⟩, ?_, ?_⟩
  · refine hf'.dite _ hf'' (@fun x x' => im_disj x x' _ _)
  · intro x
    simp only
    split_ifs with h
    · exact hsf' ⟨x, h⟩
    · exact sdiff_subset (hsf'' ⟨x, h⟩)

end Fintype

variable [Finite ι]

/-- Here we combine the two inductive steps into a full strong induction proof,
completing the proof the harder direction of **Hall's Marriage Theorem**.
-/
theorem hall_hard_inductive (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  cases nonempty_fintype ι
  generalize hn : Fintype.card ι = m
  induction m using Nat.strongRecOn generalizing ι with | ind n ih => _
  rcases n with (_ | n)
  · rw [Fintype.card_eq_zero_iff] at hn
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  · have ih' : ∀ (ι' : Type u) [Fintype ι'] (t' : ι' → Finset α), Fintype.card ι' ≤ n →
        (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
        ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x := by
      intro ι' _ _ hι' ht'
      exact ih _ (Nat.lt_succ_of_le hι') ht' _ rfl
    by_cases! h : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t)
    · refine hall_hard_inductive_step_A hn ht (@fun ι' => ih' ι') h
    · rcases h with ⟨s, sne, snu, sle⟩
      exact hall_hard_inductive_step_B hn ht (@fun ι' => ih' ι')
        s sne snu (Nat.le_antisymm (ht _) sle)

end HallMarriageTheorem


variable {n m q d : Nat}
abbrev V := Fin n × Fin d
abbrev Fam (m d : Nat) := Fin m → Equiv.Perm (Fin d)

noncomputable def count {A : Type*} [Fintype A] (p : A → Prop) : Nat := by
  classical
  exact (univ.filter p).card

lemma count_transport {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    {p : A → Prop} {r : B → Prop} (h : ∀ a, p a ↔ r (e a)) : count p = count r := by
  classical
  exact card_equiv e (by simpa [mem_filter] using h)

lemma count_fiber {A B : Type*} [Fintype A] [Fintype B] {r : A → Prop}
    (e : {a // r a} ≃ B) : count r = Fintype.card B := by
  classical
  simpa [Fintype.card_subtype, count] using Fintype.card_congr e

lemma fiber_first {A : Type*} [Fintype A] {B : Type*} (C : B → Type*)
    (u : A ≃ Sigma C) (i : B) [Fintype (C i)] :
    count (fun a => (u a).1 = i) = Fintype.card (C i) := by
  apply count_fiber
  refine (Equiv.subtypeEquivOfSubtype (p := fun x : Sigma C => x.1 = i) u).trans ?_
  exact {
    toFun := fun a => a.property ▸ a.val.2
    invFun := fun z => ⟨⟨i,z⟩,rfl⟩
    left_inv := by rintro ⟨⟨j,z⟩,rfl⟩; rfl
    right_inv := fun _ => rfl }

abbrev Valid (src dst : Fin m → Fin n) (f : Fin n → Fin d → Fin q)
    (T : Fin m → Fin q → Fin q → Nat) (π : Fam m d) :=
  ∀ e i j, count (fun t => f (src e) t = i ∧ f (dst e) (π e t) = j) = T e i j

lemma initial (src dst : Fin m → Fin n) (P : Fin n → Fin q → Nat)
    (T : Fin m → Fin q → Fin q → Nat) (hp : ∀ v, ∑ c, P v c = d)
    (ht : ∀ e c, (∑ j, T e c j) = P (src e) c ∧ (∑ j, T e j c) = P (dst e) c) :
    ∃ f : Fin n → Fin d → Fin q, (∀ v c, count (fun t => f v t = c) = P v c) ∧
      ∃ π, Valid src dst f T π := by
  classical
  let u (v) : Fin d ≃ Σ c, Fin (P v c) := Fintype.equivOfCardEq (by simp [hp])
  let f v (t : Fin d) := (u v t).1
  refine ⟨f, fun v c => (fiber_first _ (u v) c).trans (Fintype.card_fin _), ?_⟩
  let r e i : Fin (P (src e) i) ≃ Σ j, Fin (T e i j) :=
    Fintype.equivOfCardEq (by simp [(ht e i).1])
  let s e j : Fin (P (dst e) j) ≃ Σ i, Fin (T e i j) :=
    Fintype.equivOfCardEq (by simp [(ht e j).2])
  let l e := (u (src e)).trans (Equiv.sigmaCongrRight (r e))
  let k e := (u (dst e)).trans (Equiv.sigmaCongrRight (s e))
  let flip e : (Σ i, Σ j, Fin (T e i j)) ≃ (Σ j, Σ i, Fin (T e i j)) :=
    ⟨fun x => ⟨x.2.1,x.1,x.2.2⟩, fun x => ⟨x.2.1,x.1,x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  let π e := ((l e).trans (flip e)).trans (k e).symm
  refine ⟨π, fun e i j => ?_⟩
  have h t : k e (π e t) = flip e (l e t) := (k e).apply_symm_apply _
  have h' t : f (dst e) (π e t) = (l e t).2.1 := congrArg Sigma.fst (h t)
  let pack : (Σ i, Σ j, Fin (T e i j)) ≃ Σ p : Fin q × Fin q, Fin (T e p.1 p.2) :=
    ⟨fun x => ⟨(x.1,x.2.1),x.2.2⟩, fun x => ⟨x.1.1,x.1.2,x.2⟩, fun _ => rfl, fun _ => rfl⟩
  calc
    _ = count (fun t => (((l e).trans pack) t).1 = (i,j)) := by
      apply count_transport (Equiv.refl _)
      intro t
      rw [h']
      exact (Prod.mk.injEq ..).symm.to_iff
    _ = _ := (fiber_first _ ((l e).trans pack) (i,j)).trans (Fintype.card_fin _)

variable (src dst : Fin m → Fin n)

def Edge (π : Fam m d) (x y : V (n := n) (d := d)) := ∃ e,
  (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
  (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)

abbrev Rc (π : Fam m d) := ReflTransGen (Edge src dst π)

lemma arc (π : Fam m d) (e) (a) : Rc src dst π (src e,a) (dst e,π e a) :=
  .single ⟨e, Or.inl ⟨rfl,rfl,rfl⟩⟩

lemma rev {π : Fam m d} {x y} (h : Rc src dst π x y) : Rc src dst π y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,h⟩ := h
    exact .head ⟨e,h.symm⟩ ih

lemma extend {π : Fam m d} {A : Type*} {S : A → A → Prop} (g : V → A)
    (hs : ∀ {x y}, S x y → S y x) (hr : ∀ a, S a a)
    (ht : ∀ {a b c}, S a b → S b c → S a c)
    (he : ∀ e t, S (g (src e,t)) (g (dst e,π e t))) {x y}
    (h : Rc src dst π x y) : S (g x) (g y) := by
  induction h with
  | refl => exact hr _
  | @tail u v _ h ih =>
    apply ht ih
    obtain ⟨e,h | h⟩ := h
    · obtain ⟨a,b,c⟩ := h
      simpa only [← a, ← b, c] using he e u.2
    · obtain ⟨a,b,c⟩ := h
      apply hs
      simpa only [← a, ← b, c] using he e v.2

def Without (e : Fin m) (x y : Fin n) := ∃ j, j ≠ e ∧
  ((src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x))

lemma balance {e : Fin m} {v w} (path : ReflTransGen (Without src dst e) v w)
    (π : Fam m d) (C : V → Prop)
    (hc : ∀ j, j ≠ e → ∀ t, C (src j,t) ↔ C (dst j,π j t)) :
    count (fun t => C (v,t)) = count (fun t => C (w,t)) := by
  induction path with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨j,hj,h | h⟩ := h
    all_goals obtain ⟨rfl,rfl⟩ := h
    · exact ih.trans (count_transport (π j) (hc j hj))
    · exact ih.trans (count_transport (π j) (hc j hj)).symm

lemma last_slot {A : Type*} [Fintype A] (p r : A → Prop) (a : A)
    (h : count p = count r) (hh : ∀ t, t ≠ a → (p t ↔ r t)) : p a ↔ r a := by
  classical
  have one (P Q : A → Prop) (hh : ∀ t, t ≠ a → (P t ↔ Q t)) (h : count P = count Q)
      (ha : P a) : Q a := by
    by_contra hn
    have sub : univ.filter Q ⊂ univ.filter P := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro t ht
        have hq := (mem_filter.mp ht).2
        exact mem_filter.mpr ⟨mem_univ _, (hh t (by rintro rfl; contradiction)).mpr hq⟩
      · intro eq
        have : a ∈ univ.filter Q := eq ▸ mem_filter.mpr ⟨mem_univ _,ha⟩
        exact hn (mem_filter.mp this).2
    exact (Nat.ne_of_lt (card_lt_card sub)) h.symm
  exact ⟨one p r hh h, one r p (fun t ht => (hh t ht).symm) h.symm⟩

lemma along {π : Fam m d} {x y z} (h : Rc src dst π y z) :
    Rc src dst π x y ↔ Rc src dst π x z :=
  ⟨fun k => k.trans h, fun k => k.trans (rev src dst h)⟩

lemma restore {π ρ : Fam m d} {e : Fin m} {a b : Fin d}
    (path : ReflTransGen (Without src dst e) (src e) (dst e))
    (sep : ¬Rc src dst π (src e,a) (src e,b))
    (other : ∀ j t, (j ≠ e ∨ (t ≠ a ∧ t ≠ b)) → ρ j t = π j t) :
    Rc src dst ρ (src e,a) (dst e,π e a) := by
  let C (x : V) := Rc src dst π (src e,a) x ∧ Rc src dst ρ (src e,a) x
  have good j t (h : j ≠ e ∨ (t ≠ a ∧ t ≠ b)) : C (src j,t) ↔ C (dst j,π j t) := by
    apply and_congr (along src dst (arc src dst π j t))
    rw [← other j t h]
    exact along src dst (arc src dst ρ j t)
  have eq := balance src dst path π C (fun j hj t => good j t (.inl hj))
  let p t := C (src e,t)
  let r t := C (dst e,π e t)
  have eq' : count p = count r :=
    eq.trans (count_transport (π e) (p := r) (r := fun t => C (dst e,t)) (fun _ => Iff.rfl)).symm
  have hb : ¬Rc src dst π (src e,a) (dst e,π e b) :=
    fun h => sep ((along src dst (arc src dst π e b)).mpr h)
  have ha := last_slot p r a eq' (by
    intro t hta
    by_cases htb : t = b
    · subst t
      exact ⟨fun h => (sep h.1).elim, fun h => (hb h.1).elim⟩
    · exact good e t (.inr ⟨hta,htb⟩))
  exact (ha.mp ⟨.refl,.refl⟩).2

noncomputable def switch (π : Fam m d) (e : Fin m) (a b : Fin d) : Fam m d :=
  fun j => if j = e then (Equiv.swap a b).trans (π j) else π j

lemma switched {π : Fam m d} {e : Fin m} {a b : Fin d}
    (path : ReflTransGen (Without src dst e) (src e) (dst e))
    (sep : ¬Rc src dst π (src e,a) (src e,b)) :
    (∀ x y, Rc src dst π x y → Rc src dst (switch π e a b) x y) ∧
      Rc src dst (switch π e a b) (src e,a) (src e,b) := by
  let ρ := switch π e a b
  have other j t (h : j ≠ e ∨ (t ≠ a ∧ t ≠ b)) : ρ j t = π j t := by
    rcases h with h | ⟨ha,hb⟩
    · simp [ρ,switch,h]
    · by_cases hj : j = e <;> simp [ρ,switch,hj,Equiv.swap_apply_of_ne_of_ne ha hb]
  have ra := restore src dst path sep other
  have rb := restore src dst (ρ := ρ) path (a := b) (b := a)
    (fun h => sep (rev src dst h)) (fun j t h => other j t (h.imp_right And.symm))
  constructor
  · intro x y h
    apply extend src dst (S := Rc src dst ρ) id (rev src dst) (fun _ => .refl)
      (fun h k => h.trans k) _ h
    intro j t
    by_cases hj : j = e
    · subst j
      by_cases ha : t = a
      · subst t; exact ra
      by_cases hb : t = b
      · subst t; exact rb
      simpa only [id_eq,other e t (.inr ⟨ha,hb⟩)] using arc src dst ρ e t
    · simpa only [id_eq,other j t (.inl hj)] using arc src dst ρ j t
  · have cross := arc src dst ρ e a
    have eq : ρ e a = π e b := by simp [ρ,switch]
    rw [eq] at cross
    exact cross.trans (rev src dst rb)

lemma valid_switch {f : Fin n → Fin d → Fin q} {T π} (valid : Valid src dst f T π)
    (e) (a b : Fin d)
    (color : f (src e) a = f (src e) b ∨ f (dst e) (π e a) = f (dst e) (π e b)) :
    Valid src dst f T (switch π e a b) := by
  intro j i k
  rw [← valid j i k]
  by_cases hj : j = e
  · subst j
    rcases color with hc | hc
    · apply count_transport (Equiv.swap a b)
      intro t
      by_cases ha : t = a
      · simp [ha,switch,hc]
      by_cases hb : t = b
      · simp [hb,switch,hc]
      simp [switch,Equiv.swap_apply_of_ne_of_ne ha hb]
    · apply count_transport (Equiv.refl _)
      intro t
      by_cases ha : t = a
      · simp [ha,switch,hc]
      by_cases hb : t = b
      · simp [hb,switch,hc]
      simp [switch,Equiv.swap_apply_of_ne_of_ne ha hb]
  · simp [switch,hj]

noncomputable def pairs (π : Fam m d) : Finset (V (n := n) (d := d) × V (n := n) (d := d)) := by
  classical
  exact univ.filter (fun z => Rc src dst π z.1 z.2)

lemma optimal {f : Fin n → Fin d → Fin q} {T}
    (ex : ∃ π, Valid src dst f T π)
    (cover : ∀ v, ∃ e, (src e = v ∨ dst e = v) ∧
      ReflTransGen (Without src dst e) (src e) (dst e)) :
    ∃ π, Valid src dst f T π ∧
      ∀ v a b, f v a = f v b → Rc src dst π (v,a) (v,b) := by
  classical
  let opts := univ.filter (Valid src dst f T)
  obtain ⟨π₀,h₀⟩ := ex
  obtain ⟨π,hπ,maxi⟩ := opts.exists_max_image (fun π => (pairs src dst π).card)
    ⟨π₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have ok : Valid src dst f T π := (mem_filter.mp hπ).2
  have merge e a b (path : ReflTransGen (Without src dst e) (src e) (dst e))
      (color : f (src e) a = f (src e) b ∨ f (dst e) (π e a) = f (dst e) (π e b)) :
      Rc src dst π (src e,a) (src e,b) := by
    by_contra sep
    let ρ := switch π e a b
    obtain ⟨keep,new⟩ := switched src dst path sep
    have le := maxi ρ (mem_filter.mpr ⟨mem_univ _,valid_switch src dst ok e a b color⟩)
    apply (Nat.not_lt_of_ge le)
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, keep _ _ (mem_filter.mp hz).2⟩
    · intro eq
      have hz : ((src e,a),(src e,b)) ∈ pairs src dst ρ := mem_filter.mpr ⟨mem_univ _,new⟩
      rw [← eq] at hz
      exact sep (mem_filter.mp hz).2
  refine ⟨π,ok,?_⟩
  intro v a b hc
  obtain ⟨e,h | h,path⟩ := cover v
  · subst v
    exact merge e a b path (.inl hc)
  · subst v
    let u := (π e).symm a
    let w := (π e).symm b
    have h := merge e u w path (.inr (by simpa [u,w] using hc))
    simpa [u,w] using ((rev src dst (arc src dst π e u)).trans h).trans (arc src dst π e w)

def Link (T : Fin m → Fin q → Fin q → Nat) (x y : Fin n × Fin q) := ∃ e,
  (x.1 = src e ∧ y.1 = dst e ∧ 0 < T e x.2 y.2) ∨
  (y.1 = src e ∧ x.1 = dst e ∧ 0 < T e y.2 x.2)

lemma result {f : Fin n → Fin d → Fin q} {T π} (ok : Valid src dst f T π)
    (same : ∀ v a b, f v a = f v b → Rc src dst π (v,a) (v,b)) (x y : V) :
    Rc src dst π x y ↔ ReflTransGen (Link src dst T) (x.1,f x.1 x.2) (y.1,f y.1 y.2) := by
  classical
  let g (x : V) := (x.1,f x.1 x.2)
  have witness e i j : 0 < T e i j ↔ ∃ t, f (src e) t = i ∧ f (dst e) (π e t) = j := by
    rw [← ok, count, card_pos]
    simp [Finset.Nonempty]
  constructor
  · intro h
    apply extend src dst (S := ReflTransGen (Link src dst T)) g _ (fun _ => .refl)
      (fun h k => h.trans k) _ h
    · intro p q hp
      induction hp with
      | refl => exact .refl
      | tail _ hh ih =>
        obtain ⟨e,hh⟩ := hh
        exact .head ⟨e,hh.symm⟩ ih
    · intro e t
      exact .single ⟨e,.inl ⟨rfl,rfl,(witness e _ _).mpr ⟨t,rfl,rfl⟩⟩⟩
  · intro h
    let seen (z : Fin n × Fin q) := ∃ t, f z.1 t = z.2 ∧ Rc src dst π x (z.1,t)
    have step {p q} (hh : Link src dst T p q) (hp : seen p) : seen q := by
      obtain ⟨u,hu,reach⟩ := hp
      obtain ⟨e,⟨hp,hq,pos⟩ | ⟨hq,hp,pos⟩⟩ := hh
      · obtain ⟨t,ht,kt⟩ := (witness e _ _).mp pos
        rw [hp] at hu reach
        exact ⟨π e t,hq ▸ kt,hq ▸ (reach.trans (same _ _ _ (hu.trans ht.symm))).trans (arc src dst π e t)⟩
      · obtain ⟨t,ht,kt⟩ := (witness e _ _).mp pos
        rw [hp] at hu reach
        exact ⟨t,hq ▸ ht,hq ▸ (reach.trans (same _ _ _ (hu.trans kt.symm))).trans (rev src dst (arc src dst π e t))⟩
    have walk {z} (path : ReflTransGen (Link src dst T) (g x) z) : seen z := by
      induction path with
      | refl => exact ⟨x.2,rfl,.refl⟩
      | tail _ hh ih => exact step hh ih
    obtain ⟨t,ht,reach⟩ := walk h
    exact reach.trans (same _ _ _ ht)


def Lk (G : Fin m → Fin q → Fin q → Prop) (x y : Fin n × Fin q) : Prop := ∃ e,
  (x.1 = src e ∧ y.1 = dst e ∧ G e x.2 y.2) ∨ (y.1 = src e ∧ x.1 = dst e ∧ G e y.2 x.2)

lemma lk_symm {G : Fin m → Fin q → Fin q → Prop} {x y : Fin n × Fin q}
    (h : ReflTransGen (Lk src dst G) x y) : ReflTransGen (Lk src dst G) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,h⟩ := h
    exact .head ⟨e,h.symm⟩ ih

lemma rtg_mono {α : Type*} {r p : α → α → Prop} (hrp : ∀ a b, r a b → p a b) {x y : α}
    (h : ReflTransGen r x y) : ReflTransGen p x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hrp _ _ h)

lemma lk_mono {G H : Fin m → Fin q → Fin q → Prop} (hGH : ∀ e i j, G e i j → H e i j)
    {x y : Fin n × Fin q}
    (h : ReflTransGen (Lk src dst G) x y) : ReflTransGen (Lk src dst H) x y :=
  rtg_mono (fun _ _ ⟨e, h⟩ => ⟨e, h.imp (fun ⟨a,b,c⟩ => ⟨a,b,hGH _ _ _ c⟩)
    (fun ⟨a,b,c⟩ => ⟨a,b,hGH _ _ _ c⟩)⟩) h

lemma cross {α : Type*} {r : α → α → Prop} {S : α → Prop} {x y : α} (h : ReflTransGen r x y)
    (hx : S x) (hy : ¬ S y) : ∃ a b, S a ∧ ¬ S b ∧ r a b := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : S b
    · exact ⟨b, c, hb, hy, hbc⟩
    · exact ih hb

lemma tree (G : Fin m → Fin q → Fin q → Prop) (St : Finset (Fin n × Fin q))
    (hG : ∀ e i j, G e i j → (src e, i) ∈ St ∧ (dst e, j) ∈ St)
    (ne : St.Nonempty)
    (conn : ∀ x ∈ St, ∀ y ∈ St, ReflTransGen (Lk src dst G) x y) :
    ∃ F : Finset (Fin m × Fin q × Fin q), (∀ z ∈ F, G z.1 z.2.1 z.2.2) ∧ F.card + 1 = St.card ∧
      ∀ x ∈ St, ∀ y ∈ St, ReflTransGen (Lk src dst (fun e i j => (e,i,j) ∈ F)) x y := by
  classical
  obtain ⟨x0, hx0⟩ := ne
  have key : ∀ k, k + 1 ≤ St.card → ∃ S ⊆ St, ∃ F : Finset (Fin m × Fin q × Fin q),
      S.card = k + 1 ∧ F.card = k ∧
      (∀ z ∈ F, G z.1 z.2.1 z.2.2 ∧ (src z.1, z.2.1) ∈ S ∧ (dst z.1, z.2.2) ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, ReflTransGen (Lk src dst (fun e i j => (e,i,j) ∈ F)) x y := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{x0}, by simpa using hx0, ∅, by simp, by simp, by simp, ?_⟩
      intro x hx y hy
      rw [mem_singleton] at hx hy
      subst hx; subst hy; exact .refl
    | succ k ih =>
      intro hk
      obtain ⟨S, hS, F, hSc, hFc, hF, hconn⟩ := ih (by omega)
      obtain ⟨y, hy, hyS⟩ : ∃ y ∈ St, y ∉ S := by
        by_contra h
        push_neg at h
        have := card_le_card h
        omega
      obtain ⟨x, hxS⟩ := card_pos.mp (by omega : 0 < S.card)
      obtain ⟨a, b, ha, hb, e, hab⟩ := cross (S := (· ∈ S)) (conn x (hS hxS) y hy) hxS hyS
      obtain ⟨z, hz, hor⟩ : ∃ z : Fin m × Fin q × Fin q, G z.1 z.2.1 z.2.2 ∧
          (((src z.1, z.2.1) = a ∧ (dst z.1, z.2.2) = b) ∨
            ((src z.1, z.2.1) = b ∧ (dst z.1, z.2.2) = a)) := by
        rcases hab with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact ⟨(e, a.2, b.2), h3, .inl ⟨Prod.ext h1.symm rfl, Prod.ext h2.symm rfl⟩⟩
        · exact ⟨(e, b.2, a.2), h3, .inr ⟨Prod.ext h1.symm rfl, Prod.ext h2.symm rfl⟩⟩
      have hbSt : b ∈ St := by
        rcases hor with ⟨_, h⟩ | ⟨h, _⟩
        · exact h ▸ (hG _ _ _ hz).2
        · exact h ▸ (hG _ _ _ hz).1
      have hzF : z ∉ F := by
        intro hzF
        obtain ⟨_, h1, h2⟩ := hF z hzF
        rcases hor with ⟨_, h⟩ | ⟨h, _⟩
        · exact hb (h ▸ h2)
        · exact hb (h ▸ h1)
      have mono : ∀ u v, ReflTransGen (Lk src dst (fun e i j => (e,i,j) ∈ F)) u v →
          ReflTransGen (Lk src dst (fun e i j => (e,i,j) ∈ insert z F)) u v :=
        fun u v h => lk_mono src dst (fun _ _ _ h => mem_insert_of_mem h) h
      have ab : ReflTransGen (Lk src dst (fun e i j => (e,i,j) ∈ insert z F)) a b := by
        apply ReflTransGen.single
        refine ⟨z.1, ?_⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; exact .inl ⟨rfl, rfl, mem_insert_self _ _⟩
        · subst h1; subst h2; exact .inr ⟨rfl, rfl, mem_insert_self _ _⟩
      have toB : ∀ u ∈ S, ReflTransGen (Lk src dst (fun e i j => (e,i,j) ∈ insert z F)) u b :=
        fun u hu => (mono _ _ (hconn u hu a ha)).trans ab
      refine ⟨insert b S, insert_subset hbSt hS, insert z F, ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hb]; omega
      · rw [card_insert_of_notMem hzF]; omega
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hz, by rw [h1]; exact mem_insert_of_mem ha, by rw [h2]; exact mem_insert_self _ _⟩
          · exact ⟨hz, by rw [h1]; exact mem_insert_self _ _, by rw [h2]; exact mem_insert_of_mem ha⟩
        · obtain ⟨h1, h2, h3⟩ := hF w hw
          exact ⟨h1, mem_insert_of_mem h2, mem_insert_of_mem h3⟩
      · intro u hu v hv
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
        · exact .refl
        · exact lk_symm src dst (toB v hv')
        · exact toB u hu'
        · exact mono _ _ (hconn u hu' v hv')
  obtain ⟨S, hS, F, hSc, hFc, hF, hconn⟩ :=
    key (St.card - 1) (by have := card_pos.mpr ⟨x0, hx0⟩; omega)
  have hSS : S = St := eq_of_subset_of_card_le hS (by omega)
  subst hSS
  exact ⟨F, fun z hz => (hF z hz).1, by omega, hconn⟩

lemma gale : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (R : Fin q → Fin q → Prop) (a b : Fin q → Nat), ∑ i, a i = ∑ j, b j →
    (∀ A : Finset (Fin q), ∑ i ∈ A, a i ≤ ∑ j ∈ univ.filter (fun j => ∃ i ∈ A, R i j), b j) →
    ∃ T : Fin q → Fin q → Nat, (∀ i j, 0 < T i j → R i j) ∧ (∀ i, ∑ j, T i j = a i) ∧
      ∀ j, ∑ i, T i j = b j := by
  intro R a b hs hall
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let X := Σ i, Fin (a i)
  let Y := Σ j, Fin (b j)
  let t : X → Finset Y := fun x => univ.filter (fun y => R x.1 y.1)
  have hh : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    let A := s.image Sigma.fst
    have h1 : s.card ≤ ∑ i ∈ A, a i := by
      calc s.card ≤ (A.sigma fun i => (univ : Finset (Fin (a i)))).card :=
            card_le_card (fun x hx => mem_sigma.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩)
        _ = ∑ i ∈ A, a i := by simp [card_sigma]
    have key : ∀ N : Finset (Fin q), (∀ j ∈ N, ∃ i ∈ A, R i j) →
        ∑ j ∈ N, b j ≤ (s.biUnion t).card := by
      intro N hN
      calc ∑ j ∈ N, b j = (N.sigma fun j => (univ : Finset (Fin (b j)))).card := by
            simp [card_sigma]
        _ ≤ _ := card_le_card (by
          intro y hy
          obtain ⟨hy1, -⟩ := mem_sigma.mp hy
          obtain ⟨i, hi, hr⟩ := hN _ hy1
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
          exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hr⟩⟩)
    exact h1.trans ((hall A).trans (key _ (by intro j hj; rw [mem_filter] at hj; exact hj.2)))
  obtain ⟨g, ginj, hg⟩ := HallMarriageTheorem.hall_hard_inductive hh
  let T : Fin q → Fin q → Nat := fun i j =>
    (univ.filter (fun x : X => x.1 = i ∧ (g x).1 = j)).card
  have e1 : ∀ i, (univ.filter (fun x : X => x.1 = i)).card = a i := by
    intro i
    exact (fiber_first (fun i => Fin (a i)) (Equiv.refl X) i).trans (Fintype.card_fin _)
  have e2 : ∀ j, (univ.filter (fun y : Y => y.1 = j)).card = b j := by
    intro j
    exact (fiber_first (fun j => Fin (b j)) (Equiv.refl Y) j).trans (Fintype.card_fin _)
  have hrow : ∀ i, ∑ j, T i j = a i := by
    intro i
    rw [← e1 i, card_eq_sum_card_fiberwise (f := fun x : X => (g x).1)
      (s := univ.filter (fun x : X => x.1 = i)) (t := univ) (by intro x _; simp)]
    apply sum_congr rfl
    intro j _
    simp only [T]
    congr 1
    ext x
    simp
  have hcolle : ∀ j, ∑ i, T i j ≤ b j := by
    intro j
    have : ∑ i, T i j = (univ.filter (fun x : X => (g x).1 = j)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun x : X => x.1)
        (s := univ.filter (fun x : X => (g x).1 = j)) (t := univ) (by intro x _; simp)]
      apply sum_congr rfl
      intro i _
      simp only [T]
      congr 1
      ext x
      simp [and_comm]
    rw [this, ← e2 j]
    apply card_le_card_of_injOn g
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      exact hx
    · exact ginj.injOn
  have htot : ∑ j, ∑ i, T i j = ∑ j, b j := by
    rw [sum_comm, ← hs]
    exact sum_congr rfl (fun i _ => hrow i)
  refine ⟨T, ?_, hrow, fun j => (sum_eq_sum_iff_of_le (fun j _ => hcolle j)).mp htot j (mem_univ _)⟩
  intro i j h
  obtain ⟨x, hx⟩ := card_pos.mp h
  simp only [mem_filter, mem_univ, true_and] at hx
  obtain ⟨rfl, rfl⟩ := hx
  have := hg x
  simp only [t, mem_filter, mem_univ, true_and] at this
  exact this

lemma card_perm {s : Nat} (σ : Equiv.Perm (Fin s)) (p : Fin s → Prop) [DecidablePred p]
    [DecidablePred (fun t => p (σ t))] :
    (univ.filter fun t => p (σ t)).card = (univ.filter p).card := by
  apply card_bij (fun t _ => σ t)
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ht
  · intro a _ b _ h
    exact σ.injective h
  · intro y hy
    refine ⟨σ.symm y, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at hy ⊢
    exact hy

lemma ar1 {p r s nn x : ℕ} (h3 : r ≤ p) (hn : nn = r + x) (H : p + x ≤ s) :
    p - r ≤ s - nn := by omega

lemma ar2 {pa sb u s1 s2 su : ℕ} (hU : su = u) (hsplit : s1 + s2 = u) (hA : s1 = pa)
    (hB : sb ≤ s2) : pa + sb ≤ su := by omega

end PEqualNP.Outside.L_lib_2361

open PEqualNP.Outside.L_lib_2361 Finset Relation

theorem PEqualNP.Outside.L_lib_2361 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m q d : Nat) (src dst : Fin m → Fin n), 0 < n → 0 < d → (∀ e, src e ≠ dst e) →
  let adjWithout := fun (e : Fin m) (x y : Fin n) =>
    ∃ j : Fin m, j ≠ e ∧ ((src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x))
  (∀ v : Fin n, ∃ e, (src e = v ∨ dst e = v) ∧
    Relation.ReflTransGen (adjWithout e) (src e) (dst e)) →
  let joined := fun (s : Nat) (π : Fin m → Equiv.Perm (Fin s))
      (x y : Fin n × Fin s) =>
    ∃ e, (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
      (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)
  ∀ (R : Fin m → Fin q → Fin q → Prop) (P : Fin n → Fin q → Nat),
    (∀ v, (∑ c, P v c) = d) →
    let possible := fun (r : Nat) => ∃ (π : Fin m → Equiv.Perm (Fin (r*d)))
      (f : Fin n → Fin (r*d) → Fin q),
      (∀ x y, Relation.ReflTransGen (joined (r*d) π) x y) ∧
      (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
      ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c
    let states := ∑ v : Fin n, (Finset.univ.filter (fun c => 0 < P v c)).card
    possible 1 ↔ ∃ F : Fin m → Fin q → Fin q → Prop,
      let nr := fun (e : Fin m) (i : Fin q) => (Finset.univ.filter (fun j => F e i j)).card
      let nc := fun (e : Fin m) (j : Fin q) => (Finset.univ.filter (fun i => F e i j)).card
      let link := fun (x y : Fin n × Fin q) => ∃ e,
        (x.1 = src e ∧ y.1 = dst e ∧ F e x.2 y.2) ∨
        (y.1 = src e ∧ x.1 = dst e ∧ F e y.2 x.2)
      (∀ e i j, F e i j → R e i j) ∧ ((∑ e, ∑ i, nr e i) + 1 = states) ∧
      (∀ x y : Fin n × Fin q, 0 < P x.1 x.2 → 0 < P y.1 y.2 →
        Relation.ReflTransGen link x y) ∧
      (∀ e i, nr e i ≤ P (src e) i ∧ nc e i ≤ P (dst e) i) ∧
      ∀ (e : Fin m) (A : Finset (Fin q)),
        let N := Finset.univ.filter (fun j => ∃ i ∈ A, R e i j)
        (∑ i ∈ A, P (src e) i) + (∑ i ∈ Finset.univ \ A,
          (N.filter (fun j => F e i j)).card) ≤ ∑ j ∈ N, P (dst e) j := by
  intro n m q d src dst hn hd hsd adj cover joined R P hp possible states
  let _inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  let St := univ.filter (fun x : Fin n × Fin q => 0 < P x.1 x.2)
  have hstates : states = St.card := by
    show ∑ v, (univ.filter fun c => 0 < P v c).card = St.card
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := St) (t := univ) (by intro x _; simp)]
    apply sum_congr rfl
    intro v _
    apply card_bij (fun c _ => (v, c))
    · intro c hc
      simp only [St, mem_filter, mem_univ, true_and] at hc ⊢
      simpa using hc
    · intro c1 _ c2 _ h
      exact (Prod.mk.inj h).2
    · intro x hx
      simp only [St, mem_filter, mem_univ, true_and] at hx
      obtain ⟨h1, h2⟩ := hx
      subst h2
      exact ⟨x.2, by simpa using h1, rfl⟩
  constructor
  · rintro ⟨π, f, hconn, hR, hcnt⟩
    have hcnt' : ∀ v c, (univ.filter fun t => f v t = c).card = P v c := fun v c => by
      rw [hcnt v c, Nat.one_mul (P v c)]
    have pos : ∀ v t, 0 < P v (f v t) := fun v t => by
      rw [← hcnt' v (f v t)]
      exact card_pos.mpr ⟨t, by simp⟩
    let G0 : Fin m → Fin q → Fin q → Prop := fun e i j =>
      ∃ t, f (src e) t = i ∧ f (dst e) (π e t) = j
    have hG : ∀ e i j, G0 e i j → (src e, i) ∈ St ∧ (dst e, j) ∈ St := by
      rintro e i j ⟨t, rfl, rfl⟩
      exact ⟨by simp [St, pos], by simp [St, pos]⟩
    have stt : ∀ x ∈ St, ∃ t, f x.1 t = x.2 := by
      intro x hx
      simp only [St, mem_filter, mem_univ, true_and] at hx
      rw [← hcnt'] at hx
      obtain ⟨t, ht⟩ := card_pos.mp hx
      exact ⟨t, by simpa using ht⟩
    have lift : ∀ a b, ReflTransGen (joined (1*d) π) a b →
        ReflTransGen (Lk src dst G0) (a.1, f a.1 a.2) (b.1, f b.1 b.2) := by
      intro a b h
      induction h with
      | refl => exact .refl
      | @tail u w _ huw ih =>
        apply ih.tail
        obtain ⟨e, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := huw
        · exact ⟨e, .inl ⟨h1, h2, u.2, by rw [h1], by rw [h2, ← h3]⟩⟩
        · exact ⟨e, .inr ⟨h1, h2, w.2, by rw [h1], by rw [h2, ← h3]⟩⟩
    have connG : ∀ x ∈ St, ∀ y ∈ St, ReflTransGen (Lk src dst G0) x y := by
      intro x hx y hy
      obtain ⟨t, ht⟩ := stt x hx
      obtain ⟨t', ht'⟩ := stt y hy
      have := lift (x.1, t) (y.1, t') (hconn _ _)
      simpa [ht, ht'] using this
    have ne : St.Nonempty := by
      have : ∃ c, 0 < P ⟨0, hn⟩ c := by
        by_contra h
        push_neg at h
        have := hp ⟨0, hn⟩
        rw [sum_eq_zero (fun c _ => Nat.le_zero.mp (h c))] at this
        exact absurd this.symm (Nat.pos_iff_ne_zero.mp hd)
      obtain ⟨c, hc⟩ := this
      exact ⟨(⟨0, hn⟩, c), by simp [St, hc]⟩
    obtain ⟨Fs, hFG, hFc, hFconn⟩ := tree src dst G0 St hG ne connG
    refine ⟨fun e i j => (e,i,j) ∈ Fs, ?_, ?_, ?_, ?_, ?_⟩
    · intro e i j h
      obtain ⟨t, rfl, rfl⟩ : ∃ t, f (src e) t = i ∧ f (dst e) (π e t) = j := hFG _ h
      exact hR e t
    · have hc : ∑ e, ∑ i, (univ.filter (fun j => (e,i,j) ∈ Fs)).card = Fs.card := by
        have : Fs.card = ∑ z : Fin m × Fin q × Fin q, if z ∈ Fs then 1 else 0 := by
          rw [← card_filter]
          congr 1
          ext z
          simp
        rw [this]
        simp only [Fintype.sum_prod_type, card_filter]
      have : states = Fs.card + 1 := by rw [hstates, hFc]
      rw [this, ← hc]
    · intro x y hx hy
      exact hFconn x (by simp [St, hx]) y (by simp [St, hy])
    · intro e i
      constructor
      · calc (univ.filter fun j => (e,i,j) ∈ Fs).card
            ≤ ((univ.filter fun t => f (src e) t = i).image
                (fun t => f (dst e) (π e t))).card := card_le_card (by
              intro j hj
              simp only [mem_filter, mem_univ, true_and] at hj
              obtain ⟨t, h1, h2⟩ : ∃ t, f (src e) t = i ∧ f (dst e) (π e t) = j := hFG _ hj
              exact mem_image.mpr ⟨t, by simpa using h1, h2⟩)
          _ ≤ _ := card_image_le
          _ = _ := hcnt' _ _
      · calc (univ.filter fun i' => (e,i',i) ∈ Fs).card
            ≤ ((univ.filter fun t => f (dst e) (π e t) = i).image
                (fun t => f (src e) t)).card := card_le_card (by
              intro j hj
              simp only [mem_filter, mem_univ, true_and] at hj
              obtain ⟨t, h1, h2⟩ : ∃ t, f (src e) t = j ∧ f (dst e) (π e t) = i := hFG _ hj
              exact mem_image.mpr ⟨t, by simpa using h2, h1⟩)
          _ ≤ _ := card_image_le
          _ = (univ.filter fun t => f (dst e) t = i).card :=
              card_perm (π e) (fun t => f (dst e) t = i)
          _ = _ := hcnt' _ _
    · intro e A N
      have hN : ∀ t, f (src e) t ∈ A → f (dst e) (π e t) ∈ N := fun t ht => by
        simp only [N, mem_filter, mem_univ, true_and]
        exact ⟨_, ht, hR e t⟩
      let U := univ.filter (fun t => f (dst e) (π e t) ∈ N)
      have hU : ∑ j ∈ N, P (dst e) j = U.card := by
        simp only [U]
        rw [card_perm (π e) (fun t => f (dst e) t ∈ N)]
        rw [card_eq_sum_card_fiberwise (f := f (dst e))
          (s := univ.filter fun t => f (dst e) t ∈ N) (t := N)
          (by intro t ht; simpa using ht)]
        apply sum_congr rfl
        intro j hj
        rw [← hcnt']
        congr 1
        ext t
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨by rw [h]; exact hj, h⟩, fun h => h.2⟩
      have hsplit := card_filter_add_card_filter_not (s := U) (fun t => f (src e) t ∈ A)
      have hA : (U.filter fun t => f (src e) t ∈ A).card = ∑ i ∈ A, P (src e) i := by
        rw [card_eq_sum_card_fiberwise (f := f (src e))
          (s := U.filter fun t => f (src e) t ∈ A) (t := A)
          (by intro t ht; simp only [mem_coe, mem_filter] at ht ⊢; exact ht.2)]
        apply sum_congr rfl
        intro i hi
        rw [← hcnt']
        congr 1
        ext t
        simp only [U, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨_, h3⟩
          exact h3
        · intro h
          exact ⟨⟨hN t (by rw [h]; exact hi), by rw [h]; exact hi⟩, h⟩
      have hB : ∑ i ∈ univ \ A, (N.filter fun j => (e,i,j) ∈ Fs).card ≤
          (U.filter fun t => ¬ f (src e) t ∈ A).card := by
        rw [card_eq_sum_card_fiberwise (f := f (src e))
          (s := U.filter fun t => ¬ f (src e) t ∈ A) (t := univ \ A)
          (by intro t ht; simp only [mem_coe, mem_filter, mem_sdiff, mem_univ, true_and] at ht ⊢
              exact ht.2)]
        apply sum_le_sum
        intro i hi
        calc (N.filter fun j => (e,i,j) ∈ Fs).card
            ≤ (((U.filter fun t => ¬ f (src e) t ∈ A).filter fun t => f (src e) t = i).image
                (fun t => f (dst e) (π e t))).card := card_le_card (by
              intro j hj
              obtain ⟨hjN, hjF⟩ := mem_filter.mp hj
              obtain ⟨t, h1, h2⟩ : ∃ t, f (src e) t = i ∧ f (dst e) (π e t) = j := hFG _ hjF
              have hiA : i ∉ A := (mem_sdiff.mp hi).2
              refine mem_image.mpr ⟨t, ?_, h2⟩
              simp only [U, mem_filter, mem_univ, true_and]
              exact ⟨⟨by rw [h2]; exact hjN, by rw [h1]; exact hiA⟩, h1⟩)
          _ ≤ _ := card_image_le
      have : ∑ i ∈ A, P (src e) i + ∑ i ∈ univ \ A, (N.filter fun j => (e,i,j) ∈ Fs).card ≤
          ∑ j ∈ N, P (dst e) j := ar2 hU hsplit hA hB
      exact this
  · rintro ⟨F, hFR, hcount, hconn, hdeg, hhall⟩
    let nr : Fin m → Fin q → Nat := fun e i => (univ.filter fun j => F e i j).card
    let nc : Fin m → Fin q → Nat := fun e j => (univ.filter fun i => F e i j).card
    have hnr : ∀ e, ∑ i, nr e i = ∑ j, nc e j := by
      intro e
      simp only [nr, nc, card_filter]
      exact sum_comm
    have tot : ∀ v, ∑ c, P v c = 1 * d := fun v => by rw [hp v, one_mul]
    have hT : ∀ e, ∃ T : Fin q → Fin q → Nat, (∀ i j, 0 < T i j → R e i j) ∧
        (∀ i, ∑ j, T i j = P (src e) i - nr e i) ∧ ∀ j, ∑ i, T i j = P (dst e) j - nc e j := by
      intro e
      apply gale (R e)
      · have h1 : ∑ i, (P (src e) i - nr e i) = ∑ i, P (src e) i - ∑ i, nr e i :=
          sum_tsub_distrib _ (fun i _ => (hdeg e i).1)
        have h2 : ∑ j, (P (dst e) j - nc e j) = ∑ j, P (dst e) j - ∑ j, nc e j :=
          sum_tsub_distrib _ (fun j _ => (hdeg e j).2)
        rw [h1, h2, hp, hp, hnr]
      · intro A
        let N := univ.filter (fun j => ∃ i ∈ A, R e i j)
        show ∑ i ∈ A, (P (src e) i - nr e i) ≤ ∑ j ∈ N, (P (dst e) j - nc e j)
        have hncN : ∑ j ∈ N, nc e j =
            ∑ i ∈ A, nr e i + ∑ i ∈ univ \ A, (N.filter fun j => F e i j).card := by
          have h1 : ∑ j ∈ N, nc e j = ∑ i, (N.filter fun j => F e i j).card := by
            simp only [nc, card_filter]
            exact sum_comm
          rw [h1, ← sum_sdiff (subset_univ A), add_comm]
          congr 1
          apply sum_congr rfl
          intro i hi
          simp only [nr]
          congr 1
          ext j
          simp only [N, mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨⟨i, hi, hFR e i j h⟩, h⟩⟩
        have a1 : ∑ i ∈ A, (P (src e) i - nr e i) = ∑ i ∈ A, P (src e) i - ∑ i ∈ A, nr e i :=
          sum_tsub_distrib _ (fun i _ => (hdeg e i).1)
        have a2 : ∑ j ∈ N, (P (dst e) j - nc e j) = ∑ j ∈ N, P (dst e) j - ∑ j ∈ N, nc e j :=
          sum_tsub_distrib _ (fun j _ => (hdeg e j).2)
        have a3 : ∑ i ∈ A, nr e i ≤ ∑ i ∈ A, P (src e) i :=
          sum_le_sum (fun i _ => (hdeg e i).1)
        have H : ∑ i ∈ A, P (src e) i + ∑ i ∈ univ \ A, (N.filter fun j => F e i j).card ≤
            ∑ j ∈ N, P (dst e) j := hhall e A
        rw [a1, a2]
        exact ar1 a3 hncN H
    choose T' hT'R hT'row hT'col using hT
    let T : Fin m → Fin q → Fin q → Nat := fun e i j => T' e i j + if F e i j then 1 else 0
    have ht : ∀ e c, (∑ j, T e c j) = P (src e) c ∧ (∑ j, T e j c) = P (dst e) c := by
      intro e c
      simp only [T]
      constructor
      · rw [sum_add_distrib, hT'row, ← card_filter]
        exact Nat.sub_add_cancel (hdeg e c).1
      · rw [sum_add_distrib, hT'col, ← card_filter]
        exact Nat.sub_add_cancel (hdeg e c).2
    obtain ⟨f, hf, ex⟩ := initial src dst P T tot ht
    obtain ⟨π, ok, same⟩ := optimal src dst ex cover
    have px : ∀ z : Fin n × Fin (1*d), 0 < P z.1 (f z.1 z.2) := by
      intro z
      rw [← hf z.1 (f z.1 z.2)]
      simp only [count]
      exact card_pos.mpr ⟨z.2, by simp⟩
    refine ⟨π, f, ?_, ?_, ?_⟩
    · intro x y
      have hl := hconn (x.1, f x.1 x.2) (y.1, f y.1 y.2) (px x) (px y)
      have hl' : ReflTransGen (Link src dst T) (x.1, f x.1 x.2) (y.1, f y.1 y.2) := by
        refine rtg_mono ?_ hl
        rintro u w ⟨e, h | h⟩
        · exact ⟨e, .inl ⟨h.1, h.2.1, by simp [T, h.2.2]⟩⟩
        · exact ⟨e, .inr ⟨h.1, h.2.1, by simp [T, h.2.2]⟩⟩
      exact (result src dst ok same x y).mpr hl'
    · intro e t
      have h := ok e (f (src e) t) (f (dst e) (π e t))
      have hpos : 0 < T e (f (src e) t) (f (dst e) (π e t)) := by
        rw [← h]
        simp only [count]
        exact card_pos.mpr ⟨t, by simp⟩
      simp only [T] at hpos
      by_cases hF : F e (f (src e) t) (f (dst e) (π e t))
      · exact hFR _ _ _ hF
      · rw [if_neg hF] at hpos
        exact hT'R e _ _ (by rwa [Nat.add_zero] at hpos)
    · intro v c
      rw [Nat.one_mul (P v c)]
      exact hf v c
