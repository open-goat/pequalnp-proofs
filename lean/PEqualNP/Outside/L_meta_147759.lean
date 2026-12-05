import PEqualNP.Defs
import Mathlib.Tactic

namespace PEqualNP.Outside.L_meta_147759

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fixed : Stat → Bool
  | .const _ => true
  | .wire _ => false

def dead (W : List Stat) : Finset Nat :=
  (range W.length).filter fun i => fixed (W.getD i (.const false))

theorem fresh (W : List Stat) : W.length ∉ dead W := by simp [dead]

theorem snoc (W : List Stat) (s : Stat) :
    dead (W++[s]) = if fixed s then insert W.length (dead W) else dead W := by
  ext i
  by_cases hi : i = W.length
  · subst i
    cases h : fixed s <;> simp [dead,getD_snoc_eq,h]
  · have len : i < W.length+1 ↔ i < W.length := by omega
    cases h : fixed s <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte,Finset.mem_insert,hi,false_or,
        dead,Finset.mem_filter,Finset.mem_range,List.length_append,List.length_singleton,len,
        getD_snoc_ne _ _ _ _ hi]

def backOne (base : Nat) (g : Gate) (N : Finset Nat) : Finset Nat :=
  if base ∈ N then N.erase base ∪ g.inputs.toFinset else N

def backward : Nat → List Gate → Finset Nat → Finset Nat
  | _, [], N => N
  | base, g::gs, N => backOne base g (backward (base+1) gs N)

abbrev monoGate (g : Gate) := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem localCost (op : GateOp) (m : Nat) (ins : List Stat) (hop : op = .and ∨ op = .or)
    (size : ins.length ≤ 2) :
    (ins.filter fixed).length + (simplify op m ins).1.toList.length ≤
      1 + (fixed (simplify op m ins).2).toNat := by
  rcases hop with rfl | rfl <;>
    rcases ins with _ | ⟨x, _ | ⟨y, _ | ⟨z,rs⟩⟩⟩ <;>
    (try cases x) <;> (try cases y) <;> (try casesm* Bool) <;>
    first | rfl | decide | simp_all [simplify,simpAnd,simpOr,fixed,List.filter_cons]

theorem emittedMono (op : GateOp) (m : Nat) (ins : List Stat) (hop : op = .and ∨ op = .or)
    (g : Gate) (hg : g ∈ (simplify op m ins).1.toList) : monoGate g := by
  rcases hop with rfl | rfl <;>
    rcases ins with _ | ⟨x, _ | ⟨y, _ | ⟨z,rs⟩⟩⟩ <;>
    (try cases x) <;> (try cases y) <;>
    simp [simplify,simpAnd,simpOr] at hg <;> subst g <;> simp [monoGate]

theorem constantInputs (W : List Stat) (I : List Nat) :
    (I.toFinset ∩ dead W).card ≤ ((I.map fun i => W.getD i (.const false)).filter fixed).length := by
  let ok := fun i => fixed (W.getD i (.const false))
  have sub : I.toFinset ∩ dead W ⊆ (I.filter ok).toFinset := by
    intro i h
    obtain ⟨hI,hW⟩ := Finset.mem_inter.mp h
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hI,(Finset.mem_filter.mp hW).2⟩)
  have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le (I.filter ok))
  simpa only [List.filter_map,List.length_map,Function.comp_def,ok] using hc

theorem localBudget (n : Nat) (acc : List Stat × List Gate) (g : Gate) (good : monoGate g)
    (N : Finset Nat) :
    ((backOne acc.1.length g N) ∩ dead acc.1).card + (elimStep n acc g).2.length ≤
      (N ∩ dead (elimStep n acc g).1).card + acc.2.length + 1 := by
  let ins := g.inputs.map fun i => acc.1.getD i (.const false)
  let r := simplify g.op (n+acc.2.length) ins
  have cost := localCost g.op (n+acc.2.length) ins good.1 (by simpa [ins] using good.2)
  change _ + r.1.toList.length ≤ 1 + (fixed r.2).toNat at cost
  change _ + (acc.2++r.1.toList).length ≤ (N ∩ dead (acc.1++[r.2])).card + _ + 1
  rw [snoc,List.length_append]
  by_cases hit : acc.1.length ∈ N
  · rw [backOne,if_pos hit,Finset.union_inter_distrib_right]
    have h₁ := Finset.card_union_le (N.erase acc.1.length ∩ dead acc.1) (g.inputs.toFinset ∩ dead acc.1)
    have h₂ : (N.erase acc.1.length ∩ dead acc.1).card ≤ (N ∩ dead acc.1).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset ..))
    have h₃ := constantInputs acc.1 g.inputs
    change _ ≤ (ins.filter fixed).length at h₃
    have outside : acc.1.length ∉ N ∩ dead acc.1 := fun h => fresh _ (Finset.mem_inter.mp h).2
    cases st : fixed r.2 with
    | false => simp only [st,Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,↓reduceIte] at cost ⊢; omega
    | true =>
      have eq : N ∩ insert acc.1.length (dead acc.1) = insert acc.1.length (N ∩ dead acc.1) := by
        ext i; simp only [Finset.mem_inter,Finset.mem_insert]; grind
      simp only [st,Bool.toNat_true,↓reduceIte,eq,Finset.card_insert_of_notMem outside] at cost ⊢
      omega
  · rw [backOne,if_neg hit]
    have le : r.1.toList.length ≤ 1 := toList_length_le _
    cases st : fixed r.2 with
    | false => simp [st]; omega
    | true =>
      have h : N ∩ dead acc.1 ⊆ N ∩ insert acc.1.length (dead acc.1) :=
        Finset.inter_subset_inter_left (Finset.subset_insert ..)
      have := Finset.card_le_card h
      simp [st]; omega

theorem account (n : Nat) (gs : List Gate) (ok : ∀ g ∈ gs, monoGate g)
    (acc : List Stat × List Gate) (N : Finset Nat) :
    (backward acc.1.length gs N ∩ dead acc.1).card + (elim n gs acc).2.length ≤
      (N ∩ dead (elim n gs acc).1).card + acc.2.length + gs.length := by
  induction gs generalizing acc N with
  | nil => simp [backward,elim]
  | cons g gs ih =>
    let next := elimStep n acc g
    have l : next.1.length = acc.1.length+1 := by simp [next,elimStep]
    have first := localBudget n acc g (ok g List.mem_cons_self) (backward next.1.length gs N)
    have rest := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) next N
    change _ + next.2.length ≤ (backward next.1.length gs N ∩ dead next.1).card + _ + 1 at first
    rw [l] at first rest
    change (backOne acc.1.length g (backward (acc.1.length+1) gs N) ∩ dead acc.1).card +
      (elim n gs next).2.length ≤ (N ∩ dead (elim n gs next).1).card + _ + (gs.length+1)
    omega

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem supports (n : Nat) (gs : List Gate) (N : Finset Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (same : ∀ i ∈ backward n gs N, x.getD i false = y.getD i false) :
    ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs generalizing n N x y with
  | nil => exact same
  | cons g gs ih =>
    let R := backward (n+1) gs N
    have small : ∀ i ∈ backOne n g R, x.getD i false = y.getD i false := same
    apply ih (n+1) N (x++[_]) (y++[_]) (by simp [hx]) (by simp [hy])
    intro i hi
    change i ∈ R at hi
    rw [getD_snoc,getD_snoc,hx,hy]
    by_cases e : i=n
    · subst i
      simp only [ite_true]
      apply congrArg g.op.eval
      apply List.map_congr_left
      intro t ht
      apply small
      rw [backOne,if_pos hi]
      exact mem_union_right _ (List.mem_toFinset.mpr ht)
    · simp only [e,ite_false]
      apply small
      by_cases present : n∈R
      · rw [backOne,if_pos present]
        exact mem_union_left _ (mem_erase.mpr ⟨e,hi⟩)
      · simpa [backOne,present] using hi

theorem chain_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [chain_snoc, chain_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

theorem needs_all {n m : Nat} (A : Fin n → Fin m → Bool) (C : Circuit)
    (hC : Monotone2 C) (hR : Represents A C)
    (row : ∀ u, ∃ v, A u v = true ∧ ∃ w, A w v = false)
    (col : ∀ v, ∃ u, A u v = true ∧ ∃ w, A u w = false) :
    Finset.range (n+m) ⊆ backward (n+m) C.gates {C.output} := by
  let S := backward (n+m) C.gates {C.output}
  have hS := supports (n+m) C.gates {C.output}
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ P, C.eval (inp (n + m) P) =
      (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl

  have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
    intro P w hw
    rw [hev, hev]
    refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
    rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
    have : i ≠ w := fun e => hw (e ▸ hi)
    tauto
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
      C.eval (inp (n + m) Q) = true := by
    intro P Q hPQ
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v
    rw [← oneEach_eq]; exact hR u v
  have hL : ∀ u : Fin n, (u : ℕ) ∈ S := by
    intro u
    obtain ⟨v, h1, u', h2⟩ := row u
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v : Fin m, n + (v : ℕ) ∈ S := by
    intro v
    obtain ⟨u, h1, w, h2⟩ := col v
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  intro i hi
  have bound := mem_range.mp hi
  by_cases small : i<n
  · exact hL ⟨i,small⟩
  · have he : n+(i-n)=i := by omega
    exact he ▸ hRr ⟨i-n,by omega⟩

theorem preservesMono (n : Nat) (gs : List Gate) (good : ∀ g ∈ gs, monoGate g) (a : List Stat × List Gate)
    (old : ∀ g ∈ a.2, monoGate g) : ∀ g ∈ (elim n gs a).2, monoGate g := by
  induction gs generalizing a with
  | nil => exact old
  | cons g gs ih =>
    apply ih (fun q hq => good q (List.mem_cons_of_mem _ hq))
    intro q hq
    rcases List.mem_append.mp hq with prev | added
    · exact old _ prev
    · exact emittedMono _ _ _ (good g List.mem_cons_self).1 q added

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def slot {a b : Nat} : Fin a ⊕ Fin b → Nat
  | .inl i => i.val
  | .inr j => a+j.val

theorem slot_bound {a b : Nat} (i : Fin a ⊕ Fin b) : slot i < a+b := by
  rcases i with i | j <;> simp only [slot] <;> omega

theorem slot_injective {a b : Nat} : Function.Injective (@slot a b) := by
  intro t u h
  cases t with
  | inl i =>
    cases u with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr j => change i.val = a+j.val at h; omega
  | inr i =>
    cases u with
    | inl j => change a+i.val = j.val at h; omega
    | inr j => exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

def previous {n m k j : Nat} (f : Fin k → Fin n) (g : Fin j → Fin m) (t : Fin k ⊕ Fin j) : Nat :=
  slot (t.map f g)

theorem previous_inj {n m k j : Nat} {f : Fin k → Fin n} {g : Fin j → Fin m}
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (previous f g) := by
  intro t u h
  have same := slot_injective h
  cases t <;> cases u <;> simp_all [Sum.map,hf.eq_iff,hg.eq_iff]

noncomputable def tag {α : Type} (old new : α → Nat) (i : Nat) : Stat := by
  classical
  exact if h : ∃ t, old t=i then Stat.wire (new h.choose) else Stat.const false

theorem tag_hit {α : Type} {old new : α → Nat} (inj : Function.Injective old) (t : α) :
    tag old new (old t) = .wire (new t) := by
  classical
  have hit : ∃ u, old u = old t := ⟨t,rfl⟩
  rw [tag,dif_pos hit,inj hit.choose_spec]

theorem tag_miss {α : Type} {old new : α → Nat} {i : Nat} (miss : ¬ ∃ t, old t=i) :
    tag old new i = .const false := by
  classical
  simp [tag,miss]

noncomputable def start {n m k j : Nat} (f : Fin k → Fin n) (g : Fin j → Fin m) :=
  List.ofFn (fun i : Fin (n+m) => tag (previous f g) (@slot k j) i.val)

theorem start_getD {n m k j : Nat} (f : Fin k → Fin n) (g : Fin j → Fin m) (i : Nat) :
    (start f g).getD i (.const false) = tag (previous f g) (@slot k j) i := by
  by_cases inRange : i < n+m
  · simp [start,List.getD_eq_getElem?_getD,inRange]
  · have miss : ¬∃ t, previous f g t=i := by
      rintro ⟨t,rfl⟩
      exact inRange (slot_bound (t.map f g))
    simp [start,List.getD_eq_getElem?_getD,inRange,tag_miss miss]

theorem fixed_count {n m k j : Nat} {f : Fin k → Fin n} {g : Fin j → Fin m}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (dead (start f g)).card = (n+m)-(k+j) := by
  classical
  let used := Finset.univ.image (previous f g)
  have bound : used ⊆ Finset.range (n+m) := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (slot_bound (t.map f g))
  have card : used.card=k+j := by
    simp [used,Finset.card_image_of_injective _ (previous_inj hf hg)]
  have equ : dead (start f g) = Finset.range (n+m) \ used := by
    ext i
    simp only [dead,Finset.mem_filter,List.length_ofFn,start_getD,Finset.mem_sdiff,Finset.mem_range]
    change (_ ∧ fixed (tag (previous f g) slot i) = true) ↔ _
    by_cases present : ∃ t, previous f g t = i
    · obtain ⟨t,rfl⟩ := present
      simp [used,tag_hit (previous_inj hf hg),fixed]
    · have none : i ∉ used := by simpa [used] using present
      simp [tag_miss present,none,fixed,start]
  rw [equ,Finset.card_sdiff_of_subset bound,Finset.card_range,card]

theorem val_map (X : List Bool) (M : List Stat) (i : Nat) :
    (M.map (Stat.val X)).getD i false = (M.getD i (.const false)).val X := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases M[i]? <;> rfl

theorem slot_read {a b : Nat} (u : Fin a) (v : Fin b) (t : Fin a ⊕ Fin b) :
    (oneEach u v).getD (slot t) false = decide (t = .inl u ∨ t = .inr v) := by
  rw [oneEach_eq,inp_getD]
  simp only [slot_bound t,true_and,Finset.mem_insert,Finset.mem_singleton,decide_eq_decide]
  change (slot t = slot (Sum.inl u : Fin a ⊕ Fin b) ∨ slot t = slot (Sum.inr v : Fin a ⊕ Fin b)) ↔ _
  simp only [slot_injective.eq_iff]

theorem lift_pair {n m k j : Nat} {f : Fin k → Fin n} {g : Fin j → Fin m}
    (hf : Function.Injective f) (hg : Function.Injective g) (y : Fin k) (z : Fin j) :
    (start f g).map (Stat.val (oneEach y z)) = oneEach (f y) (g z) := by
  classical
  apply List.ext_getElem
  · simp [start,oneEach]
  · intro i h₁ h₂
    rw [← List.getD_eq_getElem _ false h₁,← List.getD_eq_getElem _ false h₂]
    rw [val_map,start_getD]
    by_cases hit : ∃ t, previous f g t=i
    · obtain ⟨t,rfl⟩ := hit
      rw [tag_hit (previous_inj hf hg)]
      change (oneEach y z).getD (slot t) false = (oneEach (f y) (g z)).getD (slot (t.map f g)) false
      rw [slot_read,slot_read]
      cases t <;> simp_all [Sum.map,hf.eq_iff,hg.eq_iff]
    · rw [tag_miss hit,oneEach_eq (f y) (g z),inp_getD]
      have missY : i ≠ (f y).val := fun e => hit ⟨.inl y,e.symm⟩
      have missZ : i ≠ n+(g z).val := fun e => hit ⟨.inr z,e.symm⟩
      simp [Stat.val,missY,missZ]

theorem lift_empty {n m k j : Nat} (f : Fin k → Fin n) (g : Fin j → Fin m) :
    (start f g).map (Stat.val (inp (k+j) ∅)) = inp (n+m) ∅ := by
  classical
  apply List.ext_getElem
  · simp [start,inp]
  · intro i h₁ h₂
    rw [← List.getD_eq_getElem _ false h₁,← List.getD_eq_getElem _ false h₂]
    rw [val_map,start_getD,inp_getD]
    by_cases hit : ∃ t, previous f g t=i
    · rw [tag,dif_pos hit]
      change (inp (k+j) ∅).getD _ false = _
      rw [inp_getD]
      simp
    · simp [tag_miss hit,Stat.val]

theorem start_valid {n m k j : Nat} (f : Fin k → Fin n) (g : Fin j → Fin m) (x : List Bool) :
    Inv (k+j) x ((start f g).map (Stat.val x)) (start f g,[]) := by
  classical
  refine ⟨by simp,fun i => ⟨?_,(val_map x (start f g) i).symm⟩⟩
  rw [start_getD]
  by_cases hit : ∃ t, previous f g t=i
  · simpa [tag,hit,Stat.Valid] using (slot_bound hit.choose)
  · simp [tag_miss hit,Stat.Valid]

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem restriction (n m k j : ℕ) (A : Fin n → Fin m → Bool) (f : Fin k → Fin n) (g : Fin j → Fin m)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (left : ∀ a, ∃ b, A a b = true ∧ ∃ a', A a' b = false)
    (right : ∀ b, ∃ a, A a b = true ∧ ∃ b', A a b' = false)
    (kept : ∃ y z, A (f y) (g z) = true) (s : ℕ) (given : RepSizeAtMost A s) :
    ∃ t : ℕ, RepSizeAtMost (fun y z => A (f y) (g z)) t ∧ t+(n-k)+(m-j) ≤ s := by
  classical
  obtain ⟨C,mc,size,rep⟩ := given
  have ok (q : Gate) (hq : q ∈ C.gates) : monoGate q := by simpa [monoGate] using mc q hq
  let src := start f g
  let dest := elim (k+j) C.gates (src,[])
  let out := dest.1.getD C.output (.const false)
  have sem (X : List Bool) (len : X.length=k+j) :
      out.val (wiresFrom dest.2 X) = C.eval (src.map (Stat.val X)) := by
    have inv := inv_elim (k+j) X len C.gates (src.map (Stat.val X)) (src,[])
      (fun q hq => ⟨(ok q hq).1.imp_right Or.inl,(ok q hq).2⟩) (start_valid f g X)
    exact (inv.2 C.output).2
  obtain ⟨y,z,edge⟩ := kept
  have truth := sem (oneEach y z) (by simp [oneEach])
  change _ = C.eval ((start f g).map (Stat.val _)) at truth
  rw [lift_pair hf hg,rep,edge] at truth
  have zero := sem (inp (k+j) ∅) (by simp [inp])
  change _ = C.eval ((start f g).map (Stat.val _)) at zero
  rw [lift_empty] at zero
  obtain ⟨v,_,u,noEdge⟩ := left (f y)
  have zeroVal : C.eval (inp (n+m) ∅) = false := by
    by_contra! nonzero
    have good : C.eval (inp (n+m) ∅) = true := by cases e : C.eval (inp (n+m) ∅) <;> simp_all
    have reach := mono C.gates (fun q hq => (mc q hq).1) (inp (n+m) ∅) (oneEach u v)
      (by simp [inp,oneEach]) (fun i hi => by rw [inp_getD] at hi; simp at hi) C.output good
    change C.eval (oneEach u v)=true at reach
    rw [rep,noEdge] at reach
    contradiction
  rw [zeroVal] at zero
  obtain ⟨index,outeq⟩ : ∃ i, out = .wire i := by
    cases e : out with
    | const b => rw [e] at truth zero; change b=true at truth; change b=false at zero; simp_all
    | wire i => exact ⟨i,rfl⟩
  let D : Circuit := ⟨dest.2,index⟩
  refine ⟨D.size,⟨D,?_,le_rfl,?_⟩,?_⟩
  · intro q hq
    have := preservesMono (k+j) C.gates ok (src,[]) (by simp) q hq
    simpa [monoGate] using this
  · intro p q
    have h := sem (oneEach p q) (by simp [oneEach])
    change _ = C.eval ((start f g).map (Stat.val _)) at h
    rw [outeq,lift_pair hf hg,rep] at h
    exact h
  · have dep := needs_all A C mc rep left right
    have initLen : src.length=n+m := by simp [src,start]
    have paid := account (k+j) C.gates ok (src,[]) {C.output}
    change (backward src.length C.gates {C.output} ∩ dead src).card + dest.2.length ≤
      ({C.output} ∩ dead dest.1).card + 0 + C.gates.length at paid
    have intersection : backward src.length C.gates {C.output} ∩ dead src = dead src := by
      rw [initLen,Finset.inter_eq_right]
      intro i hi
      apply dep
      exact initLen ▸ (Finset.mem_filter.mp hi).1
    have noCharge : C.output ∉ dead dest.1 := by
      intro h
      have flag := (Finset.mem_filter.mp h).2
      change fixed out = true at flag
      rw [outeq] at flag
      contradiction
    rw [intersection,show ({C.output} : Finset Nat) ∩ dead dest.1 = ∅ by simp [noCharge],
      Finset.card_empty,fixed_count hf hg] at paid
    have mBound : k ≤ n := by simpa using Fintype.card_le_of_injective f hf
    have nBound : j ≤ m := by simpa using Fintype.card_le_of_injective g hg
    change C.gates.length ≤ s at size
    change dest.2.length + (n-k)+(m-j) ≤ s
    omega

end PEqualNP.Outside.L_meta_147759

theorem PEqualNP.Outside.L_meta_147759 : ∀ (n m k j : ℕ) (A : Fin n → Fin m → Bool) (f : Fin k → Fin n) (g : Fin j → Fin m),
  Function.Injective f → Function.Injective g →
  (∀ a, ∃ b, A a b = true ∧ ∃ a', A a' b = false) →
  (∀ b, ∃ a, A a b = true ∧ ∃ b', A a b' = false) →
  (∃ y z, A (f y) (g z) = true) →
  ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost A s →
    ∃ t : ℕ, PEqualNP.Represents.RepSizeAtMost (fun (y : Fin k) (z : Fin j) => A (f y) (g z)) t ∧
      t + (n - k) + (m - j) ≤ s := by
  exact PEqualNP.Outside.L_meta_147759.restriction
