import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75700__k7

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def targetF : (Fin 6 → Bool) → Bool :=
  fun x => (18369895671268307136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩
      , ⟨GateOp.and, [5, 0]⟩
      , ⟨GateOp.or, [2, 7]⟩
      , ⟨GateOp.and, [6, 8]⟩
      , ⟨GateOp.or, [0, 1]⟩
      , ⟨GateOp.and, [4, 10]⟩
      , ⟨GateOp.or, [9, 11]⟩ ]
    output := 12 }

lemma upper : HasCircuitSize 6 targetF 7 := by
  refine ⟨wit, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

lemma normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

lemma normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

lemma wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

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

lemma simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

lemma simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

lemma simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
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

lemma getD_snoc_ne {α : Type} (L : List α) (S d : α) (k : ℕ) (h : k ≠ L.length) :
    (L ++ [S]).getD k d = L.getD k d := by
  by_cases hlt : k < L.length
  · exact List.getD_append _ _ _ _ hlt
  · have hge : L.length + 1 ≤ k := by omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma getD_snoc_eq {α : Type} (L : List α) (S d : α) :
    (L ++ [S]).getD L.length d = S := by simp

lemma elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

lemma toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

lemma elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

lemma elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

lemma elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

lemma Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

lemma Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

lemma inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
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
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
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

lemma wiresFrom_agree_noread (k : ℕ) (gs : List Gate) (hno : ∀ g ∈ gs, k ∉ g.inputs) :
    ∀ (w1 w2 : List Bool), w1.length = w2.length → k < w1.length →
      (∀ i, i ≠ k → w1.getD i false = w2.getD i false) →
      ∀ i, i ≠ k → (wiresFrom gs w1).getD i false = (wiresFrom gs w2).getD i false := by
  induction gs with
  | nil => intro w1 w2 _ _ hag i hi; exact hag i hi
  | cons g gs ih =>
    intro w1 w2 hlen hk hag i hi
    have h1 : wiresFrom (g :: gs) w1 =
        wiresFrom gs (w1 ++ [g.op.eval (g.inputs.map fun j => w1.getD j false)]) := rfl
    have h2 : wiresFrom (g :: gs) w2 =
        wiresFrom gs (w2 ++ [g.op.eval (g.inputs.map fun j => w2.getD j false)]) := rfl
    rw [h1, h2]
    apply ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [hlen]) (by simp; omega)
    · intro j hj
      by_cases hjl : j = w1.length
      · subst hjl
        rw [getD_snoc_eq, hlen, getD_snoc_eq]
        congr 1
        apply List.map_congr_left
        intro a ha
        exact hag a (fun e => hno g List.mem_cons_self (e ▸ ha))
      · rw [getD_snoc_ne _ _ _ _ hjl, getD_snoc_ne _ _ _ _ (by omega)]
        exact hag j hj
    · exact hi

def insAt (n : ℕ) (k : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h1 : i.val < k.val then y ⟨i.val, by have := k.isLt; omega⟩
    else if h2 : i.val = k.val then b
    else y ⟨i.val - 1, by have := i.isLt; omega⟩

def initStatsAt (n : ℕ) (k : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn fun i : Fin (n + 1) =>
    if i.val < k.val then Stat.wire i.val
    else if i.val = k.val then Stat.const b
    else Stat.wire (i.val - 1)

lemma inv_initAt (n : ℕ) (k : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (insAt n k b y)) (initStatsAt n k b, []) := by
  refine ⟨by simp [initStatsAt], ?_⟩
  intro i
  by_cases hi : i < n + 1
  · simp only [initStatsAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true,
      Option.getD_some, insAt, wiresFrom, List.foldl_nil]
    by_cases h1 : i < k.val
    · have hi' : i < n := by have := k.isLt; omega
      simp [h1, Stat.Valid, Stat.val, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi']
    · by_cases h2 : i = k.val
      · simp [h2, Stat.Valid, Stat.val]
      · have hi' : i - 1 < n := by omega
        simp [h1, h2, Stat.Valid, Stat.val, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi']
  · simp [initStatsAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, Stat.Valid, Stat.val]

lemma gate_elim_at (n : ℕ) (k : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (t : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x k (!x k)) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (insAt n k b y) ≠ f (insAt n k b y'))
    (h : HasCircuitSize (n + 1) f t) :
    1 ≤ t ∧ HasCircuitSize n (fun y => f (insAt n k b y)) (t - 1) := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x; rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStatsAt n k b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (insAt n k b y))) acc := fun y =>
    inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_initAt n k b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (insAt n k b y) := by
    intro y; rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne; rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hb : (initStatsAt n k b).getD k.val (Stat.const false) = Stat.const b := by
      simp only [initStatsAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, dite_true,
        Option.getD_some, lt_irrefl, ↓reduceIte]
    have hread : ∃ g ∈ gs, k.val ∈ g.inputs := by
      by_contra hno
      push Not at hno
      have hout : C.output ≠ k.val := by
        intro e
        rw [e, hacc, elim_getD n k.val _ gs _ (by simp [initStatsAt]; have := k.isLt; omega)] at hst
        rw [show ((initStatsAt n k b, ([] : List Gate))).1 = initStatsAt n k b from rfl, hb] at hst
        cases hst
      obtain ⟨x, hx⟩ := hdep
      apply hx
      rw [← hevg, ← hevg]
      apply wiresFrom_agree_noread k.val gs hno _ _ (by simp) (by simp; have := k.isLt; omega)
      · intro i hi
        by_cases hlt : i < n + 1
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some]
          have hne : (⟨i, hlt⟩ : Fin (n + 1)) ≠ k := fun e => hi (congrArg Fin.val e)
          simp [Function.update_of_ne hne]
        · simp [List.getD_eq_getElem?_getD, hlt]
      · exact hout
    have hlt := elim_len_lt n k.val gs (initStatsAt n k b, []) hnok
      (by simp [initStatsAt]; have := k.isLt; omega) ⟨b, hb⟩ hread
    rw [← hacc] at hlt
    have hglen : gs.length = C.gates.length := by simp [hgs]
    have hcsz : C.gates.length ≤ t := hsz
    simp only [List.length_nil, zero_add] at hlt
    refine ⟨by omega, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), (by show acc.2.length ≤ t - 1; omega), ?_⟩
    intro y; have := hval y; rw [hst] at this; exact this

def f1 (y : Fin 5 → Bool) : Bool := targetF (insAt 5 ⟨2, by decide⟩ false y)
def f2 (z : Fin 4 → Bool) : Bool := f1 (insAt 4 ⟨2, by decide⟩ false z)

lemma step1 (t : ℕ) (h : HasCircuitSize 6 targetF t) :
    1 ≤ t ∧ HasCircuitSize 5 f1 (t - 1) :=
  gate_elim_at 5 ⟨2, by decide⟩ targetF false t
    ⟨fun i => (2 : ℕ).testBit i.val, by decide +kernel⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (9 : ℕ).testBit i.val, by decide +kernel⟩ h

lemma step2 (t : ℕ) (h : HasCircuitSize 5 f1 t) :
    1 ≤ t ∧ HasCircuitSize 4 f2 (t - 1) :=
  gate_elim_at 4 ⟨2, by decide⟩ f1 false t
    ⟨fun i => (17 : ℕ).testBit i.val, by decide +kernel⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (5 : ℕ).testBit i.val, by decide +kernel⟩ h

def fkWords : List Nat :=
  [ 0x10005b800000000000000000000000044768600000000000000004460000002b445684000000000000000000000000024800888000000006820000000023a001a0000000000000000000000019300000000000000000000000000005980000000000000000000000000000000000000000000000000000000008860e40033f00000000000000cf80044205c0014d800882cf40033c0000002ec4053400000000000000000000001be1fc3e000000000000010f40000007eced1680000000000000674000000e3000ce400000000000000008780005943b3a400000000000000000000006487143a000ce21cc3886e00000000000000000000000000000066e00000000000000000004580021b00066ccd4000000010d4340004560008e000000001150006680021a0006660000013f000cc80033100000000000660cbc000004520000000000000000000000000000000000021988f0006449f00000046c0019011c0014c96d0007440000023474000000000a60000000002c5972970000000029665a000c7a28000000000008640000013d44ecb000000000000e780052a898000008630c0000000001e4652254487394a0000010bc000000000000000085c000000000000008cb2b39aa4c000000010b470a2331c000000006550b0e60008560000022200088400000000000e5a92440002150000000000042900000000000394326141c9522ca40009c09e460e40c81600007016c00087c000000002bce3b2864e719480001be31e13c2664c0000013c84b0900028f000000c6a1e43a870e280000108e11421840000000000000000041f00000000000388c960f0000010747d41c000000e180051c000001170000020d80051a000000000000000000000000146000835064001c2648a2c00000830a2a0b8000000000018c0000020b41564600000414000a250d800000001910000002b80004806c8682700000104c000008240000032100000000000000000004110010414400081e000000000000000040e08f034b580000000000000000c800040c08400033800816000000000000008b00015a00000000000000000000002340009b000000000000000000040a22a0010c80063e000000000000000000000000000000000000000008120020403580e19800000001018001c100101418c040ab00c0031e0000000016a0dcc742e402000c70000000000010c0540001940000000000000000000a1c3c40109a0000000050c0000000042e2b200064000000000006360000013b18ca143bb1a632c6142317000a0c003165045a4b4167228000000007fe00000000000c5400000000ff8000007faff18a000000c4ce03fb226449fd312000000003112ccfe41e000000000000007f0000b280042c0000000000085540a800000009d000000000003f7428000000000000000000000000000000000000000000004e47c8007ec0ec00000000c407c18b4fe2687b800000000df98a00037987b0e00000000111426c35860f61ba000003f537cc2dfa3f32c8c28000000006f5f93f17e0fbc628007dc6253f1381b83d4880c4000848003ed612c218380000000000000000fb0003eb000000003060000000030531061c00000000fa800304186c0df48000000018100021e000000000009f5f4000378000000002c6f9c00000000000003e6000000000006020009bbe537630800300000439f20c17c6000000007c41d800000000f85f027c4f64d8868000009e93caff1e8bf8000007bef79eeafd118001ee2117b6f697e2fb000f657d3d84f0000003d7000f58000007aaf50000000008417cbd3000f497c2f7374000003d17a09dc000000000009a800000f3de72f60000000000000000107a0e4ec22c001b92c43cc860004ea4d0c3133000f34dc0f21560017aa7441a9cc003cc5e8bcde58007946dde4a0c4e414c2082702c03c0400a01a02c0481a, 0x1000000a990500000000000000000000000000000000000000000000000000000000000000000000000000253000000000000000000000000000266800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000948000000000000000099932e650000000000000000000000000000000a90eb0000000000000000000000000000000000000000000000000000000208000000000000000000000000264cc8000001c14c798c002628000005e8d34c42f27e4a880098640d6a800984b5128800000e05282d3983300002d22042906987d000000002d15a093c1eacf00000000000000000000000be495672cd598b2e5fcbe2a0000004bd978e025dcba9732e0004b796cdfc004b56fcdf5be00000000000000000000002ca9692ce594b19603a9649f8590939bdb7a95f2b926cad6f2de2564ab000000000000000001910129e5e0d2ac76eedd9bacaa3eedd0d23736e40000000000000254ca8498dc45194e496349b82c694e7da5304494a0a8000006de534024a49467d40136e347288000003e92865049f000000f9823002014000001d2048030200000004ac9e001274000000000024e000000000000009360000000000126800000000000000006da00000000001264000000000000049800000000000000db0000000000000000000000000000000dac00000000000001f258a000000003e2001b5000000000f849700000000000000da4000000007bdb4000000000f71a23da7b0f59ea0a2000002c4000000001240f9258000006ce000000003d20024a8000012500000000124db30006ca000000861a25dc000006c8000000d0000000000a2342000000000007a0a61a0000000004920000012519f58600000000922000000e819eb08000000000000000000000000000000d8c0000010a0000000014233924800000178000000001ec388002ec0000009416e6780000000092000000126334f38000000016080000015c25975000000002c00000008008457e000000000a0798000cc0f5240000001400000048f6c42d8f29236c20000000000000247000000d80000000012340035f0012300048b57c00000247106af40048a6bc000001229132200006a0940000000000067490b5d00000000000000000ba1203c80000000090e0000024657921a428000000000000000000000000001212418003c7208000001240e8a5c810009155db5c6b624434c806b4001ac94a13f1fd5d2b90011f80047d1fe208a4c7c5700015b800000910b9a4356cd600047b0000008f8b5338ad63d00008678a3cab4566000f09e005b1e000000336279210fe1ce00000000000000000008ef1da3a800000000000000011d1ab8006ac000000b42e4ac9aa8004831cc002b18e4000000e629000000000000d50cd240000000000000000011fa3e47a00238c708de0000046e6a68f0000000011b4000000000000046c00077e35800332000002b02e251da923b6a2661578006a01c0a334f8d4000001451ca8e91c8008d2d380000032e510a1b4d8d0d30ef00055c8e0cb34b69400156aac0000015594246ed2633c66196478ee9dc000002328900520023200055518ca080000118a308000000000000000000000000000000000008c00022fb4868e0022f0fd8bb170000003b716c000008b4d18000fc8b2001548000005c00045800000000000000000b79da5500000000054e000002a60000000045700000000000000000000000008d91a8008ad155a280054a390a019554915229aa38a47651a2a232800228aa13b0002281d789ea80eb00053e2754f00053a00119800000d111900089c8c4001d50011362644b000000000003a874e2500000000224a30000a707d80045e8b80000000112000000, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134e694d15ac0000000000000000000000000000000000000000000000000000000000000000000000000070b341c2000000000000000000026780070733800000000000000000000000000000000000000 ]

def certWords : List Nat :=
  [ 0x16a80e1a613a2780f26e81900b14001c4f00001a8f41a010c5dc3a350103460f275001c7906b1b213370ea0081a30557910801241cd380703e43c0290b29a43525a0b43546544000e3c834013104ac06402c4a012b3e0a3ca0000190500262041cd39938364c80401920c02401aa400b12c86b7021692884b6fa470628c21a00e07c87805001c798db1062c82d2a82642308907c2141b08105c1f00084a9a1254e2acc2f2b1248ad5c32a75adeec0b800148aa1552ac55c6bd2a05e5649c4d7015556d0157c40562a6956b3c552cecd683034ac76e40a1b781ea5c070f7605d5ab8654eb58d4825362080d182334e091e002e7680340034c6306a85209f2f60305094b13e1c0528509842b25c8549988645181277e1c5da00d79004c0032d630c8cd5cdb00e505f613f6104ed830002884f0a146434c0201ba3f07a34a2d10e279366af1cb0760101c99a001d4ab4b606acd411f2404849166d00727ec209db068ca904a0ac606c0201ecd8076010a2800072668a1900001d4ab4b606a08f921245279365f294000f1523613f1464ec3e000288d411f2422844f01ecd80100dda783d0f9141f10000740e1a623eaaa4ee6b80806eabc1e8d28a46e80003a070d392055727b3586503c6e311d7d13a00e50cd21416e84fdb993d6e451400000ea4d091f8d408091c3c24544890d11a4139a8fd49800490cb6b40d30182846709f0e029427cbe63d2e6014af63028c093bb0a2ed006bab038000d482501827cd00a116c29427cc58152d98dcaf62e28c093c005cecc13bab038000d382401827c380a109429569cb963b2c9428a3024ed006baf028001541a52f40304f8cd14220c52a509770165831a146049db02175a0f553ad600068c1184f95ec585200c3440544f8a01423fcd7cbe35b2ecd5cb7352df8d3b7d34adeedfb3db690edd581c146048d882076c085d683df7605c002a75ad27314095000f2009c9bc50254003c62a726b14095000f1129c99c50254003c305edb314095000f0017498c50254003bf0e325f14095000ef45bb6bc50254003bb0a2dab14095000ed810ac4c50254003b401ada714095000ecc13c96c50254003b1054da314095000ebc0a367c50254003ad07a68714095000eac0e36df7605c002b570c68bdd8170006c4104a1f7605c000a3025277dd8170018a04aca2f0e068007bb02f283c381a0009fc2bc9ff0e0680017b01f27bc381a0001bc0584f95ec585200c3440544f8a0352df8d3b7d34adeedfb3d54d35450b8536268bdd9f3146795db36a756687141e9c467a9871d2c4a7acd582900c251a111dc4e7b0d6843e3c0041d0e86ec784d79f5ea47d0371f2c3e7bf109f0c367b70e9eec567c400787034054d2a833469425704f1480304f87a3532d4d3cb4b7aced544d435e7d4d68433560a5da2c436268bdd9f3146795d59a1c507a7119ea61c74803094e3c007129eb6844741d0e8ea47d3139ec6ec784371f2142e17159f1c3a7bb0d9edc427c30f9ef001e1d534d502a6a58f1a7636695429a36352fc674b716d2cc254b11066bcfa9ad0866ac14bad6ceebdb43b36d2eedb59b1345eecf98a33caeacd0e283d388cf530e3a40184a71e003894f5b4223a0e8747523e989cf63763c21b8f962b3e3874f761b3db884f861f3de003c38a170a054d3b1734ab4cd1a5095c13c5200c13e284d4cb6b92d01554d335e7d4d68433560a5e036c36268bdd9f3146795d59a1c507a7119ea61c74803094e3c007129eb6844741d0e8ea47d3139ec6ec784371f2c567c70e9eec367b7109f0c3e7bc0078754caa0504d402a6a58c1a7982695699a34a12b8278a401827c3d5bd678ab1389af3eaace531ad086ac6529ab052abe523b45886c4d12b56dbeecf98a33caeacd0e283d388cf530e3a40184a71e003894f5b4223a0e8747523e989cf63763c21b8f962b3e3874f761b3db884f861f3de003c3aa6550281554d3, 0x1f0e0693f8572f603c00323626de9c0b8371ae4c3838a4f85b93c4e99984e803a760a450d6a9417064fc8213d4a49ce551450005e45227f0afe1c0d000ea491c382784f89d13d16f71ab5da38776b0105a70346980c2599749886825d0cd9701c04f00c142159d78147800b9db02176803451812001d4923a3e48890996a40a9e290d6b61b6f3a0071773785bc6217b01e001889782e05c8ba47c718c524b35f2dce2c3500a0de02c00381706e35c98704f09f03625b01c5dcde9730765bc1d1711331fd214900932181cc840d01a80517520a1b521d8231c5e56497b01e1bc05f8703400189b7a702e0dc687068e9e13ea5a01c5d5099731ba5c4b197737922d5dc8313d1fcb947d1681b1c596f4a45e45227924c5ec07800ea4c45c337e6f4e05c1b8d0e0de09ea7c9ce3a53d0522ec0393b91b2e60ed3991a4ea740b8899b281a648049b14246c40909081a03500a2ea414bc8a4f0e0693f8572f603c3780b000e05c1b8d0e09e13e16e0d8e2c0506d48a1ac4858e451624b606f016001c33810e09e4933058c0d589e25906c0201d804001d4923b4d6b2d749d03c0713990894200f194161412024fc5193d1a4000a2244484cb5203612740f48321128401e3282c2824049f8a30789649d8a527a5501ca37076010a2800001d4923a3e48890996a40a9ed85a6b4f6b2d196b80727e308a090d8b851e2814506c020a1831076010a2800001d4923b4d6b20e09e13a0789640403728c0f43e4531820001d23e69e0e09d8a50100dd1b03d0f91204593a9ca4f4aa039554d1c3bb451572cc254b11060ec0224151d5309dbaf028eb41e800ea491d1f2446229098732664353d599ad6f4285c530428401e2f3552824049f8a3079390a28006b611a638d07860bc0075248e91188a4261cc9990ab335ade85093c275394210706f51ec6d97401c5cdc11775909e2719712a45bc821791489f5c438c09172067cc5082d64a3c5d1844f8039414f91651e03601050c1883b0085140055c442ddc58db3196de4715b51fed1c3bcb3094d2c36cb716cd4c8a4bf19cd54464c133ce24c95c5492d6c234c71a0e3c2adcb10a0e5553451572c441d4c277e1c0d17b01ef00173ad07af0c17bbd16eeec28bb304eebc0a3ab038003a9247622c3990ab335ade85093c2740f27200a0d678c38a4f9189fcba00e2eee24b9ce20da47ac8331b00cad3d0524e65f13aa572e2548b79042f22913ba580de02cbd80f4fe15c0075248ec45873216ecde1c413f4f89e2718420e03a63d937f0e0680030e6ec9ecbbb890141ae670715a45e4522774b01bc05800ea491c9fa7c4f61b0b9ce20141ac3407149f214c506f016001c0a780d85d4828428f636c3800a2e803836a450d6240b9b822eeb22c7228b125b0b79042e2548bc8a40de02cbd80ff0e0680075248ee19bb13f4f8e053cce101c5ce669773ee5d5bc96f2085c4a91791485ec07f87034003a924727e9f13ba5801c5dd6397595c5ce5617b01fe1c0d0002f05b8b82754ae038bba4d2eb2b4b9b782f603fc381a0005e0b71704e65f02927b9669e6592779629d65827395e9fc2bf870340013e179148c48bc00e2eee02492bd2ea93cb9ad22e3300b7cbf0e13813ca284eea5d3ac314f6cad399ceb2a19ec7b2eb0e73ec1a27b02898bd80f000c45bd3446f0d19a53526b4e39ac38d4fae20071712c65dcde16f1885d4891730771fcb947d16924c414902425e56486c0141ac3497b01fe1c0d06f01600188b7a6f0e39c6a7db281c27000e2eec54bca822ea5a0b99672e2598b79132f603c0032d6c3260d44de27735c1d804001d4923a3e4889099355daaad51ad038278d326f80806ed281e8d28943cc0003a48153da303827a5518214200f179aa9412024fc5183c9ba51400000ea491d2224264d576aab546b40e1a613a279378039414f84fdf1c59479145a783601050c1883b00851400000ea491eaed55, 0x135a408d5ad4148030508cbb642c5bb0428f6621a19dc88ebec9e0072829e09fafe276bf6252ad070020a183106ed2558a2c07a5e1a33f4076010a280034a5e954b39352094d882034608cd3824146049d581c001d4923d4aa9c1c63fab3b6c2795717971e0248498520eb3e0d1930004388510c414c5804cf42f00f093978170d84d45681a692411000ea491c38c9865a7e4bc03c24e5e05c3613512644f8709e6e24c93791c4e2c8e37d0dcdec1f3941f4e48b6b8c090e081c38005aac9275c55856d55f5c733f6e4f35b72e974091dce3d172050dbe1416f03d1af4a8278062af6fe284a58a50a12c8264b40c93004d4b00c7308564cc432ab65d2ab972aa65c1aa9df5405755413757110d681a6c49a1b14138c61513203b2c88b7b2468acb2313278bac3e24a4343c0100cb104ad54cb58031c6c5dc380959f0c13bc2b7a50a0dcc2426907c4541c21706c9941815504d059060124266e24584e8fd9455639201c0f90f00a9241175300345d90d1a64547e0b52a51b4be0e90b29a43525a0b43546544787034ef45bbad07aefc38bb1054ebc0a3c8026f18a9bc005ced810bb401a28c097bb02e0038f20d48ec6c83b8c2ea5923e8b491e4803600a0d73c8b983b9213c4b889627a5501ca374f8974bc80668ee381d804482a3aa613ba9c3783780b001d4923a3e488c452132665ac9591b13abb556a8b81706e35c9b956f4df1c53787101c279ad76c0385ac06769c239a608db3848aca069b14246c4090001d4923a3e48890996a40a9ee05c1b8d72ad193e86b9e49649d90c69937e269426b6d501b00807b3c1aa93e6922c1ac067b225cec28feb284843600a0d61241d80428a002b1b2a0de02c0075248e8f92224264cc96aed55aa2e35be3880e09f41c13c9213c5f494200f175201412024fc5193b0f8000a223e4889099293c6b20f67800a0d61a03697290a2663f1630de02c003816f41c0b889601c5dcc496f6125d5f81737de5c5f74825711f9abc7c8f21a80506d16b2605c17900cdf8b4b7a50cde10b0712f32d8bacb25812c15f8a44a8e5456aaf59aab5662ab596aa5651ae9dd3367624343d54cb5d681a69241154e1bc5ec0786f016ecc13baf028eb41efbb02e003a924747c9118b31161cc9996b23642c4cd54ef01c5dd8a9752d05ccb39712cc5bc8997b01e001969789302e05227d593e1c0d0000e05e4031a627ac1e32a4106c020a1831076010a28000726680075248f5a5b003c24f1901b008684a101e9a595c13c5200c1433b41c99a6c211cd60155649381d804a96874d2c1213e1edd581c146048d4825362080d182334e093c381a79004c0075248e8f922311484c3993321ad353cd54cc35d3b81f37a7156dc2b3af028003a924747c91188a4261cc9990d4f5666b450ced02a695be1af5946b65e2a89d6294281a904a6c4101a304669c127bb02ef2009800ea491d1f2446229098732665ac8d90b133553367625455eb3556acc556b2cd74ea34a5e852850f7605de4013001d4923a3e488c452130e64ccb591b216266aa66aa89d64181e4e62762941cb536ae4566199fb8c471c538e0e227da32d77283e9c916d6b8a1dc60486b0105c103869c0d1c002d6980c2e8123b9c7a264365b90286621a0b7c2825d0cdb781ea5c07013c03050b8a6f60fadbce89306a1b00353580555924e076010a2800482a3aa613babcca6a70de14a141df87179004de315378894de002e76c085da00d146048d4825362080d182334e093c381a001d4923a3e488c452130e64ccb591b216266aa669a435d3a92d27c4ba9e52e000ea491d91b136f4e05c1b8d726d1c3838a71ce353db334eaccac999c2dd3a43625b4f29700075248ec8d89b7a702e0dc6b930e0e293e25d0141b4ce06b12164a19d892d81bc058007021c1c52794b89313b0522e40393997c4f6ccd3ab322ea590bb9bd2e258ec999c91e4823f9720d896cbc8a4, 0x183475887805a6849509811001c79963170073fc0490b2664350710711506d509095a10791a00021cc698ba0c0133f80717161c5bd869774245d5861736172095c48056e5ec078002f0c51beb7f0d6e4c071773125c58716f61a5d5861736172095c48056e1a80506d16ae5456b7e2d2df10bccd0a12d8bacb448e2902f1ae9fb2605c17900c1c4ab54f18cc4d1832c280c514ec174e50c13bc18154c64ec30f89041804802032424688099e801c0f90f00bd4c00d3424a84c08d17643470c5d2151442ca690d49682d0d5195100162a31b20f48a0c97b01e1bc05bc8026ecc13bb1055eec0bab20040038f20d48e9111f3162fa53cd601555c554d5b1934aa0e5704f1493f2b40d349208838956a9e31bdd817352094d882034608cd38247560700075248ec692223e61cc618ab2d6246ba7eb923493ec002476349111f31862acb589070ea46b8524fc2f4aa5be7bb02e000521a5724038ba9122e6374bb9102e23d4b78dc92620a4189e9022043600a0d67e9c78556fe172e5976b766766304696c1b5ad171694391be86e8bc61a27075b727989f0072763065a0532824349e8c08a4661a41968a065c1c0082860c41ea5e06e1bdb003569c0d1a617b358054d58549981ee5d0cd9701c04f00c1433e81d80428a002ab8c8aaa13aa80ae2f2018bd80f0de02d590027860bdd98277620a8d4825362080d182334e091e401376c085da00d1460480075248ec692223e630c5596b120e06b8521a49f6038b983b2e2264bb9382ea3e0b783a9201264206890c0e5c002db781e9c1038b7c281c6048b90284bd80f564009e002e76c085da00d000c68bc09f0d67e93c94200f128ee9412024fc5193d1a44ec3e03c24ed867c83932cd2429b470ee6b00a9ab0c92d4664b30945140024152090ce45571915542755015d5a069a490446a4129b104068c119a7048ec4153af028003a92476349111f31862acb58907035c69050cfa4985c8072760a45bc1d2753a09f44727b3209cc8d4860736204858a1225ddc817520a1a80527924c1b5c897112ce0016b820716f02edbe1092e4184bb068d3437b4f2e00d80403d4bc0ec02145000905482433905e40337b07d6dc2b38716570c73f870345ec07a7f0ae1bc05ab2004ed006bb6042eec28baf028003a931aaac9111f318aa8c55968701426b41c3619f2038b98dd2ee440b78dc2ea5924189e902206479206fa1badc8926fe172dd893716472e39e72f603d5900277e1c5d98277620a8003152f0284b806d7224189d87c482a41219c8000512ab24447ccb5b083d4bc4181e0082762941b86f69c0d1a60309742125c05db7e0e2de82d7060e5c086890e4e2428f7076010a280076c085da00d564008007526349012124447cc62aa32d1426b41c3610d65ddc81914f8149b00354f70e53cb374ef0e13ac374e70d8d6015b3a790d58640d402a662c396a330368b5140031caa9b13e48e4c0b82f20193f857352094d882034608cd38240de02de40137620a8518125640080031565a1c0d70a43497427c1372ed3da3d0426f60f9bb8b1b6e15ad98cb1400305295535e354d297a55e8b44f92355311ee88fa72a27e4c1f9a96876b40d34920895900275e051d581c146049e4013001d4923b0e65b5383895624e0f4d2b6108e6b00a9ab5a9334281a904a6c4101a304669c123c8026003a9247ad2ab8d21ae14a554bc8a40bdeec0bab2004000389af1ab3dcd724ef0e068002b200495157acd55ab3155acb552b2852cc2f7605c001af5653dd16aae9ea27c91dd11f56dd9d5681a69241139513f260fcc7e56cf2009800ea491ea532da9c1c5bd1765673d89383d34ad84239ac02a6bcbc9ab5a9334280a401828465db2162dd82147b21e5c00717971e5bd849737e45d5f99a52f4aa59c9a904a6c4101a304669c123c802628c093ab0385ec07800ea491ea5569a9c1c63f9765676d84f2ae9ea054d7979, 0x10a12d8bacb448e2902f17900c1bc05bc8026ecc13bb1055eec0bab2004000383149326bd6c04f148e4a57a83756070001a5096054d785e34aa145284f96612a57879352094d882034608cd3824f7605d59002756071d78140006a8d60a13563405012898c5a9e182f000cb58c3273574212306c01565a1ab8f0aa1acfd27a59d72dcb89e0186ac330a11a131205cc608cd6238b5a1660e0040379964f80393d2a24ec7514158c50c80562399581112440808fc1b03da0cd801accca0a295cc2af29e5e40303b00851400249045d4c00a433f6904d486f016ac8010a3024f0c17fbb02e0003871ead242d92211630c699397648c6b6839a68ca0b0a1ad127a3480014448c901b083da0c434a00078a08e89f8a30780209e9512763a81bc6b6a1368a1900ab30a12204069ae551f8d46ae455a991468e1dda18c598652e5f8ce96612a578790726685000c6c211c4f87b076010a280049208852b984826a5219fbea6005df871776145d78147560705181279004c0071ead242d08a4635b33282b48a9b08c1b0084881001c99a47e0d9b0847688ffc1e9a599a142582bf0760112482279004dd683d001d4ab4a46484900d68a57308b9b084756040a66850148e5d209a94867ed23b96358054d592834a5e850885553116e5055b9911ae829b71c209c835e7282d43600a0d740cd7a5f9246fe3fb0a8f64de4a3fd90e4e2428f790284ba98019302e0bc806420099078a20120a21801d21e01505a4a41a53509811e3e250039d579004cd4825362080d182334e091e182f5640083780b0001c18a32d216c3989324630c6993b292ef410d346505850d6893d1a40f0d535b08cd801acc72ecd30bdccc0f62780614500028442bc305ef20098a3024003a9318b966a8d6a46484900523970100e4598370df588e655522e9102023f06c0ec02249044003a9246484901a6b5a0786a80393b6e250cd21416e84fdb993d6e451400000ea40f11f8360100e45983d4bcd6c230370ded801acc72ecd30bdccc0f6278060a52aa9151123f51f5888c55509d58470557191544e303b008514005681a692411753003c7c4a0073aaabca79ac02a6ac940a110af0c17bc802628c097bb02e69c121a30466c4101a904a0018a32d648c618d32735d72cd224772c0304f87014a1425c85499886451812768035e4013000cb58c0a03564a13c94200f128ee9412024fc5193d1a40f00413b14a0e459a454440dcb8243390904e2d6223158470557191544e324672a8fc6a35b08cd4c8a3470eed0c62b4e068d30181ac02a6acb54b80bb2e8424c71a12fc674b30952bc3c8a0018296811a52f4aa61e5b76756f416dbf0716e61f37b6ae27cfd3810d0e0c1cb7d56e0ec02145001d4c00f1f12801cea9a904a6c4101a304669c123b401aed810bc305eeec28baf028eac0e0a3024ac8010002f0c5085b0e624c9108b1a64f202424868fc6b835d034f050003c4a3ba4fc5183c0104f4a893b1d40e6368370de50c8055a43f5548ba44080904d4a433f60ec02145000924117530020038f10b422d35a335247c919ca80727a5449d8ea2865dca0b7527e7d8a2800ea60040071e216919209a900e4f4a893b1d44fe6494329c505bb145001d4c00800e3c42d08a464867ee45d9966ce41a135d81f73249ab2004f11298004fa1ac509ad990e5116346800ac0811ac02a6ad8ccb25812b8279a904a6c4101a304669c123af028eac0e00061c6badb1a414b4080506d6bc1acefb91820dd89d4c99292b8278a40bc1bc05bc44a6eac0e7bb02eac8010000e12563d1af4be02486bd8216be484bd720e9dc0010e8600740490b36e424c290d41c41c4541853f068c9c1e46843c02f1f12801cea800628c698b009a02024848f22164cc86a0e20e22a0e194836a860f23401006401cff21e01402aa9a6849509811e3e25000006658c698c317a0002485af921a9d08498520e4ca18940, 0x114a0c80c8032800256db2da1e27c3d0a110b7447d5bd05b7282a9aa736e544fb81294e395e9af1aa1c28800554509d3b41f115070859060124352890b1d44248193a00e5dc7b9435aa4fc821417064f52949822725189c9362321c1d4841ed1f06247b1870c00e90f00b4d092a1302251400753003c7c4a0075465e4523b401af0c17ab20040018c2464f49f0b7b9c0141ac1c86d168e081c3791c56f8425b51ff2ec328a0250c6c71b2c2800080c8095b627c384b90a86a9cd9af4bf0c00e90f00b4d092a13023c7c4a0075461bc05ab2004ed810bad07aed0068006309193d47a8fb21a4a9422ed07a130040e1440a58a001829661cc2158c89543bf0e228c0900084c6ac4f0095b653d572ce358057dd817352094d284b362080d182334e0900071e48c9e8a117635c6a9cdace3564a157a2de3e25003aa3000c612327a2ec50ae80a065b43c071734985d5bca760a49ccbe16f71a9d4e827b5309e4b6588a1a5e4527531d00eda817b01fe1c0d27f0ae001c727c6981c18c32d35c1acbb17048eb68292732f89d52b96f2089dd2c1791489fc2b8004f9d48b82474f09e89fd0e018294aa8a10ba27c3d4b9060abca7dbd05a6b00ab811206acd65681a6924117531d00eda80a302469425bb401beec0bab20046a4129b104068c119a7048001c734c0e0c61969ae0d65d923d88a1a258b81fc7000b43600a6fe171be86e6f60fade05d0d6e52dd893b7224adb8561400304f87014a55664a879720c15794f358054d59acb12234bc806ad034d248225640083780b768035d98277620a9d7814146048d284bf7605cd4825362080d182334e09000070ea4cb4d73182ec91dc734c6b89f68600a0da7f0358902e2259bf85c6fa1b9bd83e7000b6dd893b7224adb856b7817450128972150bc8060de02d5900276609dd882a75e051da00d0001c196b182ece3ac41ab3582403500a7000b436a46b78176cb22bb12234501289721513e03c354054d6b99562d05a69976b45c4bc80671e1562890d8bc61c3780b564009da00d352094d284b362080d182334e09000070ea4cb4d7318aa9728a08397340304f8701423425c83014a40a63046146049da00d7860bc0035b698ac0d6b991b85b8074812905c44b37d0dcdec1f38005b6e4495b70ad6f02e8a02512e42a17900c5ec07ab2004ec4153af028ed0068000e0cb58c176b0a1acb917435742c1321195083e53a0d49682db82130220038f00821a0780393b1824fc6114121a4f4604523311715845032e0e0040370ded6020b4e068d30bdcc43412e86689e018286851430620f52f36006b33284b8f0aa91511243390904e2a3f51f72dcb562231554275611c155c6455138c294aaa46a0eabca79ac02a6ae84177a08ca22fb268b6c6d523193b14c20f52e38748d45d21382840133258b0c4d1830f45e83c5120d29a82d2542c7a90a907c295ef05d39c1336c0ec021450015a069a49045d4c008090506bd6c498170cb0a043003a43c02d3424a84c08f1f12801cea97900cf00173b604228c092b200469425fbb02e6a4129b104068c119a70480003831400642cab80e2e60ecb783a920126430392ea4143500a0da7f13c9262e2259c60487000b5c1038b9033ede05db7c212628419720c25d8346b2395a686f69e5c01b0080722cdad84670e2c9bf85c6fa1b9bd83e98e342e18e7b7624edc892b6e158bc8062f603c3780b564009e002e768035db0217860bddd85176609dd882a75e050000700745d8d6d56ac1552b1b8e0782868500e2ea448b98dd2de3724988290627a408812f603c001782ece39be37e2e01b4fe08eb142453e25b0d40283780b0001c1a7383702e353c3930d8b650844619450803b4318a5048093b0f84fc5193d1a52bc3c83c24e2800636108e27c3d945000eac0e0a3024f2009800ea55a5871ad48e2911f240484912665090141b45a86b726e5456b7e2d2df10bccd, 0x1a28e48b6b82071739b35be10932d904bb068d7e3ab8c090d3c52c637d77206793a00f314209412c44fc3ab591cb15d1dc4f4724f4aa5611c1568e55521bf5386f3253b4c895431e54cc58c9b12464e0016b941f50a0dcc274ed08d7ac1b26505d395bc0ba0e4eddd058641804cb9060d2c36b470eed6c23353228d0c62ccd06ae3c2ab8b238e1c5937f0b8df43737b07cddc5890ba266b0d5dcb10b31c685c73cf70c73cbf19d6ec49cb716d6e4495b70ad2cc255b31972bc3c83b008514007530026ac6b34d0de8fc57d5509c50c6b9091e4434dc24139ad847ed69192cb41443003b528c630e3a704dcec1c32843c02f1f0065ec07ab2004f18a9bb6042f00173b401af2009bc305eefc38bbb0a2ecc13bb1054ebc0a3ab0380012383763002450d155025d8fe49891d6747086c5b29f12ea7924c5c44b17900dd4c00f1f00600123b2c6c0de9be37e70ce29c7395702c4d91b4e71ae0dc9870a285401e031ea60078f80300091c049431ae038bb9892ea5a0b99672e2598b7913904d624c8b50d802835ab9b0e73d3e03c2f2019ca8ad6fc5a438979562490d701535ac726685096c5d4bd80f0de02fdd817352094d284b362080d182334e091e401376609c00752354c59a50a55b8038baa4f2ee7e0b9ad20e09753cce14ee960b89522de410bc8a44fae21c6048b9033e628416b251e2e8c227c01dc916d7040e1c002d2825889e935276432e7366b7c212de05d8ae8ee26942996c825d8349720c1a28ab68e1dda991471e155c591c70e2c9a48536f60f9bc8e26ee2c4d61abb96216e39e7b8639e5f8ce96a332db85696612ada8ff96220ed98cb28a003a9801e3e00cd58d669a1bd1f8afaaa139881d482abcd8923282e9cd912a884ef42a80ae628a7e0c9b7ab47298f2a6846f39a5a38aa65ad8baa18344cda7970aae3218da3583c835adb54ac6ca993b4785483dafc76acf0b995c6185cf58bd80f564009e002e78c54ddb021768035e182f77e1c5dd8517620a9d781475a0f5d581c00091c1bb1801242ca10a1a26024859b620e82c848f221a6e00010e83b04dce8092166d883a0b21a6e084ad082474e0e1940100640194000aaa596d1241a5f522a1fab6a458fa1862e16d8787697e33a5b8b695e1e45000c13e1c25c85414a0c80381f86007487805a6849509811e3e00ddd85176609dd581c146049da00d00091d1f3186986ac6b244b122343600a4f8148358684f63a53b9f74eab1d39a4d90a3dcbb5114f249838956ea60078f80361e1da5787970e2cae18e77000b6de05da9e3198984c9661285000c13e1c25c85414a0c83780b4fe15fc381a75e0505181276803559002776145d581c00091d8c34c356cb6892da4fa2343500ab106b0368eb35e179be86eb72249bf85cb7624dc7855b96214bc8062e225838956a9e3198984c9661298787695e1e7a9801e3e00dbd83eb6e159c002db781745000c13e1c0528329721503780b564009da00d146049d7814756071e182f76609dd882af7605c00247630d30d5b2d2ed444039412024ec3e13f1464f4690002888f9212404885081e9580100dca28392860f555c511811309ac495f80001d34469ad209e8ec080915632416ea9241123f06c003a9246078908a09fd01241d6290b494425b790f00a4340f000e3c0210581b8354a4b720a1720100c80703e0038f008620c498b32000498162906012828131091e4844e0a0d51483c7cc1c467480ec52c1f642cab90f00a84c0890d03c0003871e010c5192b190064a47910801241c4541c46642cabc1e1c60085ca0b4aa43c0290d03c0003871e010c418931462cc658d9ad01242c9990941906cebc1746241cd380403201c0f90f00a4340f000e3c0218831262c828010b91ea5c0fe481102000bb37e6f8e38bc06d1d740196a196370198cc0362d00666850976d8a5ca4896c5d40381fe3e0a5e401376c085da00d76609c001ab, 0x135e354d284b146049e4013564008002470e228196adda321c00334311e5e28dc4702c50c1883d059190733601755a03c32c066024d7145001d4c00f1f006001238376301f40609f2f62956e34b47154cb5b173ac285cf41b30a42004907a3443c02f530026ac6b34d0de8fc57d5509c4340f10b3fc0080c8054c201c0fb2c066024d771f00628c0900048e0dd8c178a360304f97b14ab71a5a38aa65ad8b9d6142e7e0d932ea6004d58d669a1bd1f8afaaa1390581b6c02eab40786580cc0101900a984049ae00e07f8f8031460480024706ec60bc107a3402483b9f212e78bc9888f4109bb8b1b6632c5000c14a5544f92355e53ee88fa358055ca89f35e35487805ea6004d58d669a1bd1f8afaaa1388681e41606e4c1a86c02eab40782167f80101900a9840381f6580cc049aee3e00d590027560705181234a12de4013f7605cd4825362080d182334e0900024706ec61a1071a3255838157a9e3198aa9c6268c187a2f8326de0ba738266dba9801e3e00c0024765a00c859fe11a9f16d5881201a80506d1d65de8c03947d57110b2054f4a08b21004c834be97112c9150f8712ac90592d5b52283d91d4f18cc7e2b31b1c748628b173acc4d1830f45f0909a4235eb07c4541c21706c994174e504d05a13023d4c00f1f006dec1f5b70acdf4375b9124dfc2e5bb126d54464c133ce3c2adcb10a6bc2f0a509f2bc3cb8005b6f02ecb90606b0d59ab1ac8fc57d5509c1bc05ab2004ed006fbb02eeac0e3c305eef45bbb304eec4153af02800123b1869882996b610065e05090773e47c3600a91885035b9047e2bd219c771264ae2a490de02d5900277a2dc0075263155196b611426b58d2400e0911908382ef46046a7c0a56212206c0141ac3427b1d29dcfba7558e9cd26c851ee5da8ba7924c1c4ab54f18cc4e26d1ba2cd7639d6585aca62f30f45e83468c2d7a704de4213023d4c00a0b036cb0198020320153080935c01c0ff1f006e1c595c31cee0016dbc0bb2e4181ac3566ac6b23f15ed3437d5509c9fc2b86f017e1c0d2b2004ed006bbb0a2001238376305e05090973c02835ada0da3ad3ed0cea60078f8036fa1badc8926fe172dd89371e156e588535e1785284f95e1e4b88966f60fadb8567000b6de05d9720c0d61ab3563591f8afaaa1383780b564009da00d75e053dd817756071e182f76609dd882a00091d8c34c65a5e050b5c0e05da8b82642305507c140008490520ca374580393b218504c393f30d134a113d2a80e459c5f562d2429b470eed6dcccb51992cc252b197a280061ac02a27cbd9af0bc2956e241852d2d1c562231568e55532d6c987e31e54ac5dc3d2e3874994651f82f5405754e1bc84013314138c4918a0d1a306cc2c181e30590610801283d9190b2c241c85d218a50755100703e43c02a130220ec021450006ac6b34d0de8fc57d5509c4340f20b03650c1883d059190733601755a03c32c066024d7753003c7c01bb1054ebc0a7bb02e28c091a904a694259b104068c119a7048ac80100048e0dd8c0054c31de32a4107849fa9801e3e00c0024706f5a5b00ba03200ca000555201c0fc3003a43c02d3424a84c08800e3c0219603301242d7b9077ab0a22d42e8c0c958832b7fc5d8071752d05ccb39712cc5bc89c9190f25e46c9916a1b00506b3c15fd12a7c078e5456b93822e358fb762745e4034cd0a132e4acc56c72b8278712f22902f2b12486b80a9ad2b2d0c47c4702c2868ab611fb5a46490d370424791431aecb41441c3290c00e90f00a51400753003c7c019ab1acd3437a3f15f5542717b01e1bc05bc8026f18a9bc005ceac0e7bb02eac8011a904a694259b104068c119a704800123837630024d700c14a13c4f87b95ea1266835146049d581c79004c00360140d08d695900e505ed13f7b24f57d93b5f4000a214288e058071751b65cc7a1796245c5fc96f6231e82149257a5dcfc070, 0x1034ac8013c305eecc13bb1054ebc0a3ad07a0038f3190e002050b4e620c51c186d5c078a43938b162398d9ad4f8149899bd4f63a588b8c62e6f93aa9562a440b88f54e67393cb354eecd0ba9122e64463f9722ec3ae3e8b490627ac28fe902206c091eb2e91a498820d802835d1f7040e2df0849760d1a7ba36301f4bc8060e22ec0482886007487805e3e00dbc8e2b6a3fdbd83eb6e159be86eb72249bf85cb7624dc7855b96215a3877966129a485396a331a586d96e2d9ab91598652dad84698e3413f857f0e0683780b564009db0217860bddf87176609dd882a75e051d683d00091c1bb2d1426b41c13aa40ddcb800e4e8148b983b4ee46e48049b281a5c6048b9033e628416b2396b08e064a3ee968f941c0993d9902ee4e1089c141aa298d92aa407600101900b478a0ba44f24f53991a2ea3e0b783ab14246430394fab7c0381f426044a28006301f4bc8060e22ed0581b0120a21801d21e014a183107a0b2320e66c02eab4078ea60078f8037040e2df0849760d1a7ba36b611a638d06ae4566194b6961b65b8b669214e5a8cc68e1de5984af0e068bd80f4fe15d590027800b9db02175e051d882a76609ddf8717860bc0024706ecb4509ad0704e835d1f01241c5510b41a4253ac1913907da231515cc6ce4d5128555e6b44c26a4f00393fa3a0ec0214500090463d54136c603e90d03c82c0d8090510c00e90f00a50c1883d059190733601755a03c753003c7c0180048e0dd96b48694d681c13a69c9f2c594000b478c831b20e9ea8720c7445c4a9753003c7c0197900c1c45da7927a00123837414d29ad27cb160149fd1d0a49ec74a773ee5d8072754ae5cdc217199e5e40327f0afe1c0d17b01e003a90704f85b8ba2724f0505d20a241c09885009422708838aa2128329596f8322720ba31646ca58a8ae62637aafa3faa250aa79548b443a2613527801c9fba20080640192a41a41d8d0c82824daab1708a45180381f4260441d80428a001208c7aa826d8c07d21a0790581b0120a21801d21e014a183107a0b2320e66c02eab4078ea60078f80300091c1bb2d68cd21a53566b40e09d34f746099089c341ea26978fca3ea819391862e37eb1ab1aa68e62f18689c1d509811e3e00c0024706e829a535a4180149fba201241c451091e50787190b3fd0711990d03c0241443003a43c02f1f00600123b1965ac6c0192a090e3434dc819f65433cc5082d64a3c5d1844f80393d60a5049b4606ad148a335c50ed396f4c8728ac8013c005c000a2037284284d693a0d69f56f838b7c211c18919760d2c588e564009db02100028435a7d35ad396f0072825889f87527622e2ba3b89e8e49e9548928d9a99146961b5a387768a2acd601507276ea70deab472aa90dfa984ecd5876a946318930a63cfd98b189620fc58713768623cbb00e88e058ba8db2e63d0b890f2de30ca183191521a413598fcada3e47a8f41081e82c70e2c9bf85c6f60f9bc8e26ee2c6320e6b8639e5f8ceb7624e5b8b6b6e15a5984ab6a3fe58883b6632e578796c02e8502ddad01e19651c2f2e80d78d5076010a2800ea60078f80348231eaa09b6301f4d482534a12cd882034608cd38242f603d59002776145d982775e051d683d7560700024706e1c45d80e2ea36cb98f42e243cb78c38f4109bb8b1b6632c503a168623e238162ee7e0a18d76c23f404033ad2324a2800ea60078f80335e354bcba02f603d590027560700024706e1c59651c0f6278064cd09a294191aa02a6b4acbc802628c091a904a694259b104068c119a7048000d732c6c0d08503a10f6278064cd09a294191aa02a6b4acb611fb5a464b2d5ba28465db2162dd82147b310d0c47c4702c50c1883d2f051400753003c7c019af1aaf20098a30246a4129a50966c4101a304669c123ab038ac80100048e0dc389797405545200c55e8b44f923ba23e9ca89f9307e6b4078ea60078f803, 0x1042ed0068a3024f200980048e0dd9697e0141acf006d6c2e5456b76275670c8d7f44b334284ae09e9f01e0a40bcac4921ae02a5e40306f016f2009bab039eec0bab20046a4129a50966c4101a304669c12000ea41c1b0b423546b17102641ec9108a8ca5e3f293aa564e5a98fa1898e5da5fac1b94156e10b271c209c32bb92444a452132e8038b9a622ee440b88f52de372408810d802835ba66fa1badc9e69681918a5250080640192a41a41dc60487040e18d0657000b6e40a1b7c2825d0cdb781e84f00c14a0c80381f4260458c07d2f2018388bb41606c0482886007487805e3e00c1e82c8c8399b00baad01e050ae17860bddd851564008bd80f0de02dd882a7800b9db0217680345181200091c1bb2d3574981321138683d44d2f1f947d503272d4c5c2dcc72ed2dccedca0ab6e82e38e104df84f4922232086ebc305eecc13ab20040010920a35627d060050da5cd3125927a3009d8c107265a281458a4519a48b0698235ac06769c23ac29484f814a401104f63a4bb00e2e22653a9d02e60ed3b91b4f24f53991a2ea3e0b783a9081a2c4090920126ca069b1424643039ea60078f8032f2018388bbaa02b93f857f0e068bd80f00091c1b83c702e0dc6b156f81add35244f896c3500a0dae953c926716471c499270e2cae399fb8ab0ae1ac168ad22610ac98026a5f218a9b091c78556445bd9016e63ca9588c4cb965da951c2a5045a9328ca3304e6316a4200999345c41e28a1520f82abcc850092123c4838aa692d320c89caa2719098112f2018388bb21a0790581b2860c41e82c8c8399b00baad01e3a98017000b6de07a7040e2df0a0718122e40a17245b6e71e841a41c020190064a98d0659743344f00c14a0c850ae16301f4048288600748780500e07f8f8030de02d5900277e1c5de8b7776145e182f76c0845181278c54de002e7680340024706ecb4d5b14a4a038b8a152de4e4bb9bf2ea448b991191e4824691f926208bd80f0005e193b8e710e2836ba500e4fc6114126c4ec6093d1d9170a3c5228cd3046b580ced384758812165034d8a1220ec02145000e0016dbc0f4e081c5be140e30245c8142ac8013c005ced810bb401a003a903728427da43444fa1ae92091b162383500a4f80f036ae0562cf9c103869e5c2df084aae3225d8656366b58b85b62a1918984c62218cd501535b48cd785e14a13e5b8b696a3325984a96220e57879ea60058c07d2f2018388bb0120a21801d21e0178f8030de02d5900276c084d482534a12cd882034608cd3824f7605dd581c76609dd882a75e051d683d00091c1bb2d142b840393b116504c393f30c4f47644928317cb8b4c55c0e29135b08cd2429b451560ec021450015504db180fa50c1883d059190733601755a03c753003c7c01cb11072d4664c71a0f0c17bb1054eb41e80048e0dd968a135b48c5120e04c42804a1122c42478d292dd0644e10734e0100c80325483483b1aa429d42f96f07562848c860729f56f06a0141b5703820716f842321442c54573112772ec1a55d479544a154d46cd3c52c58377130864481164ea9000703e84c0883b008c603e8711764340f20b0360241443003a43c02a3f06c0f4164641ccd805d5680f1d4c00f1f006d1455cb1106d2429cb5198d54464c133c1bc05ab2004ed810bbd16eec4153ad07a0012383765a284d6838a4402485a0d2123c60fb44832270839a700806401929648382b00e56b0106620cfb92121c6869b2a46d3b0524f66400381f21e0158c07d0e22ec8681e41606f8f8034e64693c93d7800b9590024fe15c0024706e020509ad620c5035a7cb169d18d5214ae5c5bb97900de1c0d0000e05b93a85f3c521c9c58b11cc6cd6a7c0a4c4cdea7b1d2c5cdf27552a9cce727966a9dd9a47f2e45d875c8313d6147f58123d65d2317900cde4715b51fedec1f5b70acdf4375b9124dfc2e5bb126e3c2adcb10a9fc2bf87, 0x1976195929296366b4012600126bd9089a62e16d8a8646f60f98984c62218e6099e96e2da5a8ccb6e15a5984a96220c878052f2018a18310700201d804ea60078f80306e180bd80f0de02d590027800b9db02177a2ddd98277620a9d781475a0f400247358c64381ab0782869700727e308a09362763062e2b08a4661ac06769c2393e0524ea17d3b91b4f66413c93d4e6468b783ab281a6c509190c0e43500a0db4b0a2800ea60053f8570de02c0071e6321c0a1039142c418a31aaad581c1b8d2794b47244e0ead2c8c93e00e9f02914126c4ec60a7b1d29e51427752f148cc27552a9cd961761d763d22d87292d39705851fc514007530025e40337d0dd6e44937f0b96ec49b8716570c73b8f0ab72c4280935e43c02a7f0afe1c0d2b2004f0c17bbb0a2ecc13bb10540038f3190e05081c8a1620c52ab3832781b6962e48287520e93f0004398cb100126bcd313d60e000a21428c80ac41cb00c6281d09aa02a6bd729ada56c40ea4155c8d0c47c4702c50c6bc1d27ed847e8080675a464b2d2fc1c45db180fa43c02945001d4c00f1f006eb41e9a904a694259b104068c119a7048001238370c0c3cbb00e2ea5a0b99672e2598b791390ad6e4c8b50d8028359e072a2b5c09c06ec4eabfa2599a1425ca4895c13d3e03c148179589242f2018bd80f0de02de4013768035d581cf7605d59002001d498c8706846b0d7ae546cd1455c481172c44193aa54280acb611fb5a464b4311f11c0b1431ae514007530035309db103a90557241d27ec603e90f00a02019b2d2fdc7c01bad07a0012383735b4ac0490d7964257910721642cb080021d0720aae4090e3673dc819e9f56fcc50821a8053591ca1b5d2d611c0c99a33253b50ad7c4285ecc412b1080128327f10d5e8e0016b16a03059195bc0bac6ce4b1515cc4c6f4b906155d57d5128553da534d1d9148dd44c26b1287993ca520ec0217900c1c45d8032810c00e90f00b4d092a1302241c8590b2c30749fb180fad1455cb1106de4715b51fed1c3bcb3094dec1f5b70acd2429cb5198dfc2e5bb126e1c595c31cee24c95c5492e2c8e5c73cee3c2adcb10ae081c5be1092ec1a34f5c6280acb4311f11c0b1431ae02019945001d4c00f1f006d847ed69192cb4bf2b2004f001706f016ed006bb6042f0c17bbf0e2ef45bbbb0a2ecc13bb1054ebc0a3ad07a0012383735a4ea953e427c01e29d2728a003a980128635c0403365a5fb8f8032834a00024706e6b49d13ca5233ee484898a105c6ba66b23943500aac238036b9164a7698a29f850f460cbcc218024b8896212f35c002d844a9ade05d63e72a5c830ab68eda69458ac58a2890d21e014bc8060e22ec8390b2165860e93f07a5612291748231eaa09b6301f521a2347ea4dbd83eb6e159be86eb72249a991497e339c1038b7c2125d83469eb8c5015968623e2381628635c0403328a003a9801e3e00db08fdad23259697e7800b9590020de02dda00d76c085dd8517620a9d781400091c1b9ad2834a17c42a68c42004b27230435075635630791a45e30cc6ce493e00f55d5794126c43c0290721642cb0c1d27ec603eb5b08d31c680a02b2d0c47c4702c50c6b80806651400753003c7c01b611fb5a464b2d2fcd3d71bc305e0012383735a4e89e453a4e1d49f00789e8e49e95407276ea90dfa9c37aa518c62c64d8923261c74e0da7482ebd209bc921802484a7583e8d58d0c82824d89d8c1aac5c22914621e0141d80448231eaa09b20e42c8596183a4fd8c07d68e1de5984a6961b65b8b6140565a188f88e058a18d70100cca2800ea60078f8036c23f6b48c965a5f9d982775e0500024706e6b5a7ae300e4fc6113b1825048693d181170a3c5228d140a2b58082d381a34c061310d04ba19b2e03809e018294284cc08e6b1711aba4c28570b4311f11c0b1430620f4164641ccd805d5680f051400753003c7c01871176f00173b6, 0x14f0e34b717675602484bcf20e4d213c5784aa9e951c2a504580010e640c8886003214844c039d82474e0e1940004398c30e0125fc0717726e5e4c41751b65cc7a17121e5bc6197b01e001a130e8f6990ab32c06753c6300935ec4c263110c6c3c3b4b30952c441caf0f22800609f752294191aa02a6bc6a870a6e43c02f53003c7c01baf028eb41ebab03828c091a904a694259b104068c119a7048001239ac684c65d509f9307e5ca0fa658136e81239981efa9801e3e00d5900279004c002470e26ac4fba901c5dd3e9717f65d47c16f0751ed591734c5252464863c41b16cd9966d62c4727966ed763a34f3bc0100cd9d1c3181f545260000c9520d20e9f01e377162e48b6b90684ca20738c090e081c31a0caac54d38005b6ce47dce3d1732494c86cb72050dbe1412e866dbc0f42780636120c2843cb2c06682c0db4d6a32b83b0092a090ca74505fec390814202d1186513b0f80f1318a50646a80a9af5ca5e40300703e84c089450008fc6a753003c7c01a4118e9148bd541365ec07ab2004eac0e3c62a6f1129bc005ced810bb401a28c091a904a694259b104068c119a7048001239ac684c643853701c5dcde1711325cc1d96f0751f4cdc840d124024c860725d48286a0141b48f2792d96009e58831e9f01e2b1670de4715b557cd11554b00c75309db10a6c00c9532c09ae3024382070c6832b8005b3303ddc81436f8504ba19b6f03d09e0182869734c55c0e0041430620ec02753003c7c018370c15504d97900c2941917b01e1bc05ab2004eb41ebc8026f00173b6042ed0068a3024001239ac6321c0d583c4c6038b983b2de0e8b88962eee9e4804990c0e5bdab52ea4143500ab0689c36d3468eab58b0b9a9e31989d354f25b2c418f4f80f158d33896ea09ed3128a003a98012f2019c002db781e9c1038b7c281c6048b902850581b0120a19604d9981ee1801d21e0178f8032f603c3780b79004d590027800b9db021768034002473581c0d5942072d344f8026214d81f37a4b56dcba34646f2c82654e1bce0016dbc0f4e081c5be140e30245c8142ac8013af028f00173b6042ed00680048e1c0d583913e9f53c313a6a525bf85cb0c466dd99d6945125b05baa437d5900276609c002473560e44fa7d0dac5e9a299b76675a514496c16ea90df62c2e5898dea9e8dda3d3241606c048286581366607b86007487805e3e00dd982779004c002473560e44f80262112958d33098c48634b32e953956db6458ebc0a00048e6ac1c89f894ac5a3d3200e5053c13f5fc4ed7e8002885089e44b75028907026214025089c22123c69596f832271918ac62a1926199f96a79ae333fb710f55803c4fb4c03600a0d74bdab19969050da31958b443a261358943cd09811ea6004bc80641a41d8d0659743340201921a078839a741606c048286581366607b8600748780500e07f8f80377e1c5d882a0de02de401376c084002473581c0d583913e0098813da6228907026214025089c22128329596f82e8c5918ac6261326199f9665d2e311cb6c0f9c519c6f490ec9229b046390981121a0790581b0120a19604d9981ee1801d21e015df87175e0515900279004c0071e35627d0600520cd1dab86d4fb4c01f5b72e8de92d4b2098c485cb1774e9f02927b1d25d8071711329d4e81730769dc8da7927a9cc8d1751f05bc1d4840d16204849009365034d8a1232181c97900ce0016dbc0f4e081c5be140e30245c814282c0d809050cb026ccc0f70c00e90f00bc7c01ab2004ebc0a27f0afe1c0d17b01ef2009bc005ced810bb401a001238703560e44f802620d1c35d2f8fcdfc2e5862336ecceb4a289208df4b60b75486fab2004ecc1380048e6ac1c89f0d65dd3eb1774e038b89632e60ecbb9382ea3e0b783a8fe90a4804990c0e43500a0da90ec118e4f80f158a2c68c656250f32794b5c60487040e2e40cfb7c21262866ac2382ab8c8, 0x10012d852ae8126ecc13800b76284c08b676609c004b714229ccebb304e0025b89fb764b123bb10540025a0a5a86249d882a0016e450908198ec41500096a284771e67620a8004b513f6e4532c075e050004b214aeb82b3af028002db8a1404129d78140012cc508ed2e8ebc0a00096627edbae757eeb41e800960295730ff75a0f4005b514256c41bad07a002588a11b2af9d683d0012c44fdb540213dd581c0012b852a00196eac0e000b6628435879756070004af1422254dab2004002e8395a843e959002001745ca0882daac801000b9ee49d6855564008005ca71e1aa222b2004001c75cba8212159002001725c603f238ac801000b8ce2c95992564008005c47121f8592b2004002e13874cd109590020016f9c1d40070ac801000b7ee083a441564008005bc7034fc16ab2004002deb8008a171590020016e9bf88787eac8010006fd6ee9f06e564008005b86fa1101f2b2004002db37b2b4389590020016d1bc8d8162ac801000b64ddc39c3a56400800376b674f42927f0ae0013a2724f09e93e2760e4054d382434608cd882034a12cd48250006b0d51ae10c038bd80f0005c0ba1782dc5d8b905801828c090001402904f0100141bc058000e01b03501801c5dd879752d05ccb39712cc5bc89c856b5264f206a0141b55d39515ae04e058831f670c8ccd0a12e52427c0782902f2b12486b80ab4c55c6ad31d54136c629e30e43ad804ed4a3b80e0044640560f4ac44702c50c6ba4544890d11a4139a8fd498080675a46483b00851400753003c7c018370c0d093297900c5ec0786f016f2009bb401beec0bab20046a4129a50966c4101a304669c1200048e6b03832c3fe0305087913e1c25707697215052832354054d7d3b83865051812756071da00d352094d284b362080d182334e0900071e3581c004b6161ec629e20f856d1c8500964cfe8838aa2ec03a0cc4e2ea5a0b99672e2598b79139252258a3939327903500a0dad85ca8ad71d035bf1696f885ece19199a1426336496c5d65a2474f80f05205e56249087805ea6004bc8062123c8869b82f603c3780b79004de182f76609dd882af7605d59002001c78d6070012d860e9afa760201e95807276ca18d748a891209cda9463004033ad23258726465a2e23d4789322d43600a0d6782bfa254f80f1ca8ad6ec4e8bc80699a1425704f0e25e45205e562490d70153574e9219c7aaa1398cbaa47e3501d80428a003a9801e3e00c1b8600de02de4013756073dd817564008d482534a12cd882034608cd382400091cd63424caeacb78c42ee3de3e99b9081a03500a0da47ac013c4f80f158b38688eb09e8c08a065c1c00807b4e5c6048b9033e62866ac2381928fba5a3e507026422600859fe0049819603341606c8681e0125fd3c9262e2258bc8060e210a3da6441a5f522a1f482c96ada91a9e319c002d71e155918ac642269c38b263e861bf85c62e16dbe86e6f60f98984c6f2389888636ee2c587876b78176e588598652e6099eb8639e5f8ceb7624e5b8b6b7224adb85696612ada8ff96220ed98cb95e1e45000c13e1c0d785e69835a5c85414a0c8878054260441d80428a0001b86047e353a9801e3e00d219c7aaa1398cbaa0de02d590027800b9da00d7860bddf87177a2dddd85176609dd882a75e051d683d75607051812f7605c00247358d08d5d3a0d21a8055950ce1b4a4b595616188cc5d1849f01e13e00eac54c93b116d2a9c4492825140037f0b85e403143062505cd0380100ec020370c155427753003c7c0186f016ac80100048e6b18c1aeb757283832dac0e341e13c688eb1081422b111865000288d091f24261c9012203da7201c9d88b27e1d62494189e390a0b9a070020a1831076010a2800ea60078f80306e182aa84e00091d8c1aeb941c196b446944f01e5380765c8074900925d48286a0141b47597900c5ec0786f016001be37e71ce0438170, 0x1003c7c0180048e6b02d158482710a1bdba9463223c6561c4dc1e1272ec161b09912ea36cb98f42e243cb78c3b3a7923d1df0d4060368b548ac9dca8ad6ec4eaa80ae99a1fe572004f80f18a2d81482a558aeb35d545219c747e2beaa84e632ed24c0b8ad01e1961ff2f2018a2800ea60078f803684994002473581c2a93de890aaca1158078eb09e8ec68a4f1a48b0b0266ec2d0b8f8310b983b2dceae480497180fee40da98a19ab08e064a3ecbb8f7a5a3e64206841c098ba9050d4061089800daacc859feafca513c92641a5f4b88960042e53e03c48a72d20c2a700115c786a642269c3a666fe21d8b85b6fa111bd95a626131bc8d862218d589d16ee1ceafc2bb78ba6e595d9824b6e1aeab766065b8a7b72422dba029663b6da95b962366d986b64736c5012869835a5c85435421909811076010a2800ea6005a12652f20188681e41606c048286587fe1801d21e0178f80347e2bd219c7aaa1398cbb400091cd607035d544d314342319416360aa04f46903c4c66a8431af76690463d5413651400753003c7c01b2c3fe001239ac0e0c65da0101421ac4f90ab64746e8a2e5600f13ed4fea60078f803684994bc8066587fc5283207898cd508635eeceaa09b00091cd6070632d82a800920e228848f283d1560e453a46a2e909c142009907a892164ce8faa083675d8bd4e2ec160b783a2ea628b889990c78a42244b1623ac488d69e779a6b518a4c02282ff284560b9a624866340201947eca2b042c0064aaab1c941a41d920667041d18d06570011662098b7c4265d097b781644f0101421aed90736ecacc360180d7536ce8e1afca500381f426044a2800ea6004bc80621a0790581b0120a21801d21e0178f80348231d22917aa826c5283200091da187065ac64d71ab07ad813ed4f10edf84f5bb259208df4b60b6000d586d13e5dd8bd4e2c65c02c47f4845cc1dd8231d240249772705d47c16f074d18eeb8c07f2181cc4b4f37206d3820e8508ac4c50cd6f8ae24343cc9494cbb0cb54cb5802172c6cd6b170b6decad313098c4431a3f51f2dc53db74052cc76cb11b3544e30a0020c55d909f21574444395244514007530025e40320b0360241443003a43c02f1f00690463a4522f5504d8a50640012387065ac64d71ab07a9f6ce06ba9a01ca1be027622c9f8a32824049e8d289b1a224aac07849da432d688899b0991b091eec02b4b3a790350180da2d521b2672a2b5be2176f085aa80ae99a1fe5a543960b993e03c628b60520a9562baca2800ea60078f803ad01e24c0b86587fcbc80648231d2291700091cd6070aaa6bdd9cf834a12c0007065a290d7315ba0ec9c7ab2004003a9247a9553838db655c278bcc7fa9817959002f7605c000a435e2a4927bb02e001589af5d6dffdd817000290d5aafa963a7c381a0001c13d97717cb23c381a0009e4bb8f03efe1c0d0004ee5dc9724df0e068002732ee579bd787034000382792eaec526787034000382772e69a9bc78703400139973a952afc381a0009ccb8d490a0f200980099a2943fac379004c004cc143740d912379004c005d013e4283dbc80260026609f1507a1e31530017384fbb06c8f0c1780098c296a40857860bc005cb142574bb3c305e0004fdcb98e3bdb1bc005c002628a5a8e33de002e000286e44c41b4285e002e0017204f8bd340f001700098827c4c1e777e1c4005c71429a4a5bbf0e2002618a140667ddf87100027e61dc7363245de8b7001300529b0492ef45b800b8a2853419e77a2dc004c11424b5613bd16e0004fcc1b8a2f2483bb0a20025f0a5a8c39ddd85100170c50aea19ceec2880097e286a2ac17761440009f97f70ea236276c084004bb14aebc423b604200050cbab7c570503b6042002df09f212335db0210012e84f897490ed0068009722953385d768034004b81436f17487a768034005bc13e164383b401a0025c09f0d85d5d9827, 0x128556062caf112d08650a02be6b02d00048f1181e9602401b082b8b256e0022dc73636f02c89e020284978a50ff3088a83d05933023b56332d804e9ac0b5238b22797621c44000048e5d632c5b07355c3927d31c9e52e583486e2c95b7b2b571cd8db75cf3088acb20eed58ccb4632b1688744a1e64f00393b5d89ed153251f74b47ca0e04c846aa8020320147e52e36682c0d809772834be94130ec9c8c2453984fc3ab171bf17cb8d6316713c72553288d6c2334b0db31c77cb7259728355ba10f65090b8e104df84f06c0301ac24b8c07ee0022dc817b6f02c89e0202943fccc08ed804ec640560e0041430628fc1b03d2be28535a774d524888c910772086e80703e84c0883b00851400753003c7c018370c06b02d07110000123a744e45ceab0724f2cc13e93cb225cec091e7121f9bc8d8b8a2f2daa01980232580ab6a88f5a21418b06ee2408b0006b53a2724ec0e44f86d4f44ed760072763049e8c08a466228197aae322aa84e636a918c9d8a46a2e909c16980c25c06c69c0d25d09727e1d6278e428261e2f971004064028fca5c6cd0581b41a5f58b8dfaa6511a586d96e4b2dd0876fc27a410dd47e0d9229cc42604593918ac62cdad84698e3bee506a71c208360180d6125c603fb902f64883b0e22024911113c0405287f99811db009d8c80aca183128a000d605a0700201e95f1429ac1d804ea60041b860012ee40381fe3e00c002472e6846aa82642270d07b240008490620aa5c6cc0490930a41c9900021c4308541baa801c9d8c127a302291988a065eab8c8aaa1398da356324fe0f20d8385848500921a9d083932212b420d19321e015a60309701b1a703497425c9f87589e390a09878be5c50697d62e37ea99446961b65b92cb7421dbf09e9043751f83648a732b18b36b611a638efb941a9c70820d8060358497180fee40bd9220ec388809244444f01014a1fe660476c02763202b2860c4a28003581681c00807a57c50a6b076013a980106e1838f80300091cb98097720cd96a11012540a11a627a6ea3282c8a6779b003569c0d2660a897425c4f01014a694a2800ea60078f803358168002471400f4af922b3a385ca0886c241ae83b26580cd8a3df4f93440495048a4012194e4825dca1016898d349d87c88c3281e12f0d40603689e47e351bf88769214da18c514a802dd98196a3ba5788928a003a9801e3e00cd605a2f201a410dd35e97e4a3fc8f63d03888000091cb98a14d601ca096227e1d49e8f327622e2bb5289e392259958925041c0082860c41d80428a003a9801e3e00c1b86068a2ae588d968e1de598ed6961b65b8a76a64525fd45358168002471420f0978428f6621bb873686316d986b95e2245001013e42ae888814a1fdca89f99811e4c2826c02763202b070020a183107a5e0bc0582deee0bbd532e2edcbabb62e6ed41d80428a003a9801e3e00c1b860358168002470e22019f34f80eac0814bb75e2900809f0b228435dbea816f422db20e6e0a41381294dd8214870752107b47b186000d68712deee08313b0f80f0040393b69150e243436904e254a318d801ab0e7128fc6a4cc364ddc39b4318b744445b30d72bc44b9513e2816ec983f2cb0198093f09e9c003b00851400753003c7c018370c06b02d00048e1c4bbd53534d36022b02052e5338a402027c848a10d76fc3a5bca7f6c839b83906e0240376085219fac851331ec8780035a1c4b8bb7682d6a062b020531aa40a402027c5e8a10d772ea0dc907f6c839b8f914e35aeb76085248894907f11ec6d80035a1c4babb6532d298e2b02052d9740a402027c2c8a10d76f422dbba7d6c839b81294dfe3fb760852113f4821bb1ec7a00035a1c4b9bb50b05e6a617726e5d46d9731e85c48796f1871f95b54f18d1e82154b43adecad313098ddc39b0f0ed6dd014b31db6cc35caf1122800809f752abea58a50646a8431af1aa1c2a9753, 0x10fe000d6dd114b584a083814b1204593a3044f476355118d2429b45156d6020b4e068d30184c11792d4534b14033104c4ba12f2e03603b0088fc1b753086000a11adb6b6e6e283c13f5811f55c4400e0042440800dca3a413ed1746113e00e504fea432600ec021450009241123f06c91c1b800285d481e3596a84f09d18200e4fe549416ec51400000285d481e13c27490c980876fc526dd92cb0c4665b06d6943913e10489c1d49f0072829f09d88b8b28f49e8ec892505aa88c69214da28ab9822f25a8a6962806e207eb70112da0d871047dbe0816f02d0360180d60e5c10746980c2df1099701b04f01014a1fe660476c02745092f0700201e9608c80ae2381628757e4613990e0ea400dc8f8310b73bb2f2018388803581681b86028a0001d804ea60078f80300091c1b92272822035018ba06c8368b4b3a386668356f2361b0906b6a56d9603314057c9d87c4f8b54049500780c5229004865392097747e690a2800ea60078f803358168bc8060e22023e0c42dceec0024728757c913941101a80c5d03641b55959d1c33341ac7a4faddc39b6120cc39085b30d6cb019c462c0280af93b0f8024a803c0629148024329c904bba3f34850aaf27c0e49ec5f2791e09dc972732bc5d9022750be51400753003c7c019ac0b41c44000048e5b9dd86a71caf2e58efb2c8ae630466b42ce491bfac4461930fca5c6cc0201941606c0192a0120a19628141a41d8c0f7930d818d1fa9081a0350180db575ca088700116e810ab781644f01014a1fe660476c02745092f0700201e9608c80ae2381600e07d0981186007487805076010a2800ea60078f80306e180d605a2f20193e0724f62f93b92e4f23c13995e2ec8113a85f0e2200002472dc50aaf26670c916e1d44b1ccbe5f1146a4d4a2b16228001c9e93589a50da48b0b0a3f9bed5c27e1d6278e4696466c39496ff56c9daec4f81c93d8be4ee4b93c8f04e6578bb2044ea17c3888013c0405287f99811db009d0700201d80406e1823202b3581685092f07a5822381628a003a9801e3e00c002472dc50836d5d4252023e31515d61596d5132cd2429cb514d6e02227c0e49ec5f27725c9e4782732bc5d9022750be1c44009e0202943fccc08ed804e8380100ec020370c1190159ac0b42849783d2c111c0b145001d4c00f1f0060012396e2841b5bed5c313209ac3171bf61ce7d53288d2c36cb72596e843a7c0e49ec5f27725c9e4782732bc5d9022750be1c44009e0202943fccc08ed804e8380100ec020370c1190159ac0b42849783d2c111c0b145001d4c00f1f0060012396e2841b5bfd5baac5c82c2732f85c6ad143ab25e4031757749d42f8711000012396e2ec81043b7e2936ec965862332d836b4a1c89f0a944e0ea4f8039416024ec8645b333134a1b5722ad242993d1e730cd8cb514d12ccadc62576e0223470eee289037c1032cd7386c0316d8ad06b0d0de84b48e42b2144cc801ea5e403071100e0022dbc0b2278080a50ff33023b6013a0e00403b0080dc304640566b02d0a125e0f4b044702c51400753003c7c0180048e508b8d5a244e504459d1c21a80c5d03649f26806d1d73341a9700b0e3c3537f10edf42236120c5cd35dcb2bb6ecc0db9210cb0198a02be4ec3e0092a00f018a4520090ca72412ee8fcd2145001d4c00f1f0066b02d17900c1c4401757740012396e2ec50eac92272822035018ba06c836abb99a0d6ce8e170e999b0906b86ba99603314057c9d87c4f9348049500780c5229004865392097747e690a155891484ca2800ea60078f803358168bc8060e2200002472eaee80393f30c4ecddc5f2e31651eb5b08cd54464c71df3045e5ca0d57103f38e104e208f86c20ae0022dbc0b2278080a50fe5058093d21d33023c5baaed804e8a125e0e00403d2c119015c4702c0ec02145001d4c00f1f0060dc301ac0b52313fc922249e5d887110000123975, 0x195e2245001013eef4bba808f8312400dc90e0ea4613935a4c4bcbed6855a63d8c314a0c8878054260441d80428a003a9801e3e0a523837000508b79ab6415a82024544090c9824138b5751f13d1d9544cb13b206d549f345278d3046b4916042004a7c73841c4527b5310787190b2af620d6002172cb01990d03c024bfb194da82d2ab1a0cb2e8ae5bf0e9644f1d85291604cdb830721a80c06d1681c42138f0d4e243f3170b6df4223150c8c4c263791b0c4431b770e6c3c3b5cb2bb715344b714f6e4844b51dd2cc76db52b72c46cdb30d72bc448a002027dde8380100deb417750043c02b21135c7c149aa10c6bc548a5361305de3603680f46556840b19015c4702c8fc6a249044514007531d00ec8ec7b1871f0624801b92107b4870752309c9ad26291c1b8002845bda15691448381310a0128448b1091e34a4b74191388352b10734e0100c803252c54323110c72d4534b14036e0225b41b0df040b7816882c0d90d03c1b00c0090501ac1c871294cb026b240cce083a38008ac602a4cc1513104c5be2136f02ccb80d91f0624801b92107b48707401c0fa130230c00e90f00bc7c148002de6ad9009f77a2a26684d13cb6d96828010b150502641ee0508cc841b31613a7620c02486a5121240c9d00727a68c859a9480100a0a7b27e9e922b27486c9a26467aa0d31a45674260461801d21e0178f829354218d78a914a6c260bbc6c06d2b420547e3512482207a32a238168c80aca2800ea63a01d91d9184e64383a9083d8d693148e0dc001422ded081bd680301b48f86b072e243f3820e97145e5be212278080a50646a9710715da28496f531d00ec8e80090b21a469ac684d8660bbc02027c2c8a50656f4229aa10ce04a51af1aa002429ac1401c5768180da204358390e2529be8447041d1c0045b7229adf109b781644f0101423ba5a064629598d508635e2a4529b0900372420f690e0e8d6931000508b7b4206ed22605671448381310a0128448b20d316424789071554a4b751d53d0644e00403200c94a0b0364340f0090501c4a532c09ac903338008ac602a4cc1513104c5bc0b32e03609e02028453cb60b6c5ab2c841ecc844d00703e84c08c3003a43c02f1f0526a8431af152294d81ad262000a116f6840dda44c06295980490b2664247890715506cebc191380100c8032524340f0090501c4a532c09ac903338008ac602a4cc1513104c5bc0b32e03609e020286b24841ec01c0fc3003a43c02f1f0526a8431af152294d81ad262000a116f6840dda44c0628c5ab293027640d2104048a45d208c7aa81bc9e8ec698235a293c2100253e39c20e2293da9883c38c85957b106b0010b96580cc8681e0125fd8ca6d4169558d065974572df874b0266dc18390d4060368b40e2109c786a626131bc8d862218dbb87361e1dae595d9663b6da95b962366d986b95e2263d8c38f83124383a4920891f8d407a32a2381628a003a98e807647487805e3e0a4bba80642268d508635e2a4529b035a4c64613948e0dc001422ded081bb48980c518b0a1ac86b4049af21e0140071e628c59883120e0c6d8ca6d00e4fc8213d4a45049b27d5bf148a313b14a0d8040394d80f46523f1a8d381a355118d2c36b490a6d0c62cba2b930496cb714f2d4774af112280080a5ac627dd85bf0e96ce9edcf75ae0c1cb773bee4daf86a0301b6b144702c5e4032490445140003b0081c5dc7530871ec61c8707525d8a0002845bcd693108090d0f245440904e2d532895751f55132c91c1b800490d21a535447c0e53600806e9041c89d0000ea3283cad2d80da04048a89121a23482735238370009211f56840a745a128456040a572000006b6d90a5ac60b1b0035079582660a813c04052d6114256ee207eb70112da0d8ba1509c411f6f8205bc0b47282d63e0c49003724613993044e3202b28a003a9843000508b79ad0db5891736108eac0814cd, 0x1646fdd90a1462e6f98a9106266f5889bc61e9f4bb0ebb0247a4792091a47e4189e9022063f9728fa2d23dab20d806035d757180fee40da98a105acaef71e1a9c592b7121f9bf8876fa111bd95a6f2361bb873b96576e3a69b8a9a2dd981b72422dba02b6a56ed986b2f20193a85f2de184001420e06b450a064c000c9480935e43c028000e0c418931462cc838f325632ef83927b17c9e4781760b09f433a772365cc1dd940d324024a732f85d4c5171133212ba17900c9d42f96f0c2e301fdc81b531420b595de000a107035a28435d753969102055f47e904d1c5a21c4f0c113b5dc90cc6d601cad5c8acc34060d8040394d8d54464c125a8fc1b34b0db2dc53b490a72d4772490440ec0203d058d801accc17f11c0b4640565140075308691c1b8002846b450b595de10122a20482716aea3caa250a2c1bb898431238370009211f3486a80dd2113b5dc2700201962aa58049da00638ec29488506e60f88a8302aa400f520c024b805821a944858ea21240c8780500e07d8d1906488a8bb8bee3edb93d0724f24f53991a2ea3e13b91bb1424643039b281a5c10747180fedf15cb903693eade9760d26284169e295ac8e52744c2b098d4841012291748231eaa06f27a3b1a6030970ba6de8457021a0b9a7e2f20193a85f2de185a28ab962365be844b724201b0080729b1aa88c9824b51f8366961b65b8a769214e5a8ee4920881d80407a0b1b00359982fe238168c80aca2800ea610d23837000508381ad1421ae425743695a10283d1948fc6a34318b2bc448a0020d842389f1500ec02249045d4c218a5306000d6c468cb3305fa05ad26d11f8366c211c1e9a599a1fc1d80449208ba98430006b6328a5306160ba8db2e243e3d1df0d4060368b59302e1964632ee53003094e3c007a95722e69fa42d6d72a2b5bb13a99a1fe572001482a4d70862de184bc806000508d50703595cc0c06d9021ad5a58a8656051334e8d4d15564531831204593a00e506b893dae04feb783cadd19015c4702c9f01e1450005e4032b15d6de10b4b05cce0e044bb75e290549ae10c000a11aa0e06b3a95720301ae4206d57563d9758831ed4e37b4c475158b145121ae04e04b94cee1a04cbea8c290548000e06bd3e83d2835c40c06d5741ad5ad8831f60d13b4c474d1da5c5118112879b7a50d2c9d73813812e5338a4152000381af4fa0f49ed700301b64406b5736521a58739ed623934b69d1746144e0eadf8b4cb65d0e358fcc5a8e290548000e06bd3e83d27f5bc2024543890d0da41389528ee0380100dc47b425c4d80da56840a8fc1b03b0089241124706e000d5070359d4a234650795b82024543890d0da41389528ee0380108fc1b03dad80dc47c4702cd34c7b4a39ed1913b4444c924111450000ec023425ca9f039753002c607ba7b17dc7ca61760b09e61827785e5cc7a5896b56195cd8256b6015a57e3c11e8ef86a0309ccbe06d6b65d4c51711325e4032750be5bc30b762752b90037842d2c17337a50d2c9d737e2d32d9743813812e5338a415291c1b8002841c0d61af90b5b40394121a4fc3a93d1e64ec45c5047513da744b69712556000284511a2b47696d301ed6c4be1c5769ae10c284d59abad66b498c946272107b47b186000a116f0c20603691f0d60e5c487e7041d2e28bcb7c4244f0100e2bb45092d9802699056a14a0ca420f690e0ea4613935a4c4001422de6aeb5807282f749fbdc890aac1e1826b019eca0697180fee40da98a199928fba5a3e50702627640d068d12100249e8ec20e229089806982360f0e321655ec41ac0042e59603321a0780497f6329b505a556341965d15c6aa4f9a48b068a4f2df874b2278ec2948b0266dc18390d4060368b44f80f03884271e1a9918ac7121f98b85b6fa1118a864626131bc8d862218d589d16ee1cd87876b9657661a03b8a9a25b8a7b724225a8ee9663b6da95b962366d986b, 0x10202850303d058d801accc17e294c1c6405711c0b1450000ec027530866b2b9a750be5e40316f0c291c1b8002846a8383c37ce4f803c588e04ec528360100e6beb244549e839279661644b9b890fc505c25c51789f5784c0118d50da83b0088fc1b03d058d801accc17f11c0b46405651400753086d381a4ba12ed6020cc41309cea55942432441db8c07f7205eb4b0db2dc965ba10edf84f4821bad6c234c71df7283538e105248888002845e13a1ad13e1b4b9a76278f094b31477f6147f20b0360080cb7d088024ed0053b36e45320f7030a0dcc242692d029906012d20a190d4a242c75109207130862403544e803a435244fc3ad6316713c7234c0612e036321663644b9b890fd7145e4c0118d50dab580833104c34e0692e84b83d058d801accc17f11c0b4640565140075308601c0f90f00a84c08f1f6dc91c1b8002846b44f86d694d689e1404f6c941cd7d2860e052c4c2184e80393f2a4505d227d5e0d50da93d4dcd2429cb514d6e02237c1029e4b6273a932007ad884885c02c485af60ec0223f06c0f41636006b3305fc4702cd30184b80d8d381a4ba12ed6020cc41305d6be06c0301ad041775e2e301fdc817ae0022dbc0b25e40316f0c2278080a140c294c1c6405651400753086000a107035a5c9e08080726641b9458b443a288c02786d5ab9156aa232619b19822f2e312bb881f9c512071047e471649189fc1d80407a0b1b00359982fe238168c80aca2800ea610da60309701b1a703497425dac0419882600014235a27c36975af8160ba98a2e22640016e2f05d8b9485af6160b983b2ea628b8899920126420680005b8bc38171a5d835a08af4c90b280905124024b2c503261b006a0301b5e043003a9f03910f00a9ec5f2791e09dc972732bdc7ca62750be5bc30b8c07f7205eb941117408509e020285030a530719015945001d4c218002841c0d69775e2111be148b7229ac20b096814da426e2795e40201900681e401106289bc8681e0760101e82c6c00d6660bf88e059a60309701b00381f21e0178f94c6347e8bc8066303de420680d406036bc04f81c93c8f04f62f93b92e4e65793a85f2de185c0045b781644f010142818529838c80aca2800ea610c001420e06b4bbb250115e81320f144834a690a012426bc21122c41c9a5292dd094ecb21429236bbb5436a0f41636006b3305fc4702d19015945001d4c21b4e0692e84bb580833104c10f00a84c0890d03c82c0df1f298000a11ad13e5dd3e86b0100149e5790d4e395e5cb1df65915cc608cd68d52413ec4f803c9237e504feb261f890c9852e3664ec81a0d1a20f41636006b3305fc4702d19015945001d4c21b4c0612e03621302282c0df1f29891c1b8002846b44f9774fa1ac04005278426bc23d0702962c1bb2746081d80447e0d800142ea40f1a7b59278d50da87e71078ee28bcb204fa6008c0006b44fa7d0d7235aad7701241c451091e442cdbc1e1c707119c185380008731b6324318a80340f3289f007488100a09fd4864c10802627a5449d8ea4826a5078a22140250698b2123c4838aaa3aa7a0c89c0080640192928a0012482247e0d80381f21e0150981121a0790581b48e0dc001420e1d481e71e632c94043144debb01c0a52746089ea6e6935d9aaaf00760111f83607a0b1b00359982fe238168c80aca2800ea610da60309701b1a703497425dac041988260001424e86b44fa724ec9e93e86d780111be0feb7229ac20b096814c001ad13e9f436b49aec0201c94306f199a20ec892bf2261350000e81e34d27ad213707e7105cee28bcb204fa6008c0006b44fa7d0dad55780264224590698ba52a9e8ea9d8484d20c0aa000849053140068399010777e2a883009832a74848d1a3862d0602641e3e508980a583ec859570049810581b21a0780497f632ef992165920486ca8674f81c90981121e0153d8be4f23c13b92ee3e531399ce, 0x12841c04f98404c84663a0d98883e6310601242481a3e0f843c02a13023c7c149aa0c491c1b8002844310503d2144ede280727a5449d8ea28a003a9801e3e0a4d506227e9e8a0a7b48e0dc0014289a42ec446969646627be1b0e524a00076fe21c9f8a3b764b1219fb96c16d0802662c75c9e9512763a9078a28344cc8500941a62c848f120e2aa8ea9e8322710981128a003a980121a0790581b0120a19604d9982a21801d21e0178f829354189238370005084f83d4fa1b402b14b0e4a58aa0721e0148681e001c7838319636c9404003b0c024848d12165350658442245883934a525ba129d964360ec813e6a86d49ea6e6922c1ac067698236c2948b281a6c409069cb64350180da2053e0729004413d8be4f23c13b92e4e6578bb5826fa11002019b7229801a079681918a26f00e07c1d804ea60053a85f2de1858c0549701b1c0045b781658d06597425dc1074b7c42592066988261c603fb902f5c93adb9cec08681e0120a19604d9982a21801d21e0178f829354188001420e027c1e5853ec4f803a40354504fea432604ec8190801242c5120e04cd6d15d97578e3c355cb1df318b549237ec987e52e36684c08945001d4c0090d03c82c0d809050cb026ccc1510c00e90f00bc7c149aa0c4d3046d88120e0022dbc0b291c1b80028427c1e0052ee9f43593c20c841065840fce20f1dc51792310a4c0134000d589f2ee1aec8b21b066cd06a8da5e3f29596f64e5a9918ac98e3be619b1b941aae312b71c209c512092444a471642e8160b9d812e23d6408810d806035a082de185098112f2019c0045b78165c603fb902f50581b00806401a0721a0798d06597425c0381f6fa112dc8a69681918a26f6301525c06c64819a620980120a19604d9982a21801d21e017a9801e3e0a4d50620005083809f0785dac118d484bbab00e506c0201c94189022c9d18227af11aa93eb225cda293c6922c1ac0677121f9aba2968e9693e072b8a2f2c999c4f29726009ab02479c592b6f6569901d96f2362e39b1b6eb9e12134b6a806610ac9641308300996018d9116f624d0c848d16209588594da54a368d322b28485062624ee9aa4883b4260441d8044920893a85f2de185c0045b78165c1074b7c425c603fb902f50581b47e0d80201900681c8681e6341965d09700e07d39b2c4f6a5ac28fe6fa112dc8a69681918a26f6301525c06c64819a620980120a19604d9982a21801d21e017a9801e3e0a4d50620005083809f0781b4b9d81080914e5a4331b57d1fd601ca0d80403932a904d1c5a21d1287983b0089241123f06c91c1b800ea40f1a33566b24f5e2292ac62cd211aa070021ad84606e516638ef48268e288c0b941a89e3c271c208360180d6821c603f700115a6030b902f6de0599701b13ba6a9244444f0102e4f04bbaf11428193a85f2f201838d809306a01e82c658135b00359982fcb786114a0c81d80488e05a3202b28a003a9801e3e0a4d506248e0dc0014235a9c02147b4c8ddc39b0f0ecd0c62db30d72bc448a002027c855d1110e544f8a5064000d59ad9321c6c00428f6621bb873686316d986b95e2245001013e42ae888872a27e4c2822f15fdb00359982fc529838c80ae2381628a003a9843358218d78d50e0f0c001423541885120e04c42804a118388360d9095ec41cdcd2d8b30a5a280403200ebf325621245aeb8c07ec58c4b144257206d4826b32023ecc5082dfc43b7d088d6577dbb3036e4840a002027c855d1110e544fc98170cb019a0b0364340f21302243c0280703e024fc71f2985d82c16f0c25cdda97576c5c5db8a530719015945001d4c219ac10c6bc6a870786000a11aa2f15feaa10b36f068eb4185380008710c62ac5c01d7e16758949038010908d503728a904d1c511804f1e135b08d31c77dca0d4e38412774d5248889727821b00c06b4105dd78b8c07ee0022b4c0617205edbc0b32e03609e, 0x11700ec024640565140007078f5a069b2c066026caa49045d4c00f1f0526a831000285262cb1af6305fd8886361e1da588d995e2245001013e2a26684d65a0a05283286007487805e3e0a4001ab0136540c8053ae024e98032af06899c1336c42aca3170b6c543230f0ed2dc53cb51dd2bc448a002027cc20a506401c0ff1f0526a8310002841c1e38f941cf1a960fb422600010b941606c8681e0125fd8cbbe64964c1ed8a21e0178f82961e1da5788962218e588d9626132598ed62a1925a8ee62e16e5b8a764226a6092d6462b261a031400404f98414a0c8d50620005083810ab280f13e86756310dacbc468ed241b008072665abd92a9f646ca590b2763d209a38b44389e58e7180fee40da98a198b78610760112482235a9c0bc8066fa112dc9086fe21edd9817164aee3a6971e1aae595d1400404f98414a0c91f836ea60078f829354188001420e00f1925930789f514ab167fd4c00f1f0526b53817900d71d348a002027cc20a50646a8310002841c2c9357b2410122c26487095238370009211f240a9f644b2c902425d87586c0301ac3497900c0003837c6fce399238db296402c1752c85c50a9772ca5cc1dc8f6b92402486a0301b4ce17900c000b7070714c91c6d93b1e635212eeac03941b0082746081ca6c6aa4f9a59196922c1ac067b284853e0729225953d8be4f23c13ba974e673ac89732ec3aec3949b0a3fac091e0d806035d8d076011248222f20193a85f2de185bc8d8b6a56dbe844b72421bf887b76605c487eb8a9a1c786ab965751f836ea60078f8297180fee40da98a1985001013e61052832354188001420e00f19213cb1c50c1c0a58984309d58c27e30a2e58b6ae8a5a48b0b26d72c294869c239ac06791c856400f54f81c8b80584f24f53991a2ea3e2c509190c0e5c1074b7c5725d8656369b58c054970ba6de8457028213da2a4ee46cbb9652e60eeca0699201241d8042f20193a85f2de185888639623658984c9663b58a86496a3b9be844b724218b85b96e29dc592bb8e9a51f836ea60078f8297180fee40da98a1985001013e61052832354188001420e00f19213c0d7634fe94000e90c98145001d4c00f1f0526a83124706e000a103c2784f89d58c3969102055f6a6904fb0380104f803a432600dca39416064edf403b008514002490448fc1b753003c7c149aa0c491c1b8002840f09e3596ad172c5c6e8aef99a9b2f27c01ec7c85282c0e452138ba900ba0586b019cbb9652e60eeca069920125c603fb9036a6286664a3ee968f941cf18b89638fe90ac118e68c77625ba827b6249dbc5422600010b941606c8681e0120a19604d9986cae888872a488350180daacebf294b3a3853e03c562745b082c684328b78618600748780588e05a3202b28a003a9801e3e0a4d6a702f2019bb873b661ad888639623658984c9663b5bd95ab6e8098a86496a3b98b85b96e29dc3a66b86ba99089a9824b5918ac98680c5001013e61052832354188001420e04281ed8a1a242004a0c04c41ddf90f00a84c0890d03c82c0d800e3cc519010a01000d0820e78c34506026210025078f920e22a960fb83c38d92066634196620da974572e483fb7e1d1c6869706246ca867b16239aca4069e77a2e3028a46e9098114226008681e6462b261a030042e58984c9663b50581b62e16e5b8a762218e588d964226a6092d21e0178f8290006ac5090a07a9f43580827b6242c1730765d47c490243218f15950cf62c47359480d3cef45c605148dd13c00e4ede290bb105053d93f4f5131a69772205c47ab4916120440d851fcdf4225b914d2d032314b0e0100c803b0c1b00c06b24567470a7c078ac5173610580f2c2a0b0364340f009050e504432c09ae301fb240cce083a31a0cac602a5d0215330545c817b3104c5be2132e84bcb80d85bc3080703f0c00e90f00b19015945001d4c00f1f0526a8311ad4e05e403000, 0x8404936691fd9948e0dd20d9b48767122d9d00167880142413d4d0500048b674a7142413d4d05000487670bb942413d4d0500048366c1175341400124d9a06dd4d0503db300011fd99003c7ecb800ea682968a4706e5090480007b662519424120038fd970809150e243436904e254a3b88fc1b0380100f4bc03711e5e02c17726ed09321751b65cc7a17121f1e8213770e6c3c3b5b30d72bc448a002027c855d1110e544fc98b2c1c1e3c4702c924111450000ec027530022941971f0526a83116f0c291c1b800284824da03d2f0d84d4178 ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma cert_ok :
    checkW (enc2 4 4 (rowFun 4 f2) (List.range 16)) (unpack 11 fkWords) 11 certWords = true := by
  decide +kernel

lemma lower_f2 : ∀ u : ℕ, HasCircuitSize 4 f2 u → 5 ≤ u :=
  size_of_unsat2 4 4 f2 (List.range 16) (by decide)
    (checkW_sound _ _ _ _ cert_ok)

lemma lower : ∀ t : ℕ, HasCircuitSize 6 targetF t → 7 ≤ t := by
  intro t ht
  obtain ⟨ht1, h1⟩ := step1 t ht
  obtain ⟨ht2, h2⟩ := step2 (t - 1) h1
  have h3 := lower_f2 (t - 1 - 1) h2
  omega

end PEqualNP.Outside.V_meta_75700__k7

theorem PEqualNP.Outside.V_meta_75700__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895671268307136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895671268307136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_75700__k7.upper, PEqualNP.Outside.V_meta_75700__k7.lower⟩
