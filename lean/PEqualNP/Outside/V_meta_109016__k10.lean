import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109016__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

-- The restriction arguments use the repository's Shannon, Support, Elim, Parity and PermInputs helpers.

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

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

section InputSupports

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp


def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _


def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L


def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}


def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end InputSupports

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]


def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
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

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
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

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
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

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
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

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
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

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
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


theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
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


def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp


theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp


theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

namespace Rename

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m


def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩


def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩


def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]


def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]


theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Rename

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)


theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]


theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp


def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩



theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega


theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj




theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1


theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wordInput {n : ℕ} (mask : ℕ) (i : Fin n) : Bool := mask.testBit i.val

theorem widen {n k t : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasCircuitSize n f k) (hle : k ≤ t) : HasCircuitSize n f t := by
  obtain ⟨C, fan, size, computes⟩ := h
  exact ⟨C, fan, size.trans hle, computes⟩

def fp4 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x100c000a778398388378360008354c04bd8341ab72282f32e0392f245f07744c04600035b34883383283103f13b03e83003c82f32f5631b60392f3a7655018513f46914146c14347082c35b82b23f71517b82a21117c20d17a20b179000212829,
  0x184a8492ae27c27a2741aa84807016f72d00a84783f27748327548227348184627c27a07084500ab6517800683f17508717308617108516f08478743d83e00037627c17a17607172a291a7828ca7751683483c00f83b10f01010b00e10900d107,
  0x114106485b86286186000035485f85685e1ad3222c655f31ea7f85b85aa7e31755c1a685800052b529857247a7d833005733042830854853852851b3482c34230e84d55c27600a27955d2464bb84c1435be27347b83f1415a013d56713f583a7b,
  0x187f87e00985287d24146a82c24624423e03c87c00487b10b01d87a87987831919131b1985552fa557303a8413e73387587487387283814347482e87131c19e03d31287084aa8386d03b30786cb36868867b3523e10e86424773700586313d046,
  0x187086ca8784da8687182ea8388388203b322b37b3510e00803c73b00588c88b88a88988855418e88787e87c24773788687086d86ca8784da86871a85a83883882b3603b322867b3510e88123e73a83104688044d2f182e55018682c348142855,
  0x13aa1ad8aa03d14173f00514104113f05c13b05a13d05b83045531203c73b84d8a98a88a7a91a908a24c38a18a089f89e89da8f3bfb3ab3983ca8b884891871a7ba83b3888286788f88e88d83104685b44d2f185a55018555c1a113f46923e73a,
  0x18bb4468338ba1822468b918424318024518124117f23f17e00030e8b88b704013d03f13b03e8308a34afa8f8b68b5312a9273f8ab8b31ad8568aa8b205c13e8b105a13d05b0001448b08af89b3d98ae8ad4ae0e535932d3422ed8ac4470418ab,
  0x1a968c90af8c88c78c683fb658463853518c547f172006a9517948b17748627400a27774684583fa9482c27a27827213f07027c747480172006a9517948c177487a9482c27c17413f0702777461f48c18c08bf58d1eb8be3858bd8bc2eba932e6,
  0x1747845a9482c27c27813f07027a7570008388398d93210b68d88d78d616f0968d58d48d38d24853554903848c08bfa988d08cf17948f84683538d3883858ce35835007083427d75582f3250392fb8cd8a58cc8cba973b000045c4513c13b41ad,
  0x109f3d98728c9a9db3b871a8b8ad86fa9aa983432e68e68e582da998e38778e288d890b378e18e08df88103775a0028de06d3558dd4840988dc3808bd8db4811748da47e17147c8c284684816e2737580068c417948a17748517347e17147c272,
  0x13191db90558c369904903aa436427a72b4890ab8f5a98874a9584b8717539019008ff8feaa38fb8fa8f91788f88e08f727c75b8f637006b36448c0b44890ab8f5a9517948e17748927a75727d7558db35173b8bc8f48a8aa2b3e8f1b668e98e8,
  0x191035030d34c2fba9375a8e88c9aada8d874893aacb3fa838e582d877aaa8e488288d890b374558e18e090e90d75d0068d6aa990a9099088c2aa806d35684a90788227c75b86738f3858f934d1781728e08f717675c00487aaa7aa6aa531c1ec,
  0x18e286745532d8e192488113f75f3993942895d03ecb414980da47b0880003c93aa32d30e2b38aa07191f00487aaa7aa6aa531909b31b0a48d948535448735db4035691d9078c691c91b91a91991817675c8db917aaf915aaea973af9128c5911,
  0x1176a9607176108a83e8a392f92e92d8e992c92b92a38436b8e48bb4884558b38e18aa07183317976039e8e992192c92092b47b08a92a1789290994843598e88c9b4391f8c807075d8ba8b8a86ab7ab6b428e5a83ab482d88d882ab3b368e3877,
  0x190a909934385abb16e06b7670068d58d6aa993690a909aba37a93593438d93335734cab98bd27d76607785c14507c13b07693285593189b3e392293092138f3909204920cf47b0878f517976090f892b437bb4428c88bb4553c18b33858e117a,
  0x12b393b8550a409f03c83434c76a0028de06d35e8dd93a17276816f56727d7660717618e7abdb44abc06f37c82c54a45538f38d38a93937c35734c2b393813d90e1767690bd48f3798f58d78d4aa476793493337cab916e8bd1727680068d690c,
  0x148735db4034d91d9355841d48c6ac391c91827b94775e1767699179468f2915945944912943942910941940452054a7f88b862a9332e8c591693f8f48a9ac291393d874b45ac0895b428afabfb3fa768b871f430931abea8282c52b8fa32d30e,
  0x18748728c6aac91c91b91991a918ac7ac6a838e491120faa394e94d94c8fa34d2b393b85510e94b03900817776c378946945ac500048f3beac494935776b00494810b01d10902b4192988784272c5aa53230bf31509231b0a48d948f37848134b,
  0x144c0454580610003bc3b08e1abb16e09f06d03913b76e006aa98d690990a934385abb95625e38836f9555901f895495345806113a83106995235776b48e0bf3222c542602b951aa7950879858aa531909b8d9485354b403568e894f907ac8896,
  0x194494394294194045a9588b176e16f0964853558c095617776ca9332e8c58db91693f8f48a98e8ac291393d94fb46ab6ac9ab4ac6abc9318909110008fa34d2b393b85510e09f03c90d76f0068d79578d48d38f28f39449559429543482f2953,
  0x137c8d495a90484638f9338ce2788f895977276a34d76f07177083cab7abd88487313f75f893aac8afab4a838e582eabc882b3688d89086732d8e18b092488109f7717618b891f0004553c93c18b338532d30e8e117aa960717707689468f2945,
  0x196127d1ee58935458b35d960908874aab87184ba8388306d35eb3688203b31093a4840980008fa8f935027810e8f71737740ae17876db4077217b95b37c84638f9338ce35027817607017277300a27d48f84184417876895f95e95d27f95c95b,
  0x191696b96a96993113f75fa8735173b8a89468f3acc9178e8acba908f09688efaca9679664b996596489da8f771a86872b6b8af871a8ba768e5a83b4789088da99b3732d8e114092488114277500487aaa7aa6aa53191db90531c1ec96395d962,
  0x138596d96ca9683406d7780b68d38588f38758ef8388e98d992c8d292b8cf00083596e38596d96c8aa06d834350777009852247474851b3482c30e03c1437760008388398d93210b68d28d38c08bf8cf8c6919acd91a1767731737748bc071770,
  0x185895394187597383803730a8d997290a960aba77897114074014377683cb3a884893aac82e8c686fb3fb38918aceac397084652b83545b4543858e18df8338341777793d296f92338a37a0a13d3ac5941a9330a35077700083545b4543be96e,
  0x19679668eca9e92eb46b39874872aacacfaaba8324146d24346e23f46c852abc88297124546f20faa394e9788fa8e117614110e97797677b9755a116f5a01790aea948d682c35027c8f814148977a3c997492338836f0a13d39505901f8954943,
  0x11cd27b1ec90395a58c369aa436448977a27d7558f48f18ad35932698198097f10a97e03542a97d1ba56232f93f97cad077317377410702597a4252bb9798393211a655d3158858bc03931635173b8a89468f3acc9178e8acba908f09688efaca,
  0x19889879869858ca77b177779873872aadad3ad2ad18e586fa9aa9823f46c24146d24346e24546f85282d88da99b3845a06b9848678e114110e90e90d77d5b527a72b8f5a941715a11735a216f5a082c24784814107003927c77c00a277983982,
  0x191f8c807077d8ba4470411407758e588d1437768b8a86ac1898b42a83ab482da99b3886798a88f88e03c78000617b08c17908a17508717308617108516f08498917647b77f0c593617276daba37a946945ac527c77c9419738c503730aaaf350,
  0x198d33f46408285485385284e84f85085182c36132d14378289b3eb8ae4cd1474ae0e536133f34273046408214274103c780a86925ad4b4286fa9a82e71f98c98baa394e97898a88f88e5247810cf8f54933908c59168a991493db4147b77fb43,
  0x137630f2b3247ad58b009f03927c78872d16e0069611710a09039918492ae27c27a1aaab917417295938278703c83b10b03b10903a10703900010e99004114000514504413d03f13b03e13f04093298f14d20c98e14e21114f21315020b14c000,
  0x10a178f0068d79998d48d38f28f39449559429543482f295344c04545806113a8b705588c4533048a69985be99778784527b1c957f344ad772a9561ab1459168e5995914994ac1899ac08959932af4aa892990992891a98ad682e8e486898d82c,
  0x14471ae4bd8918469a48ca3ca92c4c01184bd10d1a8790b4bb4ab499a20007ba32c30f2b39a17919a01451a712d1a51371a31369958cc93ea9778f0003c999fad832c30f99a1ac8aa1a879000799ead91ab0e38ec8ea92e000ad830f99a1ac1a8,
  0x19290cfb4349338b489367aa434038f13f3851133760e64c73ea4bd3c69ac0714dd90fabd0a44b26289ab9aa9a995b9a845547b9a78489a608c17a92908717308617108516f0840008489a500b2af4b02ad4af2ab4ae2a94ad2a74ac2b14b12b5,
  0x1b4c9b99b89b79b60c593617276d93438d9b584806b79811135030da9207945f33135b13da932e6a7603d4dc3420e47539b49a07964c73ea90f892b4c7bb4429ac0a33a098f4bd3c68ab8b399a1429af4db99286e30e0e29aeadb4af0a51ab796,
  0x188c86388b453304862a919988cb9bf9be9bd9bc93a17278814177c85323f17e24117f24318024518127d1cb57f344aa479830e74297354a7430372e63420e49bb92f5b339c916ae28b2914ae1b4d9238908ae9baae0ad4a8dadab44adfade98f,
  0x1ade4880aa93a9b698f0009c584817314206a7a005d1407659c486c9c39c200035b3593511429c100392209f3bf921abd920a8b070002891adf06d3679c000048947a2b30a406a38479e00586388b13d06986295200035634c1448b003979c005,
  0x11739c77a126938a37a945ac594127c5a245a06b14000588b13f05588c8624533048a59738cb9c19c6a769be8cd93f8a98a68a38909bc9ba8f41a712d1a910d1a51371a3136998913ae693ea973b99bf9bdad736c38479eae0a9dac0ae5b4eadf,
  0x197e01741e2ae10b03610d01942b2dc41c2a500032731a31810e0097a845cae745b20b45a86f8498719ca19b24000924319c23f19a24719f00031d2482445587a331e55e1aba7f85b85a55c1a4000857a7d0379c91ee9c827c5a298482c58d178,
  0x1a9f9668eab46a8dac98bcb3f9d2a85abc9c698f38d37f96038936d8908dd48d0b393a9892b39381739d107006b3857ac03810e97e0351070340009d09cf00886f20f45f20d45e84921020a9ce4579cd10d45d10945893c84910a0089cc01b106,
  0x142100831c7ad98e15d20d15c5232abaecaebb500097a83191db35030c5587a3b4f90531c1ec32621071f44e96327d2129d491696b96a9699c9931a927a195d5893544840989c49c296296188558b35d85e8cd8a88a7917a918e88a49d3ae8967,
  0x152015800058c5615258652ae1aa176a7d10e9d003798e7af00588b88c88988a5541915561983182a131a2aba782cc3249d94bb27b1ed31c7ad86e42002041c01684958c56152c5255238652ae1aa176a7d8641077ae2b29790072b60052b39d8,
  0x115220c98e7af9ceb50870b4f03d31286c84958c561b353142ae1aa1761449dc8647b204685c880000a7d9db00588b88c88988a5541915561983182a231a2aaa782cc3249d94bb27b1ed31c7ad42002141e01c1089da7ae86e88252d17152215d,
  0x12af4aa8a98a29c03857ac9c6b4d8a48a78a58cd8a68a38a88909baad999e1a91189d38f08ed8ea8ec8ee8e99de9d207137438d37f38936d06a7a048d0b39afb67b4eaed98f9b68dd4880aa9b99b89b71737b383d2979dd41801110697e45951c,
  0x18f8a7d9d01060a40370092127b64f284c88c88a888887aef84934e24424023ea7d1090372467b500410d03210b0221090211070204292d34212b80087b258d36693c31c19e9e231518a8688539e1aee9db8708862431b19c486c86d9df9c2a87,
  0x1af14bd8b530b55919e2467b59e19c99bbaee9169468a892f8e8aa1aa296b9688f092d966a9e5c59e69e589b3e296a1ac79131d2b842002199395199010f9e443288303b3079c63432e690fac8ab6b51af09698e49db93198f9e3a7747a34e2b3,
  0x17bc7b186314106486186286082e8a48a58a78908ea8ec8ee0003bc9ea93b0390a17bb007ad999e1a91188ea8ec4c19e589b7b800099f96ead830f99a1aa8aa1ac7b912d1a60071a910d1a51371a3136ae693e9e99e899a1ac1aa09f7b87738bc,
  0x1385abb9ef0069578d795f8d38d48be37cabb9ee08d8d416e768ad77619468f2945944943942941940a7f87c8af23f1a19ed14106485b9ec8609739569c193f9168cd8e58a993eaf3af29afaadad3b53b52a76ab39a68bb2b3246ad59eb03c354,
  0x193f8cdae28a9ac28cc913af2b54ac9ab4ac6abc9c689098f98930f2b3ad59eb7bf0e21aa00783c1ad4dc9f5854853b34851852af59f4b4c142797af489b3e3ad03904920cf8f5ab8922aadabd9211b19f29f19ab9aa9f043d920ade8c898d8dc,
  0x19688ef8eaaf6ae0b48b53b52a76ab3ade9b9ad516e9d10373857c15a127d1ee9c898482c58d1781719c77c02f29db8a41415a113f5849f64b53a527d1f89579995b82328c18d337c7bd8f39559543547bc24718354b2ea8c09739569c19ef916,
  0x12a510b0221070204212b893c31c19e8683191918535552fa85288687d24146a9f887782c55934c87f00913f7c22738f138d3808ad8d08e627c5848e29f71417c013b0769f68329c38d693f96090a97c9089309ee38f7689bb9468f38a4af78b2,
  0x19099d491696b9e196a9e09699db93187e13f7c288687086d86c8a98a29089c09ee3857c19bb8f3a91885aa192f8efa9fa04a9e92d0a5a03a02a01a009ff9fe9fd9fc9fb9fa9f9758b47b4dab3ade9b9ad59d103c00916e7c301910c97e02141c,
  0x17b39e3a059b99b89b70097c55a027d1ee960af1af892b8919c8ab39849b993816f0a106b9c77c400588c88b88a88988855418e88724719e31d2b84200201067b610d03710b03642b2dc86f71f44e3262109632774838478f590c27d21227520d,
  0x1ae38e49300004932b327b2471ad0a106b03738e7c62738f138d3808ad8d08e627c5838e213e7659c393f97cad03881417c44930cc16e7c3af99bb8858f3af7a048ef5b9a07a0689b7bf9c682d8a37539b47b99afb54b55b44adfade98f9b6173,
  0x124673888686d8a98a29c03857c18c427d209a0aa09af95573035552fa9bb8f48a8aa2b3e92f8f1b665b3a0689b3d9afaac8b56b498adb478e68e49c69f8877aaa98fade8909898e1848a0813f0080377c71ba32721156232f59738a93f97c90f,
  0x1a0813f0081ad7ca15dae715c00021221020a5227c998e15d20d1755232ab52e2d9aec9cfafb86f9ca71f43000031a2108343277c800487b87a879878a7897d2109d438e7c69632754824920cf2737588478f58c331b198aebb50ad6319191868,
  0x19ec8a7a0b97496338837084748c0b48f58c495d9629611710a027d1e69919049038c056032a9569ef9178e89168cdae291594faf3ae191291192391034c2fb0a17bba937c7ae0afcb56b49b479c69f882daed8a38908e3877aaa0004ae2b3848,
  0x19d04187cc1181a800799ead9afe8ea0a089b7b800099f96e9ea99a1aa8aa1ac7cb1d295aafd9423482f355018a31429751c15241801120c0089cd20f17187a52c2cc41f2a9002a102ab9055227c910da0fa0ea0da0c75bb4f9e28682467389ed,
  0x192f8b296bb6692e92dae0b67b4eb00ac68e4ade89096a9b9247ad59dc0a186435a7d105488a85c88b88988855418e8879c99e1aee9dba85a1282c85734e85f9dc87f2467d046c23e00924146d24346e24546f85282c24603ca12004aff00010e,
  0x18e1848a08a149767d2484278a1321027520d27320ca0aa098f48f18ad3593269813252cc52d171ae715251d2973272d49799dd4187ccaebb50b4f86831518a9e09db87086c8a98f58a2aa927d2129c09099d438576daf99bb916b01accacba90,
  0x1b46ab6b53b529a68e4000a179b7a1677c27d1f88c18f3955899892954891a15953ab39710008e184809f95903c0391417d37c1af192b9c816f7c49841407659c335a7d1af92467d09bb8a8aa2b3e88592fb66a0492db3ab39b5282dab347b9a7,
  0x10130004193b69ea2101ab9767d906995285c8a885b4c33d286096f8a738a768a0b95f9748d43887bdafd9423482f29db1417d38c09569739ef9c1aaf8cd8e58a993faae8ccaf293ea977d213f7ca0097c51737b39b68b2145a19a189b47cb9af,
  0x12107d9a1a10b0130003b69ea3223201ab0a1008a1c006aa98d58d690993690a916ae2914ae1aadaf8ab48e49b984806b09f7da2a941e01c95187b41d2a05227c9520158ae715251d2979799dda1b3150ee31b104b4f9cc8ec8ea8ed9aea1a10b,
  0x18728b887183ca83882b3648c0b116e9750a048735d91d910a93325a1e27c75b8e39f824146ab6709f7da9a3b5787db028d688390a9a6aaaadb5958fa8f9abba1d06b83300813f7dc2c442602b1089da0254252bb87397983993c8729ae0072c8,
  0x1a178f88b007006b10b7df0068d795f000ab91741724807de19d2440099e12431b186daee2471b39dfa7e2f29dbb4d82c3593513248b0a143487dd32a9818539809ed97f9ec10a7cca20979a1c59136f839a1f8f3837b3d8e99afa1684d8ba874,
  0x113f7dc03d3123491d4a1e9728c62759821cd58534b4807dea0a27b1ec8d6a098bc96090aae28f19e74c512f4bd72297a980b09979a25a24a238f3917a1bb08a22aa09678ecb0792e8e99afafcb56b49b478afb58b06b05b04a169a609f7daa77,
  0x1b0ca2d4300072e39939e3a774312b39a1a2c02b1089da0254272c54252bca1f4c33d296f38a768837a0b97495f3887bd8d4afda2ba2aaec916a298e5ac2994a977d94187ccaeb90fac8b56893b52b0bad69cc9ae9b9210b0a10a8dfa277e17dd,
  0x1aad897a9bae3aa89cf84aad6a1a10b0139aea35000419b0d88e09f7e4a38a37a367e1a0b9743887bd8c09efae291393d994afcaf8ab4aa8af5a3571fa3437cb0da3209f0081727e389b3eb8ae4cd1454ae0e3a31ac1afcb591afa309f29f1a2f,
  0x18488b00a17e746021098e45f20d45e83babfaff9cc849418008a3a7dbb0e4c38a19e589b7e489ab3b0a39f1a2fb0ca2da34b0d88ea3901c95187baa631b104a1b9988cb9bf9be9bd9bcad735093a48108f1727e3afda2ba2aaeca298f493e913,
  0x18e5995913ae6994a35a977e79afab7b5aadab44aa8990b06b059a6a169b98488b07e97be9288c88dc9b5848a3d7dfaf98db38ca3ca3b12f980979b10b0fa399bba238f3a1b8e8af7a228ef8ec966af692eafaa8eb55b52b0bb05a16adea059b9,
  0x18f38369554bc9858ca3ca899ac0893b52a2684ba25af5a3a9aea399b9b0a0a48f74c17ea0a09f68db9919579998e89178d394f9158f34b80f94ba1049553182a131a2aa4c0722875b090032cba2597f41e01db0fa398c0a3fa3d32c1458f4a3e,
  0x11ec8bc8d6a0996090aaf99848e58f38f29e78ef8eb97a9808e997992c8394bd722b09a2597fa3aa398374c17ea899b11893ae3b00aa882daf58ac9ae8dc2b3b0a1410a490d7eb0a09f69579999919179154ba10431a2aa8d38c0a3541e01daa5,
  0x1a23b5c92fa22b5b5b3a40a8f7eea9db3bb12ae3b0bb059a5a77b0d1410a41727ef7eba3fa3d32c145ae2995ae1925ad4ae3a94990b069ae9b9b0a1410a409f7ee30f55919ea93326981a1503d32da1e9728c62759821cd58534b4807dea0a27b,
  0x10aa93a9718de8dd1727ef9a58ac1407e98f4a419afb4bb5db55b44aa882d990b06b05a169a6a429b72b37f183d2cba24b04b14a23a22b5ca3eb5b9d392e86e8e99ae9dea058ab3be3bc3b6ad81ab8aaa417eb38ca3ca3b12f980b15b04b149bb,
  0x17932b37f19a662b41062140b61f40061d3fa61b3f9a421421767f282f315039317a208c155c1a68f3a439554c0a38a37a367c8a3f32c14531b1049989bf9bda2999593e93da1592303d32d0a13b0a1e9be5943849bc8c0a3d38479e27c5a2488,
  0x129c9e383b918aceac3b5e0087e693cb58970890affa77a47a4610a8df4187f37cb9af9a37bb4420a33a03c2a02a01a00a459fd9fca443f462341962541a62741b3222c835632238a37c00643003a43606e43c1ab4511ad45371e448752449786,
  0x196f38a37aac50003beac409f06d3577f499735f91591d9129108769f7b1618a8805512f38619738329c18a493f8a94b53a593e93dab2a1e5b823292159438437c34c3763438c08de4910c73252d34280328b2aadac0a8ca4847a0898c6a8b314,
  0x1a1ea09a4a9e93b938dac49d103706b7f93e7ad038996a5972129e9ac40a106ba4a23d94f38035691190734c79c14106b9523577f48c097306b3919c139428993f8cd8a95d03ec93eae6b45ab6b5faa8a7682c49847b30f27d93b97709f7f53d2,
  0x12cc52d171ae715251d297211a0c78132c2df9799cca2330f08947b3439dd3150928d4aa47f98a88a7b3e88592fae8b3ca0492d8b2b68b19a8bb18919b17acdb5eb4fb589708904187f3a77a47a46a320a10707fa2529e738536592b58da4b79f,
  0x13577f489a8968c68928c0919b17acdb5ea7b75397896c9eb06a0390707fd2e18750072e30032df000535431008a4c08883c83e0094d90707fa92f92d894b5f86e84b970890adba47a46a320a17fb7d02471b39c49df9c2a1e5943844910c7325,
  0x18909708dc96ca4d10a8003ae9be3803549119070004853b4ac494934d7ff47485303d4dcb348519ba1427971ab0e2b4c1af4ddaf475e925ad4adab57a4cb02b1883c84ab600094d9adb3951770717fe23d94f38035691190734c79c14106b952,
  0x148409b3182a2520158ae717552e2d99cca48314a5083d97d0d0211a0c781a3f32c0d949839190906a7fd9cfa1a4187f327ca139477fe3942899739c193f5d03ec9168cd8a993e5caa4fa4e9858ca7fb8b2b4bab6b5191aacd91cb61990b58b4f,
  0x19e342002241901327ca139474d900880110a8008b290fafcab6b5191aacd91cb5e990b5893c890970a7796ca4d38d802781a4c9a4b1884ba26abf890a258491ad10b88e80123294437c34b9425841d494085c88b863b161918625552fc34d7ff,
  0x1a529a8a51a19a18978177a4d1ad8044d999230e08883e92f92d8e99de8e78949d2b57b0bb1a38d387adb4911770a40718031108a235179f9c0a1ea4a385364a09aba34c8858f2a048eb0a089b7f54990d947a0894890ac31d2b8a4831429c993,
  0x13251ab9768052529e738536592b58da4b79fa4a8c690827b94780306d3824900c83249d97d09c48a68a49df9c28cd8a88a58ed8ea885a049d38a7b5b8e99de9d238d80203da5ba02a5aa59a009ff9fe9fd9fca589f19f9a57a56a55a549aaa53,
  0x103d80659136fa1e9728f3950a09960955a43ae24c0722a41af20a53a1b67b574af0e2b09a7b83ca2584ab1aadb32527da5ca4694903900810b80707214074045d32d45531200035935185603d8062cbb15b04b14b5cb5bac8a8dac9b1baf5849,
  0x18053240c7936a1ea098c69198f407175e8b8a41a4c83ca31b6ba2cb1da8b91aacd91cb61b02a76829b1cb601ad80498fadb177a4d06b80936f8f3955899b5fb0b950970a43000591a5d9494c180850885c87c23f1a1b161a685b8609ed9eca20,
  0x131a7c82111685292bd8374c180891d9105901f835431787655c1a424400987d9f7880b1618a2411868615512f383223f7153491d458534bafda48a2ba2aaec9cfa1a4187e610b8079739c18ba03d80635a2129d4972960916a298e5ac2994a97,
  0x106d97680d722b09a2510a80b31580aa2993e93d90f3b8a60a2fb0ca5f8ff94c4c0a5da2709f80c2d49cf9799dda1a86e4187e684932731400810a80b34cafda48a2b3b1a5e9ab9aab0ca2d94ca5d09f06d31580a3b75be99735d4ba1044860a4,
  0x1adb177a4d80e73b35720134f1e659337a903a2034d1dd9469179c68c19043491d495a96896797258c369af14bd10e4890ac97a979a26b1eb0f3431cba1c57f344b0e8f38e8a1baf7ae88ef9668ecaf6b3ab39b5fb0bad698f9708dc27da5ca46,
  0x110f9e494c38938137d17700906b810394aa43404980da47b0888d1a4c84bb1883c84ab60adb3943771778f780f3709508f3a439554c080ca9780d8c6ace91891b91aaa480907175e8f4a4c83ca41a2cb20804b6b9a2ae4b1fac7aa8829b1cb60,
  0x138d1343851134c53e14c73ea4bd3c64b83b34b43aa00880f39514a38811d0714dd3760e64cd3f31ae7974c03ce9ac925b54b55ae3aa8b069700a480e932a6202883baff90641d2a64252c141929d31809a3200b531409148435248c36d480349,
  0x181543410e7859ae4317e2b2011092a8e593d9949239af1af11d0a13cab54b55b57b22b218be1420094c181400410d02310b0311090351070344202b74282d242a2db31d0ad3250c83270d148936749138249338baa48103800fc37c0f138f13f,
  0x1adb3551420081ab8191b45613278aca1582c35832503c9c781807945f33114074045530d82e753a67a66a6535a35014203981743410e7859ae4317e2b2011c3540b79a20a53ce48c3744c18148c7aadb4a8c69a3a8bb65b61b22b218be142009,
  0x18b707813d07045f33045d3275621b95601b22447a355930ca92818a7e81735b0d349339092a8369168e5a3e93d9149948ccb4147b08a8ba82d3590ca4913878f4a4103d4da0a53a18c7b68b19a8bb65b614af0e28b884ba8583caf5b2198f9ae,
  0x1b68b19b1da8bb69b61b02b240a581ba6298d93235081e4d885499285386e30e730b3485171fa687f217908a83e92f8a392d92e8e992c92b852890adb8b33502b31768aa0711ad81d7971af4dd8c7ad4b19b23b65ac7b22b219320a581b06f13a,
  0x181e177a65a698b707813d07085b45f33045d32785a5621b95601b255c1a42447a355930ca92818a7e81735b0d3493390836916a3e93daf3b4147b08a8ba3590ca8b849138735581983ca2c82e98f03b310990ad68f49aea41b2081d03d4da8c7,
  0x183ca4cb30894b2fa8bb2eab4b6aa6fa6ea6d901a6ca6bb638ce3182782742721780718202b1979a26b1eb0fb05a1c836b5cb200e534208a00981583e8f38ef92f8a2b5b5b3a40a8f3bfb28b679c08c6b1da8b385752b69b03b27b240a581b350,
  0x18c531529552e17742a036966af6af1b15b32b14b5cb5b0a089b8b610e31d05f4553128f4a41a319a234273083c9f5b68b31ae4ad1b03a98b6aa75a5fb639a13518219a00e2b4c1af4dd1ad4dcaf475e1768da08f16f4c91714ca1754cc480350,
  0x1b14b5cb5b9f589ab3b854892acf84e84f850851b02af59f4a6900031d1ab0a18220ac8d88d795f8d690a8db48134b06a9968205841d406d3442751c52731c43482f627920f57e1cb44d04959721235b33645e07b3262d6b0827c4bc2b122592f,
  0x1950955a434c080c8d88d68d5aa98d249038449238d8c05972128d08bf35b33635932d8cf45e07b45c07427c4bca29916a3e2b125093eaf38e59949f5b54854ad1b03a9884e84f85085184baef9f4a698dc350a5c94b1788232b1979a26a24b32,
  0x1b2fad1ac7b6aa75a5fb631ac8267e891f1794da8e50708249948f4a97822a4131c05ea314543119a235182183ca4c9f5b6bb2fa8bb2eab4b6aa6fa6ea6d901a6ca6bb639a182500ab6927d48f17882383fb0b9f4a698dc350a5c94b8243708f3,
  0x189b3eb8ae4cd1474ae0e50a54dc1ac82634273036178283ca4cb30b31a8bacfb6aa6fa6ea6d901a6ca6bb6382800ab6927d48f17879517780f39514a0714dd3760e61ae9a00e2b4c4cd3f3af482583cb30894
]

def certLeftp4 : ℕ := 0xb67b64b62b56b39b3cb33b2bb29b25ac7b1ab03aabac0b13afea8da8ca76b03a9badaa8eae4a98a8bae9ad6ae3a76adcaada9ba8ba8ea98ac8a9dab4ab8a8bab1ab0aabaa1aa0a9ea9ba8ea8ca8aa88a82a80a7ca79a218549259a39a4a74a72a70a689ad90f84b841844a63892a64a62a619a4a259a384a84b9708c699091aa49a24a1ca1b89389597fa3a837848a2e84a8f8a268f28eb93c9aea218918528f38c29488ec9448999cc8e79ee89292f92d86e9f38cc93d9e78d184a87e9a69d79ce9ca9d58ee9cb93d8948938918e599490f8e49a59b29b09ad9a399c99b99686e8f889889889385397b89191c9188a68f28ed89289983f82e94394a91b93e90f89793c86b8948e48f88f68489268e78968718c28909229208f68f49138e78718d18e290b84b87b8798389028fc8a78a48ee8ec8ea89a8978958918e48d18ca8338c384b82f8b48a58a389b89889689489289086a86785e88482e87686e86986682b85c85985584e82e84284083d83a82d75324124324578724953443075310f00751781f14217817700044f7f28111ad6280076281771ab3c23bf3bd0a32752772792b227f06f1450044c44bc0a47fc3517f82470921ad1423b56281191787f04af2e512f7e85c84c57e67e55285252107da0001ab0a47cb1b17bb75371f7e20ee29813a1780081637a42a12930e30181f81252090707db0f901403b7531787d47cf03c27b7cf01200520b10b2115243c92053801425b30a07257bb3c23c03bd3b83b73b53b13ab1b16282734690050064d844b0a40a36287877be7bd1a431709f3b03c33b93c34c10a071f2931b31852f13263da29813e7b11072465252d416373b3893de2730a110a7ab7aa0047a920d7a47a230a1412ed1aa07132e32579f25224823d35e7593470072b317814279917a1ac0e10e00df0de7974510003a12b27bb17b7870007957947934464b20a41ab3c10f60ea0e93aa1ae0b13b73820713eb3bf2e572635e78578420f78378720f2b33425ca5c84bc09e05d2752731b32cb0311093263e738f2b100000003c0a117125e0011ee06444d2693b927d1773e713c32e3d43b93b05b94b500a1e11e036508d1ce1d617b06f34d06d13c0b476d3c911c31631f0040b63ae75371f0000701ad06b0110712693d23a51270f031f71713c3e23be4341420a138217817837f20138f38514276527e22739d39e3be1107521750aa0a90a842d0a400339e22734775e06a1e648848648548948724827e3b73e33da1060fb30442803c0700cd0cc3643880021dd0181e435635f06b21300771f20f20d20b00038538017200806d00627325e2323de3d33cb3ca3b83af3a73a600323d4213252524560400711ad10e07037f0c538d7591730ac00608e0ab0c534c37036943f2091ee37c1313d93ae0a175436c48f00a75258358444037100236538806e74454a74324974213f4bd3511413aa74113b14074039d1310723c10a211012711c1060fb0f00e53c34c14bb4b94b54af0a009f41c41640f40a4043fe3f844542f44a45310e00873c05404c3032fa19500919d00114f43643100804503773946b73801601c2a12aa04e05500046016d16800805d43543330b30a16216116044c52435134c00804e2fb2f23163487360690050613150392bd35414213e47400943b47347247147073000544944871e17648478672b48e48a48b48c48d4413470037260040002bd2b111a10e52400603a71713d2ed03743a439752342008707
def certRightp4 : ℕ := 0xac1b2d843b46b48b3d844b2cb2ab269a4abf892b03ac8a1f8f0a8eab684ba8bac0a9baada8cae3a8caea86fae4852add925a8eadaa9dac7aadac1a8b928ab5ab2488891a918f0a9fa9c89aa8da89a8986ba81850a7aa258949f585485323fa73a718ffa6a8c783f842840a649a384ba631aa892a249a299089186e89482991c141979a3a837894898a24a21a1fa339f084ba288728e896684a86e97f9a484b8a883fa118ee8f28e79ce9af9088988f28eb84a4ae9149948e58918529e08e48759cf9cc9d68f020e8cc8969a38928f49139af8d19a69b39b151789499d3b406c93c9388e789a8718925cb85391991b8a78a58ee89589a8918d19352b391a91492589886f8e489882d93706a17a9279258988948918e492392191e91691490f89283f87690c8d190687887506c8fd8f38f28ef8ed8eb8e789989686e8828c209e8aa8c48c20384548a68a489c89989789589386986b86988583c85287786f86a35686585d03685684f84b84384100441382e43b47047147247344943b70778543543481f14244b44f7f28117531781777cb40f4483fe1ab1ac74142141c3f848548648748844a4414492983e33d914232c1ee35a7cf48038d17740f3f83200005c839e0093240712733de10a41972216816306b4512b310a1aa4b242f4494480094b43143261ab06d52521000500930f41c35532335810e41931910d43a4392b31aa24613e00a1411090007aa7a97a41634c12775941723a739e41303979742842141640f40a4043fe3f844642f23f13e17000971f3a144644544a07106d24555d1423b40003c15c03cb3ca43430e32423f55156009f00514244c0041b30000032115245964c45c914210c42b10d10620b00810b24535103703d2b313f45e45c0375c15be5bc3823800711ac0001aa1764af3854531a91a71a51a30a571f7834ae42f79344a43f7941af47b2b21b11af1ac0073c31a71a51a33b01b016f4bb2480024cc5c032d00848743044700851743145632d0001103e33da3be4551e11ce5613254290042d44c627e31d0024530700080065c403835045871f5c63bc2b31ad5ca4c735b5c75bf5bd3af3a727a27727558c16f27527344144058507006917506b5c54c035445b10848c5bd16045344d09f27d09f10748938b5c75b94c24b435634835a4c64bc10f1ad4863851ad17a49059200038a00045f5cb3774af5b309f4bd35100617317116f3c810e09e0a15b237617736458a27927527327b27738338e5bf5ca5c84ba4b834e3c20a400817116f48849206a58810b31b58958b00244843543343116216116052438217607000217438c38937d5c84c35c54c14bb4b95b94b50a03813c035938478744745d2b313f0a406b49100017300631c17617117517348148d48806f59558d3803584c44b90035bd48907027c17916f17117b59106c06b00007027900034300954b0053be1107403b903d0051424540a14c545c0000a435035735534f34d3493434bc3d33ca3b83af3a639d0033bf3bd3b83b73b53b13ab0a36287bb7531ad0a45c013d13b45345155624224503651775371f03c13b03c24124313f10710941d41f45045200410d52a52821014121300755845420f20d20b71f00035434e03713f45144d45934c03945a13c13b45900132035614414003c24624924524324123f14313a78775300017827900017527b27327527727927f47a00030f10c72500500332131c52900803c13d00544600114503b00034820e534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2089 then sym :: acc else
      let shift := 12 * (sym - 2089)
      let a := (certLeftp4 >>> shift) &&& 4095
      let b := (certRightp4 >>> shift) &&& 4095
      expandp4 steps a (expandp4 steps b acc)

def unpackp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp4 5 (w &&& 4095) (unpackp4 steps (w >>> 12) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp4 rowsp4 rowBoundp4 unsatp4

def fp5 (x : Fin 4 → Bool) : Bool := (63680 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 9, 10, 11, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x16b23fd03d2a44470398007ff14340714140313f40013d3fe7fe3427fd1f03420cf7fc2b046c0005b23aa1ad0a56ab00b2b14482b53de2a74432a94442ab4452ad4462af4477fb1ae4547fa0a52b26a11572107f915620d15520b1540002127f8,
  0x15686cc2a154a15e8088070372e624519424319324119223f19100036134230f24803c03a5686c16b214346f0003428060098053838044c711c0a56ab0005ca5b23c33aa35a0a209e1ad6bb80380203b13d03a13b45a4462a400034223e80103d,
  0x146a2b26a17fa5c43bc2ac2aa2a82a61b00a56db21c3540fb2b046c0005c44c10a51ad6da9e613f0499e580e80d80c0009e48018129e613f0499e514340b80e80d80c80780824980b80a2b50372e624519424319324119223f1917fe3619e403c,
  0x16e200b2b53de2b34492af4472b14480007ba2ac2aa2a82a60a41af6dd81c00f10b00e10900d10700c41224c00281b2987f8a7a32d12630e0cd00947271f3e81aa0071ad6da8177fc8168151af0fd8148137fb1a34674c036a1a54681a74691a9,
  0x124140824340924540a24740b1426cf9ea6e324980b80a2b57fe35b8298098283216e482740a24740b1428036e224118b5622dd9e92431858249e88238228217fe82081e23e81d6e317a80755d2c381f2454064580587fe81e24224023e81d141,
  0x11af0f30004ba2b31b01a81a61a41a20a53836fa81c00f10b00e10900d10700c41224c00281b29830e0cd32d1268177fc8168159eb7873e07f882ca7a00947271f3e80005bf4ba0a51ab6f940824000924340924540a24740b81f7fe82882b009,
  0x104f4532c013b45a03c7117ff7fe59c56936034f34831427e23e71280307413f07313d07213b0714652e78309ec0392e982b7fe59c56936027e82871119624682719424319324119223f19182e24882d21034f0f12b046c1ac0071ab6f95be213,
  0x12432a92422a724109f38810d3f752a14852814383c9f0a7b2100088363893129ed8348337ffa7a2791b62734134980c14930b848d09d8320007ba78675271e5d058b56983127620e20c20a07006b00817171304414280304313f05044c2ad13d,
  0x113f40013d3fe55016023e71284d84c84b84a42727b00281b2748498488478468451aa0075852f91ad1271a90f81a70e18441a50d51a30d44c63834cc38c8439f29f11af6dd8040a56db5c521d3611e783e83d2751e159d33839524a2ad2442ab,
  0x10c582e85149872d8520c31730c21710c116f0c00009f385385207b17307a17107916f07817746447a2f500037627a85107171f8502a284f44703980014340714140313f40013d3fe54b1599ec3426b17fe03c84e49e800247164143407141403,
  0x11ae85f0a21ac74510d1a60071a90ed1a51171a3116a7c85b3c13b71b01ae1ac1aa09f74400a27d1a82771ac2731aa2791c885a85985885700038a85634927e27a06d73f85533706d2f259d1e457e19d00039537632c30f07006e27b73e72a177,
  0x127742327942427b4257fa37634217974742617800683d86d86c86b27b19d07130786a2771ac9f99f89f786486347b2f157f2f28628588618597fa9f637630f06d7460f81a80071a70e11a50d51a30d49f283f9f574485b3c13bc3b73b43b01b0,
  0x103443129c82e20a10e00975029c0083ee43003410600481910d3f410b3f11093ef87032d30f20b74f00f86f10f01010b00e10900d10700c00086e6dd2a74432a94442ab4452ad4460007ba0a41af74a07e47a2f507042683d833273421275422,
  0x13328655971d87fa38f85417487d27575441b27887c41a2754192734188337fa87b07087a0068791750969fb8768758740008733839f387212f2107f912e20d12d5162519fa24c00975020b74fa7a86e82e30f71e75181c03710b036109035107,
  0x114088f07313d07213b07100080188e00103d2db84f45c06344703981280014355513d4fe88d88c88b88a48408a88988888788688588413f51a9ec38831588314153788248c09c4800810003bc3b43b035934388188087f16f75541687e9fb492,
  0x103975888e143557a0089f88789e88538a31f3883165921c85901bf89d27341589c89b89a88d89985c85e88c9f0a7d88b8141415399ec88a9fd8822774178977fa89687b2741ad89587d17375988f04989480f80d9fc892891144890039758074,
  0x113f51b4808b08af75927575416f75587a27d19f27b19d57f2f2a0689c8ad89a8ac8ab8998aa85e8a98a89f0a05a04a039ec7bb8a68a52f488286b0008a43768968808a330f75b03f14480380203b13d03a13b0390001428a2a02a7e8238308a1,
  0x18b58712960052977f843075da088b400729a0000088b303710c8b203610903510703400010e43075d15d24682715c24315b24115a54a2a280881f82f84e84f7fe44634330e03c75c005a0780e8088a184f88e8a2143556888886884883141538,
  0x117507b17307a17107916f07847a75b17976227b73e8bb17b8a52f48baa0a8b83763438b78a332c76342127200a27542227742327942427d4268337fa27a07017976275a44675ca098a18b58b37ff8b686e7fe36134330e76007614275782e144,
  0x176640624400924340524140481f7fe2468288c275b47b2f1a0617976227b3e51773e471e75132c7638c15b334130e76089c8ad8ac8ab8998aa8a98a8a0e342816a0d8a78159eda0ca0b3420cf0008b88b78be4af7643364990c48bd8bc06d2f1,
  0x185207b17307a17107916f078a0da807fd9ed81f9ec8caa7fa0b4af7640008b82b38808be47b7691fd8c937c2fb8c88c70003b0a0f87f34976821e3883168c65901c34c00fc0003bca0f87f3557672088c53803048c45881b10003b4a0f87f34d,
  0x100924116f2458d12c59ea2b900035434f24824682803a55676ba02a7e82383081234d76634976835576789b89a85c85ea0ea132f18c28ce5686c13601e659c33ba123364990c482b8058ba83d32d751a1127341c8cb27741e30e07c71f3e4176,
  0x182b7fb8057873e09e8a148828703bc38d35b8d534288127b2461ad9f387f009348770005a0780e8088d28d434f34814489003c03a13e76f0059e98238d434f8018d38d2005a0780e9ea2d49ec13f4025611857fe82934889003c24376c170242,
  0x124140181f7fe24624423e8027728e302b10702a42928a8e28e18e087e86d8648df27b9f38de10e8dd06d00938877100686d86aa16a158c68c54c00fc8c435476b34c2b25571718082440098db8da8d92434022414018d88d783813e76f8148c2,
  0x176b88988788538877110d01410b01341825c9f93151a64818ea8e98e88e78e677027d1e759d1e427a4528c28ce5686c18198b400729a82b80586b9e88bba148828baa0a47a3be3bc3b43b038d36135b8d58e52ae8e485187f32c773402242009,
  0x188b89d88a27741789787e83a9fe87aa1827b3e5a7f88271e75186b0008a432d8812742728808de89009f87d03930f77408c86287e8dc8f08c58ef8c48ee34c2b38ed5541694c21072420093562cd2413ff8eca1780c8088d213f772245171556,
  0x100031b3148f48f31c08f28072431695903172458d12c588981f8877fd5552b388288500048c3bc35934c8e527b2401ad87f03903638977641787e86517741e7fa1781748de0708f1758a0089f88789e88588d38a31f38831688c5921c85901bf,
  0x13203148f424777b00820d13220f13890020b14051d2595212628ff0008fe3142128fd0088fc8fb8fa20b13b8f98f88f700032732531b2128f62589fa28b42b03010881c01410b0138198b40003273141068f48f587126700525841f01b418011,
  0x121177c8fca088f987032590a3148dd00800377e3f020c00881a20b3ef87021020e00890d27b42602690c90b42527252a14852814300090a10e8dd00321177ca1c90886f8fba1b8f884a32618e906a1a8f9a1931916c213903902901563554325,
  0x18578ee8ed4c21073562cd45f06b45a90f90e0475552b380d88d88c88b82b8088197ff8e188a9f8a148b48828e048d09e8970005843be3bc3b438d8208e527e27c2761ad8d387f03c0360088af77f25741801151c13220c00820b3ee10600490d,
  0x19f84818ea8e98e88e78e676f8d289b89a8ac91385c85e8a985da0da81a0382ba1e9f7a14a1d8e58808d309f87d03c8f417478000484b90b9129119fa77e10d4b510b49f24777b9108633897763151a65622e12413ff3231ca8e227a00a2791c8,
  0x189e885919388315a221747808b600725230f7749f88088d29f927d1a84818ea8e98e88e78e676f82b8a189c89b91389985c85d816a21a208378b5814a1e23f916915a1f8a434232d2b388013e09f87d14078100aa111768af77f8f19f927d1a8,
  0x18de87d38878342027a00a8f11768af53991b85aa2427d1c386c2731bc8ef857864863a238ed8c64c21074c00fc3562cd3542c49ea2b891385d83aa2081482fa7f88245a05f4580584530517fa8b789587d03c14178200589480f9fca0089f887,
  0x11b758a30e9269258ab8a08a889f83a8a789e8148193191af9197fb9249239229184870967fa5883253202b392192087d03900817578600491f84b91e90b91d9129110003228fe10e005785a258cb8bc86d86c9f786486300091c276272178172,
  0x186a27d1b1862858a298c434c2b25602d8a288d88d713e7811417828a18b532c77389b89c8ac89a91389985c8a9a279f09ffa822af441814a1e9f723f916915a1f8a48e58e489587d78700490d92a10701b8faa269298f742892892781b78531a,
  0x1a02810a7e93345e9328502c593193082b9ec92f92e7fe38882027d24723e17706b03c3217891c25903138898878850003bca0f92d38978800aa118cb1768527868b692c92b8f29232467722458d12c58898878853887832771ac2731aa8da8d9,
  0x193b41893a8b29391403260bb8748ad8aa83b90091e90b814a2a7fb3217897873e09ec9e782b7539389013b038835b8d593793617792d03c93524778c1fd37c2f98c98c78c80004813b0a0f92d34978b3f220c00881a20f3f387021020a008934,
  0x10a193d48d3144853025901c38dc3542c58c555c1785881b18c481924477234c2b271f3e48828d70003be3b438834f93724693617792d03c03988f78ea02a7e8238d48d514489093ca02141051a7e4522b845e9328502aa34978b550165480086,
  0x1874943a2e875941a2d78789c8ad89a8ac8ab9138998aa85e8a9a2c9f09ffa82a189fda2b23f916915a1f8a43953428b793f07009f79078a84d90091e819a2a87020a10810693532078f77d90c90000927791e91f93e20f138a2a91d521262321,
  0x18b249fa1780c93193092e32078f20d13220b13151d25994b8f58f394a4812f9a2f8c74b48e676f13f78e80893c14194978c38978882b8a18b59488b300994707d8f631a097946a7a83d8cd71f3e43260bb2751d82731d73240b29452791b6944,
  0x13587960061770a186d86a9f9a168610009f632185106d7950701440059e90001428d394e23e38f32e94d5971dd0005b23c33aaa0f0a209e06b35a79345e94c00034224680603d7926cf80814580a2b582b7fe9e423e03603c791a1c20f3f610c,
  0x113e0a195535b7992c803c6f24590597fe35432023e14379875f8b34652ed0096c003c6e435a7933587963601e659c3377fd7ff8bd95488206d79585b3c13aa3959f69e48e58c38510a20a195306e32179723395295195094f0003c1a0f0a106b,
  0x186aa3130f746861a168efa1230a8ab5be35f9264bb0f058b1b992b55f2cc34f2b824676545a05f4530511407948239598a08ee889a1588d8448888c1843958842a308419f1954a81a1081a8148b47fba2b92482b88286e7fa56132093723e880,
  0x17fa32093723e88095d95535979d8d12c345805580089445b2cc55e17f00095c8018d303724579ca1c90886f8fc906a1b8fb8f990584a8f8a19a0892492b71f9015613278fe31400824779ba1c20d95b95a77e906a1a8f9a1994a93d8bc8b691a,
  0x196195327d79e96095f95e2a855016124082779c14194979b3260bb49233294a93d8bc8b691a86aa3130f746861a168efa1232e8ad94d5971dd35b7992431858248218229598ee8a0a928c19588439579f2a33a32a219fea8382b9e8a0ca0b86e,
  0x1178070963a1c20d95b95a77e906a1a8f9a190099477463240b23230aa93d94a8bc86a86d9f99628ef862864861a12325a3b95094f35979d03d6b214379881a8b49243217978eea928c1958a3aa39a38a37a7da83a1ea2b7fd753a1f8b83428b7,
  0x102884b21114881991191296787090a00896696095f95e2a855016124082779c24376c8249e88c282b8217fe95c34896581d96400a833a118cb27341c00091c2760701777a0a258cb8bc8f186c2731bc86a86d9f99f78638628648617fa9f627c,
  0x184a8f910b49f9048eb96613b04e3231ca9104522b8a3c913a2296b96a5bf2129fb3261db3837528749438ad94d8798e27ffa08969954a2e88296894e85b3b73aa38d38a3882b327b2461ad9f38900a295d06b0378f413e7a39393f184d90b10d,
  0x138330948709696a8d98da24477213e7a327a4522af4411777a0945879942876a3b94f8bd9649639598a08ee889a1588d844888843958842a308419f1a0da81a837fba2b82b8c28b4882a3d93693f95d9558f42467a4a1c90886f8fba1b8fc8f8,
  0x18f752c92781b96f1ca31a1725562b991396b9105bf2128e2a3c383309922a2248709696a1777a0879945a2ea418aca23a40951958a85898a81a0394f8d98da8197fba2b3592d38829238d87faa3e96196d8f413f7a51715562b991396b5bf212,
  0x18f920e77d90c8fa92a9068198f792990587032531b1060080037a81885612d58e292296a879a2ea418ac813a40951a85a059eea8694f7fa45da3e8548dea423587a706614096006413b06300080113e45c7a601b10600490d90692a8faa1a929,
  0x1a33a32a21a82a44a43a08a7fa0b9237faa3e85414295d96d8f41407aa9393f110a81c02884b2111489129679fa7a88f33151655512a892655f2cc8ec44c04113c90e04e4522b831a1725562b98199238923483252478018d30378f434f7a914c,
  0x104f4532ba55617320f13891f93e52126291da4531a1b73261db3191af27a00a8f12791b69714849708520969418758ab5be35f4bb0f034f7a992b8223587a79fb2751d82731d78749438ad94d96994e45c7a613f7a5a418a0a368dca34843a3a,
  0x19738b375393890197592123e88095d9740377ad41f27887c41e8cb27341c8338cd00091c07097354d9221748af53917153816f5371407aaa41813a40a858399eea86a1da3e97295d96d8f41767ab77d90c90091ea2a8f255d2c345805513a960,
  0x1a2b7fd973a1d8e597793f95d9747b01c889d27341385a96c8339767fa38a87b27607006b1717af03d4462a494c03c7910377ada468889f283f8399eea1892c7fb7fd8828b39237fa34288188095d9742477ae7ab82b8a13602e782d8b59e8818,
  0x197587b24788017010ea4200916e7b31e432d75196800059d30f27b7b26bb96983c94e83613f51a4930b716e9797af87a27b3e571e3ca0067a4879945a2ea3b94f9648c29591439787922477aea418ee8a0a92958843a3aa39a38a37a7da83a1e,
  0x10a209e06b03716f7b428042702792655f2cc8ec8eb9e593392f32027742502210a81c02d10902b10702a42928a92b82482282189a4c437a5c997c32482b8bd8059637fd8a0a48a408ca843a47a3f97b9ffa808e081487ea1ea2b87a97375397a,
  0x12b38e48be1787b67b38199232467a189a4c437a5c997c3248e087e87aa41959a00a1588d844888a49a308419f1898a7ba86973882a3d97d88016e0a19550091707b553714079413f51a82335a6bb83c8368824930b70005b23c33aa2b3977972,
  0x17fa3948318e4a4227c7b876227b4257fa07097e6bb96983c94e83614153813f51b4930b81707b527b7b259c33716f7b48bd82b9599638058bba920087b09579f2a33a3227d79e80483ba8009f7907fd814a438ca7fba0b4af76447b769a0a8b8,
  0x180603d7ba23395295195094f9648ce32d72d499338a2d33a03d9802e55682e659c1e727c7b87fd89ca008888ca4cc38ca4983f97b8168989efa10a865d124997ea1d3948318e4a427b91e327887c1e22751e12731e059d338a87833a2b97e973,
  0x127d1e7a4c1e559d338a8781917742096827a7b95686cc8308121439787ba8a0a4688889c4cc38c7fd8138ca843a4784183f95497b9f53885d12493957b6a4ba0da7ba449eca0ca0b97e0009758e48be7bb98175f00946f4652ed94c000361342,
  0x19750a40719834631748af46217146116f46027919b27719a27519927319857e19d1774708bba0a27b8510710097bc27791093091796a8da42502213e96049f13b49e10a81c02d10902b10702a42928a8e2879942876a3b94f16f7b49648c28ce,
  0x17bf46417672a49933e986a88a1371f0003c93aa83117a0a40a207198432248f0a516e8af09e17109d48c31917508d48430717707c47a2f58eea158c1958a309549f53885d124939533e49872d92c8b30097bc968179425a4b83a9fea44a0c000,
  0x171e3df03a3cd3762f47523e006e3d37867c062b3a76213a261f39c61d39661b3950001ae85f7c10c749933e89c986899a887bf9849830707bb1ac745a4ba0da82a44834987a0c0001ae85f7867c00d03427478c195497b8159eb7fa8b71790a1,
  0x19952e880884f88e8a21439949934739ec8823611283420cf1ac0071a91241a71231a51221a31217fc8170a47c18168148349929820009913aa7c27458347bb99098f98e98d98ca4fa4e39062339130e2526253920063c73422a36273931ad3ea,
  0x17c21ab3e81773e4865a51992a4b3bf99b99a999a509983ec1ae7c21ab3e871e3df7523e0a8999639062339162539262739330e2523422a33762f40063c703a3cd06e3d371e3df7523e07863e17ba3c662b3a76213a261f39c61d39661b395000,
  0x128931b0983270bc3250b3a4c0c548730c49333049132749933910f90299d39438e38c38217817706d7c799c0a517508d17309e17109d48e31b48430048c312a8797e38a1083880fd39512a3800e70714744c23734c036a8174b83580a474a1ae,
  0x1990a55a5499ba53a8a9a102310c8e39a025d42527891f93e41d266314085a4c75130e07c31808e3200a04802f747a2ee48430048c312a2d7c797e81999806f99f99e39438e38c38938238137d3770701777c826e41f01e86fa1b42a292906428,
  0x1a871777c83836fa38d11438f11f38a1083880fd3800e737c0dc3760d14bb36297e0714741a946a1a74691a54681a34674c537d4c73862b26a14c23734c036a4b83584b434f7fc39512a2a74432a94442ab4452ad4468170a474a865a518347bb,
  0x1a0914580a9aaa5782095c32403c13e7cd794823141949187a09822753a5782032413e81d7cc0591427a613f0574582c845d2db1459a9a5782932003d7cb472a4c126817a563c89a6a509a50a516e85208d17309e17109d48e31b48430048c312,
  0x117606c0085be7cf77224517f2471879255602d8a288d813e7cd23f9937cb9319469ae9ad83d86ca3ca2296a9fb2751d82731d797e07132c87487927b1d2945943a2e82fa5827f9ac9ab99e87338a38832432017606b7ce0058949e59fc9ea7cc,
  0x130e23e0717d075a44675ca0934274703d4719849830708557ce38e9bc3834c711a3277789bb90c92a10b93913ba3b9ba3257a89298fa8f38f79b996ba60846813a5f8ee8c1a47a5e9589549f535ba8d9b59b49b39b2a8ca55a54a599afa8b30e,
  0x171f99d0089c17f93f69c090890910c77e9069059bf4c437aa60846a5f842a5e9f53769a5a5681aa65a649ef3b1a8b4cd0089be8502e90372e73610c749933e986a88a1374734375c8b503d4718b39848b69839a5a63a8ea62a4ba6186e9bd446,
  0x1a6794648408f4800869c49c384e94394494194214580aa669b19ab99e87338a38385632331931597295506b7d52b28d7a288d882fa589c234c8027d402c10a77e905a60a5f9c1a5ea56a6583a3b1a8b3253200080a17d37f93f69c090890981a,
  0x193b20e77d9bb8ee90c8ed93490b9cb9009113227a28ffa458aba698ad8a89f48aa9ca9c10a17d3a8d9c99039b39b2a8c98f9c89c798ba8a95220a9720709c63207d605f45b2cca682ce55e18124676514076f13f7d49c58459ad9715852f996c,
  0x1321a6a8dd03c00506d7d92c555c9cf77213e0059ce82b89403d2c880f24517f9fc9257ffa5889281e24223e0397d8058933a682c555c9cf76503b9aaa5781e8289ce006868a3117708f86a8618ef862a127d5a298449cd8c93182629cc520138,
  0x124376c9ce9319ad8459ae83d85a86c2731bc859a2f9cc93b9bb90c93e91d3190e488c94588b8e188a8e089787e91b1770a1a248b68ef85786386492ca2384832c1258ed8c685c899a6e82b9cb9d1a6da8fa6ca659f7a6b9f0a7ba6186e8df323,
  0x117f92580893c9ce9ad931a3ca679469c492e9c39431769d99d89d79407d98eea708ad8eda6f5ca9d68c036f82b9d10717be9cba8d9d580aa66a8ca559c8a599d4a509d3a6a8dd03c0053237da2cc8eca1793355e18192f8242467a1821a687d8,
  0x16cf80893c9ce9c5931971930a6794648408f92e9c39431769d99d89d7940795a299cd31826141c016a2f9cc314777a709b98ad8c6a2c8aaa6e82b9d1a90a74a73818a72a51a713bda53a8a9d39d09559351077db05da179fc13f772247789245,
  0x148408f9ada6796c58a9d89d79403158ee8dca708ad8ed8c5a6f5ca9d68c035482b9cb9d19cd92e9c49c3a91a8ea51a71a81a618df32332131923e9551777dd27c4260263237da90c10f90299d9d3a6a10c10603c00510a7dc0864812f98c7348,
  0x1a061777dda299cd31826141c0188ee8ed9cb32227d52a14821078a10a7dc1077dba45a70a698ada6f9f48aaa6e9d13207d682b9c10717bea90a7681a0079b2a8ca559c899ba53999a50952a6a9c620a7de78da687589469ce9c5971943931930,
  0x116e13e13c13a06d03d1427e11c18638ae27a7de8728139bf8ab8ad97e8c685e8a88aa0717d09ca8a29d282b9d19da84ea91a58a2ba6ba0da20a619bd9d330e9db03c7e03f110a8e33ef1073ee9c110f90299d0089da00686a91ba248628ef864,
  0x100493494b2111488f59678f3a5f89f88689e8849198839768329de8799629503592db45c7a6a789488b68f692c9bfa6932c125a7c899a0ea132f257e19f3422a48a2a8d9d59a99dd9039b3a779ab9b0a55a549c79afa4e9dc8b987327d854174,
  0x18329de8799629503592db45c068a459b985da0ea132f257e19f3422a444703d92c8b3a7800946f1427e113f05713d0564582c8a2493186386427c45397e8aea90a76a08a65a2ba6b3bf9c79afa8b8733883273252b01ac17613a06a03d0707e2,
  0x12ed03c7e08139bfa698ad8c6a7c8aa9df9ca8ac9d29c19be9d1a90a769e7a72a51a4ba0da20837a619bd4cd46530e9db3217e47be1794719839a5a6317b9aba799a6a5003d0717e314896721078a84d94b8f58f3a5f89f88689e884919883976,
  0x1a69a78a7c9a7a63a08a65a623c2a549c798ba8a32085406d00809f7e516424649e84d94b8f58f35501608478868848838329de8799629503592db14305323e45a45c06345304e27c45313a7e286d2b196e12791a864a068ab8a897e0717e3361,
  0x110b03c2467e708c87e91a8f086291b8648efa158eea309589f57e59a5a63865a6b3bf99b99a999a503201789db06d7e60819e086a862a298619cd318262a2f5201389cc93b20e77d9bb90c90b9349009118ffa318ef8ee8ed9cb3227a2a459bf,
  0x180e84da1b84aa608498439f53759ba3257d69ea2d456179b8ac97e9be0717d082d4cc12692c8a28b3a7884ea9181f9eca6ca65a6b9ffa898d53483278fe3141429c62477e82ce55e17fa282447728d813e0058c213d49f82ba8e9c235623e13a,
  0x13257d38409589f537f9de83c17509616f09338f7529418759458ab8799425be7cf9c1876a2d7e682d8b39daa9181f82c9e7a72a51992982a213b5a8a9e132030e1789db0707e92bd55717245305131b26814000552313e824a0721078a45c2d8,
  0x10709c63207ec75a4467d01439949937e3a589bd30e9e27e713b49e2477e882b7fd8a13437603601e659c3379865d071320f3f384d83e8458fba1b9ad9ae27c7af3190e484796c5852f98f884a27b1d2841a60849a5e9768328484c63838448ee,
  0x1a56a6ba05a619bd9e130e23e14200803c7ed1872467a18228308129c593185834973f9ad863a408579ae813a858ee9588e18048ae09f37506b3249ba4910b23257de8cd9c31767e997e9daa91a8e83306fa5a9e39a299b99aa8a9e130e23e142,
  0x17f121e8c63883159d192e9a7a63996839a8917787f3217f07d3846842a56839a893250080a17ef1f29543762f29f5375a123249ba4910b2a91a51a64a8957f38d1770703247ee7de8cd9da9bf85ea6e9d11767e43207ec97e4cc1269e28b39a5,
  0x12e9a8e9bd9e130e1770083607f47e997e3217e48ac9be9e2a639969bd4cd46530e0081767f22298ed9199cb9c43227a23217f09488ae8f606b337a699869f4a887ef3247ee57e19f59d1e69c3a9181aa65a51a4ba218a7a618df360343974177,
  0x13424ae0ce8048bb09f3878ba4cd12532d7f59a5a560a39a49a69889dc8b97f76f21427ed7fd8a13437603607f48ac1767f29be82d4cc1268b692c8b59a7a639e8a58996a6186e82e7f503d4462a494c7fd3437f103c0019e20372e7039
]

def certLeftp5 : ℕ := 0xa84a63a759eca58a5ca5aa50a50a50a4da4aa2ba3fa349ed9eea04a109f7a019fe9f49ee9e79a49da9b182c9877ff82c86583b8ab8a89d29a78199829d08488509ae9a89988989a199699596684783f9b89b68a59b098c99899d9a19a39a298b98999699798a9888c098181685384281395788d8f68147ff96d96384484096e88193095184295684083b8898dc84483f95491b9568c994294085d8bf9118c58db85d8fc8cd91a81391783a8a78b97fb7fa90984c9058fd7ff80f8628dc8d68cf8558cc8158c38c08988658828b984e8198b187283983881482482188983a83883380c87787186886686585686085c85484183f83b83983783582f7fb82a8257ff81881180f8093c07eb38d0063880062134130087df58a59406a09e1453ab3213660fa1782467d70e40d91050032133bf3b60081b10aa7ac3597d23f510f7d15695ca01210f0ee1aa2b21af75310f00771f17b0a33b11d41cc17b78775375371f7c23ab7ca3c83c23bf7c941978700000016f3bd3b53ab7c50007c47c323f03d3d91aa0a33c23c03bd3b63b53b13ab62845424909e7be7bd34532d4643397b723e38d34200017103d1ad0a62b30087ac1423021723231ad03731d35f0062dc3e527d7a223e7a179f3290a113d13b44d09e35420b10c79137036735503c34307032537a1d41117946bb6b201208624700030f1dd1d075232e32530a06d17801608f78d77810820b71f27d1ad00578a2c30361c331417a0a106b75118701e26752c0021812ce2763e375324709f01802326127c0a609c31e0a809f03b7534130f027c2731c113c13b77d0040203203f73f403002c28200010f71f00014327431877a14c15013e28328c26877977800677717a7750a831e22936e05d00558537d5b94b43482b31aa1091d23290b038d16e10a2082d351b51a0650492a334f35b13e76e55d5b237619542041f41d0d034a0db1a83653530e61ad7651f20a13d607000200625375e0003951ad25375f3c775e10b04017017300223e23321237f37635b3a617b06f47a07075a2ed10736e22900a12711c1113873b808c2b309f05d2cd35634c14013f7570e63532083030fc0db36534a21e1fd2fa3ea27c17806d00606d27727a7530b00b80b732430932d38d75200371e00474d09f1bf07d08c0820811a21a13d73153163032fa09f0a437535a37e3c31c62fb30431f37c06b17672a17517803929d71a00402f02628b10511a0d90fa1a81fd36f36635434c34b1b900a23e3bf3b33ad3a039a32d3dc3dd3d808227a0013d032d7103df6f203735403c24506b06a0652dc2d42d33593d232103710d0053cc3cb3ca38f3c43943c621e6cf0410580552a92b22c414503b3480010091446c000314113f1420053d17526b13463e178620f69e
def certRightp5 : ℕ := 0xa36a6d9a5a639eca5da5b989a523ab5d08bd9eb957a35a10a209ef9fe7fb8269ff85e9ef81a9b09c19b29a19a79a182f9989828138c69ca9a582c99627a9b903683e9aa8189829878658159048498430a59b79b199f99b82c9a89a79a498e98c98a8bf98898b98998500898297f8438898428899488158350a18bd8dc9568817fa96c8ac95784183f95481388d8889568408f095784487606a8a88658ff8dc80885e90600a86d8ee91883b8399147ff8820089078fc9048148eb8648137fd8d006c8cd8372b309e83b7fb8bf41382b81a8118ae8988a78370058258a08988397fb8938780048698678333880a085d17a84284081683a8388147ff81403882681f81900581035434507146516e5d01703df7c317620b75230a32537f7c93a638d0a14c023e17a1414b84b44c209e7c93bf3b303c34d48e27c00010d20d3245c800023e4184c531a7ca7c24547c93df3cb3ca7c57c43a63583573d83d73d03d13df1aa3c40a53453c43b81af0123d67c47c50063b33ad3a071f7c37876286f271a7bb1ae3d93453bf3b83ad3a63a039a3942b239438817827b0a375e2ed06d17927a2334af3ea0066f227c48e78607017717858908c7a22470705934ba17435b71f52b00524635906d4901780050410400a13563f53f40365c75c55bd0705b309e38d5c85954c545f5ca14210931576500425335a27717659659458a0021aa10731903731401278a3ea2b323e00810b4592dc35559155c48c09f30f32410d41e28228332355f00771f27a27c1ad10b10d41d78617116f38a48e48c6b12a33ea34e42742532105d00510910810732221120b10910b4280023cc3cb3e321152932000520f20d21152c52e52200341900810732127717548f38b5c745a13c2fa2fb1fd34a0db3421ad00432459449100017010c38103717116f45d45003b3590001400371783431f224727b2792753435b94b45845c55bd4b827d14137700306f0a406a17630e00874d7862b300946471f32c00413b08200606c38e38c3825ca5c85be3b63e13d778609f44703d3574c35c627836035a3584cc3c048434317813d45b00035414200546434d4b95bc3803553494c14b55c45b837c7532b31ad09f17207000a27c17517317116f49048649238f06b00000010c41317527917717317116f27527317b48d5914854810031aa4c44ba4c600027558558959338000217849800617a00103723f10a10710942a32332631532134937d4c34c14b95b94b534e27c5cb3c23bf3bd3b53b138f0a31b127f4802b303603b00056875314300135923e00913d13b13f45e56045c35b24935403c00400021310f0074cd3c83ab62838903913d14113b44d4514593d23d134c03824623e03d0a000503c14413a14500023f4ae7bb000008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2040 then sym :: acc else
      let shift := 12 * (sym - 2040)
      let a := (certLeftp5 >>> shift) &&& 4095
      let b := (certRightp5 >>> shift) &&& 4095
      expandp5 steps a (expandp5 steps b acc)

def unpackp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp5 4 (w &&& 4095) (unpackp5 steps (w >>> 12) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4288733184 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp3_false : (fun y : Fin 4 → Bool => permutedp3 (Fin.snoc y false)) = fp4 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp3_true : (fun y : Fin 4 → Bool => permutedp3 (Fin.snoc y true)) = fp5 := by
  funext y
  revert y
  decide +kernel

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 7 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp3 s :=
    Rename.relabel_size permp3 fp3 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp3 (Fin.snoc y b) ≠ permutedp3 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp3 s depp3 nonconstant rotated
  cases b
  · rw [eqp3_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp3_true] at reduced
    have := lowerp5 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446743665165524992 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_false : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y false)) = fp3 := by
  funext y
  revert y
  decide +kernel

theorem lowerp2 (s : ℕ) (h : HasCircuitSize 6 fp2 s) : 8 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 6 fp2 7 :=
    widen h (by omega)
  have rotated : HasCircuitSize 6 permutedp2 7 :=
    Rename.relabel_size permp2 fp2 7 enlarged
  have nonconstant : ∃ y y' : Fin 5 → Bool,
      permutedp2 (Fin.snoc y false) ≠ permutedp2 (Fin.snoc y' false) :=
    ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 false 6
    depp2 nonconstant rotated
  rw [eqp2_false] at reduced
  have := lowerp3 6 reduced
  omega

def fp7 (x : Fin 5 → Bool) : Bool := (4294495424 : ℕ).testBit (tableIndex x)

def permp7 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp7 (x : Fin 5 → Bool) : Bool := fp7 (x ∘ permp7)

theorem depp7 : ∃ x : Fin 5 → Bool,
    permutedp7 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp7 x :=
  ⟨wordInput 2, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_false : (fun y : Fin 4 → Bool => permutedp7 (Fin.snoc y false)) = fp5 := by
  funext y
  revert y
  decide +kernel

theorem lowerp7 (s : ℕ) (h : HasCircuitSize 5 fp7 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp7 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp7 5 :=
    Rename.relabel_size permp7 fp7 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp7 (Fin.snoc y false) ≠ permutedp7 (Fin.snoc y' false) :=
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp7 false 4
    depp7 nonconstant rotated
  rw [eqp7_false] at reduced
  have := lowerp5 4 reduced
  omega

def fp9 (x : Fin 4 → Bool) : Bool := (65192 : ℕ).testBit (tableIndex x)

def rowsp9 : List ℕ := [0, 1, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp9 : ∀ r ∈ rowsp9, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp9] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap9 : List (List ℕ) := enc2 4 4 (rowFun 4 fp9) rowsp9

def packedp9 : List ℕ := [
  0x119c55118e862861ac986024119485a34e34934285f5557192ed44703e85e85d0373260392f3ac914347214146e13f46b13d46955f1af54c18585a3578598584d72b12253420e48570005b23aa1ad0a571717cac817b20d17a20b179000212855,
  0x1acb59c57e56927e23e21114371d00587187014105686f86e86d450306aca30203d71a24319500055486b85986a03a14271b86904113d03f13f4c713b4c586486886786603d71a86504013d4c613b4c586403c86330e0372f9143474141470556,
  0x173371d23f472acb59c57e56927e21114372486908013f07f13d07e13b07d00086687d87c00e10900d10700c41229187b87a30e0428643431cb87927b21a32c1c127921827721727521627321510d4620094da03cacd861acc51714f875874873,
  0x186130f28d85888c85a88251636135735286b34985900600400873600586fad0889888887457315acf317886885ace2a831819703d33f24671987d883ac985885a88236135735286b3498598811427345c016e8805c21715c185a27c87f87e143,
  0x1ad288986e86d89400089334c34486603973d00b2b54492b34b42b14b32af4b28922ac2aa2a82a60a489189002f10b02c10902b4262cb4242c2ad12bd32012432212f88e0005274c34c14be88d8811ab73bacd03d2ed875874447042873142734,
  0x188289789385923e86688d8968812477403154560648a18a0ad089f45a89e86331700035789d86689689c89002f10b02c10902b4262cb4242c289b3201ac89a55c31dacf73d34d71b89989800052089789385924723e86688d89600373e005871,
  0x11a710c1a510b1a30e9acb4cd4c34c14be4ba4b04ae2118a8008743005889871ad389486e8a6aca31d8a32477408a589c03d33f87d00088236189789385986a88d03a8811427421ae2480092431aa2411a90008a423e8a373ead12bd8a289c000,
  0x187c03b10903a10703900010e8b452113e8b352013b51f8b22461448b110d74788f2cf87a32307430e04245b32d86403cacd875874873142742858ad53601478ae8ad8ac8ab1ac0071ab73b861ad4acc1a911810d46252a1728a952115e51714f,
  0x15282c73201248c58c48c3ad63c14ba10f31a2b300042441f41c3bd8c121220c20a1ab8c000575014e20e8bf14f21315020d14d20b14c0008be8bd48f8bc8bb8ba27b8b94be8b88b77522b01ac8b62dfad12e00072e30005354310088b503c10c,
  0x18de8b75888c98e731827d0707558e60cc8e517709aadf8e2b8f7518de8d7adc8d503b8dcb8ead785f8d975235748109a5851dc8d83497198d78838d6ada8d4b8d8d08cf85b8cead88cb8ca0008c98c8ad785f17814206d7512ac52115eac816c,
  0x17598df3708fb48a0b44810990008fa8f98f844217a0068ec8f38f7ae28eb1774cf8f40008ea27a2782741720717570068f31778f28f18f0ae18ed7558d78ec8eb0008c98e78ea31830e27d5887568e90a38d4b8d4843608cead88e8ae006b35c,
  0x171b8d58d08cf85b8cb8ca0005548fd8c727d23e14206d75c04286403c4768fc71f44d86830e24714375b00987523f4728748731427598618fc8b2b8ead710907024675a86946e13f46b13d46923e75285c8fc13b4f48b2b8ead7246109070142,
  0x138f90531427e27c06b75f0029048fb9038eb4860aa90247b0868b79013769008e60cc8e517709a8e2b8f75c23f19389914375b24675a8f88de0717572751e027b1e38ff8fe5887568d78ec8eb8b2b8e8ea32031831430e27d10917275d43c144,
  0x191f91e91d91c91b91a292aea917b908b234230e2b31ab91310976100691217748b27a9111ea910ad9ae88cbad8ae78e88f8ae6ae58c98c827c17206a07076000a8bb8ba90c8d7ae471f90b2a490a16f0cc27b1daae317709aadf8e2907906000,
  0x194500032731588d1080037640068f39448f7171ae18ed76006b75f27d75d9009439424b50f8941940aec93d93c93b93a939938aeb9359349334bb93293193092f92e3e292d92c3192a792b92aad17503c2929928927926925924923922921920,
  0x123f1bd2471c200032d248568768acd23f47287387486187585a03c94904713e8b304613b05a45230a1410484482efacf33a87dada00036034f3458961427662a394093f94894720f45e20d45d4190188b231500800510b76587c01894641829e,
  0x110d74714347321391a95b43395aba5af0aef14146f13f46c5631b755619baeeae0240009aedada85b8688a423e94a10e91324276b94d0f71a70f61ab1031a51001a312b94c8c34c23d90003bf94b3181b094a09f76a1c02440092431bf2411be,
  0x18b62b125135431faf692c1aa94d1181a710c1a510b9371a30e9936af5962af45b392f92e76a3212c33442f235b33334e30eaca4e489892aad14e352916b95f20c8bf4ea20f4e645806895e95d10687c5091094f495c44804513a8b346a03d71a,
  0x132aaca32600055e45a8963577734428d617a0068d58f385b9448f7965ae286830e47b77000696a8d4b8d48e3848ce487969af73800009668fd32287f8f959276e0068f38f7965ae21774cf47a8ed8df34d06b38927b1fe5801d4597212590201,
  0x100031e31a31010e97000e10a96f00f10f01010900d10700c00096e1181a80071a710c1a510b1a30e94bf96d96c96b92e7760003bf3ba3b694b3ac1b094a8c01aa77712b1a20071a51001a90f71a70f64c23d9af80003bf94b1b094a1aa09f776,
  0x1949afa85a8a424013c13a03c23e77c50086223f4698618fc8b28a424021114210913d77b0cc16e97d08b1770d090a8e28f897c90300038f8fa37634332617a17206e06c47a77a45f97b10c00494897a109021979978af9976975974973972971,
  0x196298a98995ab02b01988987986b00b92afe918afdafc917426030915afb98298104414486904113f04013d03f13b03e98097f86946e13f46b23e77c13d77b2451b22411b013b4f494985c8fc2471b48b232321110903c97e46d13e869470862,
  0x124718224518124117f54a2ebaca2e699199097f97eb064dc07049190c9448f7171ae177a06d34457e1cb8b62b12251ad0e53427619009439424b50f83222cd94152a17294093b93f93493e92c93d92ab0593688c91994f98eb0493998cb03963,
  0x18bf46220d46010c87c03120b16f10702f4262cb20f17152a2ccb078b2108008003995075144005ad00008b113c9944c713e9934c500024286a8b113c03d78b76eae05932098de8b79668fd3563220709922ebaca2e600054a446896343781009,
  0x12b4b0493998cb03b0fb0eb0db02ba6b09b0810b45d8fcacc98198452216195fafb27c1ab99a20d79300a8bc99990c99899737d7608d4910b8dae88ce8cbad8ae78e8ae6ae53868fd31527c07006a792462ac846120d46020b45f9488b2008996,
  0x1175484173481affae4acc98198458a1e9afb98206b27579448d27400a90c9ad8fe9ac2772059ab9aa9a91770d090a9a89a79a69a58e206a7923142a041801651c157af693c9a492c9359a392a92d9a295d8989959a13879a099f99e99d99c99b,
  0x19abb26992b97b9688cb22b21ba7b1db0fb1cb1baf3b1ab19b18b17b16ae6ae4accb15275794afb3561ab99a06b7959b80c39a49b79a38d29a248736699593888cb14b04b13b12b11b0fb103be9b59279b49239b39b29b19b09af9ae48d177488,
  0x19428d34b50f88cd315792b2b795992b97b9688cb14b04b13b12b11b2ab29b0eb98af1b0bb93b28ae4accb1596eb2735679613a4c63e73277645cb27e3140f838f3889bc9bb9ba9b937d35317948f1754865851d927800a96a9aa9a99ac277205,
  0x101821115920f15892c9a441829e51c29f3277649a33140f89a29bc9959bab9688cb22b21ba7b1db0fb1cb1bba5b0bb93b92afdaccb1596eb279be0068d38d49981710978d18cd8ce99747d96888c8c937c37831527687f8f906a79723c37d760,
  0x19b98de27c9c079496a9a99ac9abb26b9788cb22b21ba7af5b10b0db02ba6b09b08ae3adfafdacc907906b159be96eb279bf0069ad90a96a9aa9a99a88e29a506a79727720559220a8de27c793356796b2c92d89895f20c00895e93b9a193410b,
  0x1768315764b05aeb88c8b5996b1447b77098dba7b1db0fb1cb2fb98ba6b09ae0b2e8d6afa948acc8d598485b981b2d86898232779a85645e9479c294621115e20d15c9455202a832613a8c54c63e74b83ba5cb27e5bd24738f38838135b9bb9c1,
  0x179c19724671988314372459d21b3617368ff9c5b2c92d4850a389852115e3481dc9c448109a8a98588d88d28d08d19c38cf93f3567828de57f3448cd8cb8ccae720f45e20d45d9479a427c7608e88f89009c29a39bf9be9469a2903945995568,
  0x110e91355479e77f8649c903c8633170372f955a1a455118f24476b24319555571985b85a89334285f94a10e91334979d0058899c8ad089445e33345a7739c703d2ed03732f97f55f1b35631ba14375b0009c635234232632231a30e86a03a247,
  0x17828de8cd8cb8ccae727c7608e88f89009bf9be90347b770b9788c970b13981af692c32779a93693793893ab22b04b12b03af5962af4b2fb0db02ba6b92afa948acc8d598485bafb98234279f4c903c76714271b23f193ac985a86b3449ca94a,
  0x1b277a577f8649c903c86c32603930e55f1b155619c86286024119455479e8ff9c5b2c92d4850a389895f20c85615895e10687c01841829e21115951c29f9cd4803575851dc34979d24779c9cc9cb4930d08581ad1328d88d28d08d19c38cf356,
  0x118024117f23f17e54a78197fb064dc90c94498c1758f18f0ae18ed7a534279f93694f89198bb2f953b18b17b16b08afe8fc9840009827a61cb57f34427c7608e89bf9009be93693793893a94f891b03b31b2f958b30b0bb93b28ae434279f984,
  0x19d21750d848135a48536349939900039538990536131517a0717ab3399d103b33d03933b00056946503c3607aa1468b50094dd9d09cf950b32b2e8fcb079849bd0a57a91842489ce18124318024117f23f17e00024654b7a71822469ce181243,
  0x17b20029de9dd48f0c347c08d9dc3788f99db75087b9199da0092e58c532c1458c39d99d8b33af2aefb328b49188fcb07afc0a57a90a17a6b909bd1097ae0119a197110b765ace76410d9d69d529b8b23273153109d47ad0dc90c9981710979d3,
  0x1ae894954b7a7b344bf9ec27a9ebb389e99e89df03c7b400a8b827d4918bb8bc8b727a2782720701797b3005ad3b3723f1858a555b31787188986e54d2f38949e7b368799e627547f8b89e5b35ae89499e4b344bf38927a2469e29e19e09df171,
  0x18cc85a4bf38b9f59f427a9eb1749e99f39df06d7b671f46533f9c900036124614403d7b5005ad3b378a587188985889c86e8949f29e7b368799089f19e59c42754819f09ef902b3a7b29439edad63cab39aef343781aeeae61797b397f8d6ad4,
  0x187188989c86e8949f29e7b3658f36f87958134b48a0b69fa9f98d88e58fe9aa9ab9e69a89a7b26590377b3e7b654b7a7b3dad63a6b0caefb3c94fb09ae097f8d6ad494985a9f738fb3b9f63119eb1789e99f39df27a7b77b41770928d18ca90d,
  0x148f27b8b97b803d7b50717ab36033b8d7b3585a5699f7395b999f63159fb9e29130397b90068e59aa9a89a5b3e34d5801d217748b27a7b7b3dad63a6b0caefb3c94fb9285a9f738fb3b9f63119eb9e99f39df1787b8005ad3b378583437818a5,
  0x178c8a088789f9f29e787990827b1d290e90f9f19e59c48ca90d8e88fb9f09ef902a009fdb3cae6ae5b999f42482461781708b10700371767c047124400924347024146f23f46e86185a24603c9ff481b3a47f8d78b717887e9fe9fd7b38ba279,
  0x13432e627b1d290e8d490f8d18b897f1777c18ca8ce90d8cc8b7b999f42482468b107003706d7c286905688b9c8a05888887a048ff9f29cc9a79a659638997c85c8799dd8fcb40a03a029fa2774892734879f9a018b79fc3819f48d90371777c1,
  0x1b42a068c89fb0380707c400a27d4918bb27b8b98e97c18fe9ab9e6a09a089a79a6590377a07b3e7c2b3c8b8ae09d18d6afe9ff94985ab42a068c89fb07003803c7c3b419c8a0589fa049e79cc8799e69cb9e59bb9e41707c09fd1797b3ada85b,
  0x14dc178a0c0d81710973617ab8d79d29989d3b3549939948536348135a85a569395a0b8c83150717c504814086506313d06213b0614482f645631ab368ca58fa0a96739259d21b8b62b12871ad14736133f87d8dd9c9b3503c7c385a5d14cd395,
  0x19e79c39f28799ab9e690f9f19e590d8e88fbb409f09ef9028b755bb3b27a2741448d98961737c97b90387c40717c539428994f8d685a5d15694cd9f7b999f63153119e29132467c74918798ba8bb8bc27948f8b89998b7070a0d71f4657aab06,
  0x1a08a07b3e34d5801d29dbae091217748b8b79ec9f4174070a0f0058718a786f4492f189f888acf2f3b438ff87990e9e690f9c58ca9e558fa0a96735b9e4485a0e8807c99fdb3c8b8ae0a0d8b755b54d9eca068c827a1448b10708961767ca73f,
  0x145b32d14278b13d4c61414c803c7cd9e72431a32411a223f1a19c39f258f36f87948a0b63220c79fa8d8ae6a089ab8e3ae3b35590377a07b2690690785a55b39538fb3b32d31f27a2441789ea06b7ce73fad494985a55b35789d03c7cd006a09,
  0x19d8b46b45b44af1951b16ae0aedad48b475391ba139d595ba127ae0a57a90a17a6000a113369cc9cb9bb9b99aa48e38459320935732d45e07b45a07427c73314278b13d4c61414c88d7b3585a9fc32732324424224023ea109ea06d03d7cf074,
  0x11759db179a187c552a2d052e2d99375b53a54b00ee56876895e95d42702f41f02010687c765ace7903107ad9960092e532c14532613a32212f8c53140f893ba17b489a439428994f891b18b175d03ec9d9a16b47a144c23d99f8af89ed5c63da,
  0x142302600032231f8811097d386c3010393168ff9c39c527c5a3485a0e8807c94560644510561407cab067cf9fd17709290d47daf77ce860990b4988655419855e1b4a1a55719e2467c731b2b5a0f8f893aa194be73b5231638858a9ac817120d,
  0x131f3103227d802910e87c02710902610702500010ca1e02f10696f01410901210fa1d90b29b4262d210b01341429c0003223100097d645e20e00820d45d94721117252b2cf9c2976b079719968b23223143101080080057d42ceace2b9426030,
  0x106d4af7e173c2a74ae2a94af2ab4b02ad4b18920a4a217d9ba55be253952aefaee8b738334f0a41ae7dc3c04ba1119d81ac7770a13c2b4a5bf3bf3ba3b694b3ac34f8a80a20a47d97653147d410aa1f7d3976971ace2b9a1e996acc0097d68b2,
  0x189238ba2a777ba5952aefa21a118921aca29005889ad287189486d86e000352a28866a27005a26a05ad3a25a0489f00035b355349866a24232a235b53a55801d44b00f00003acb4b09f06d3457e334457e1cb9365b339c3420e40003aab4b09f,
  0x1a3744d04fb2d85aa36a350371417ef0c78d89a51715a306a7609db8f8a0d9928d7adc85a38b8c98c83563221721410707ee76636114834e1103440ef9498aa9d0b4f03d4dea329cfb30a2ab16000a31a301344c33e1ba8857959953b4ca29a11,
  0x11448b113c1090373497f1b9b876b54b56a3a8f4a39b2d9dc8ea87f17417216e0717f0b9bb548d88f38f5b538f4a390707ee3231b400795b44e55f32745a072900943b05aeb942b2ab5294fa38b02af1b51b503432e6a30aff97f3492f88d6949,
  0x131b0ad31109231f0b6ad88ceb2b3805932093227821417ef9d1b5ab05b59aeb964b2ab29b5294f958b1ab19879a21b502774899faa02a03273487b58b40b57948acca40a01afba36144a3f9f31777f24f485d24719013f04e5502f9a258b2314,
  0x10717f01417ef9d1b5ab5fad5936964b0fb1098994f3c29299289279b4923b5ea4ab9cb5cb5ba42a3617817216e866a351747f323ca419425851dca383497f113d07045b32748109a94197e940aec93daea91510879088c98d30f08947b343970,
  0x11097f48b232731e3193153103217f516c5282c720e00897897387b9190092c0a1e10d0239da948876918b908b232131e3193101097f4b419c8a0589fa048aca4d4c03d54c63e75c52685cb27e38937638f38897c9049bb9e44860a91708e97f2,
  0x1b3e37024318e27548448a0b424518fa2613f04e5502f9a25a509bc9ba9d137d758a27b638abad5b62b29b6195ab60b91b51b50277485279486273483a30b09adcafe071387a4048e0c64850a2000a36866a351757f602da4f4252caa4e0087ad,
  0x11757f6000a36866a350707f7377a17a59a5835531d5911fe55d1ac3217f531819731419031118a246a5719454d2f132621031f1f6a56a5527d21259638938ea54a5313c88335b32ea5295c44804585d86f888a514b83ba5bd24758f36f38135b,
  0x1413a5ea5d3aa38ba5c87f16e0710a17f9b9b876b54b568f39658f5a3a8f4a390707f71757f63571328af93698a5b392f92e3d994f959b51b67b66affb64b2d9dcb65a5a0029de9049f04860aa1727f39dbb23b3194fb30a21950a0da30b28b64,
  0x15b222737634748009647b08416e7fa1790caa39a5f3bd94b3aa38b357a5c17a8c0a602893953994980da8b5b2eb07a3cb569d24853635d03ecb3dad67f9b53a39a5f3bd94b3aa38ba5c87f8c007116e7fab9b876b54b569658f4b53936a39989,
  0x1a63ad63a7a6237c355378af79b80c3a0da60b6bb46b60b9fba9b57b6848009647c08d47b0849dcb65a617dca21b583823688d658a1ef85a47a9ec37d8c727d06d34f7fd5a21408b356913f585753a4217816f86613a27c7fc35a9439edad639e,
  0x114793b9a4a179438b09d9a165c63daa149eda639cfb0db60af1950a0d94eae0ad28d686d87da32a6200034eb4b866a650393797ff25ea19386371a6458e1f83527e734f7fd8af4af7e127c7fc87186eb6ca4da178aca51a508b0a15a148c4af8,
  0x11f89c78f8a24a0d93a93ba4da17b72b71a19a16a15a148c4b70b6ba64b46b60b6ab51b67b66b92b6fb6e9dc8c827dba03538008e9091a0990a47c349a078e2b3e3718f831118a93aa37a198a1a61a6458e1f887103d33f3527e754d2f386e360,
  0x1a178acb74b73a144c0a76a75a74a73a72a71929a70925924923b5ea6f921b9cb5ca6ea6da43a6ca6ba6aa6934e866a6627d8012f3a1aa378a187186e8cf58134b9f93107f531f0b648b36f3260d08e2a689cd3200beb568e58e3a07b8f37158e,
  0x100a9faa038d89ab8e5ae3adfae6a0d9a69a8907906000a31381a7b9fea7a7f531109247d34b3200be5801d4a689cd8d88e5adfa07b8f7e3b753261ba8a2a79878a78a5295c85d8a588989c3447e78943538003797ffad2b4986da77b6ca0da4d,
  0x132131ea7d02da4f4252caa4e0088041097f49703181e33201fe3117cca558fe9e690e9e59c58b88778ca9e49c18b771e9ec8e732331e31a27c2741749e817180579088c8768b232310800400880400a8b82774899faa02a038b727c272070a7c,
  0x17cca559099c49029e69e59efb3a8058779fd979a7c97490e8a289ba798ca8788e88a5a0da7a89c55e773a6094fb78b77b01b9ea52a30b09ae099485d8d6afe889b49a40b6e894000a7fa0b8c835527c174b76a7e35280702d4252caa4fa4e000,
  0x12729eab760709e088110980a00a9e627b1e39e59c59e4485a0e8808089fda7ca0dae692b3192a78b742441ca0b27c2782729ea9e800380900a27b1fe9e69e58b89ef8b738932027c2782742729e81738082c291688c108804970a7d3201fe311,
  0x186d34f7dc38236858a1ed27a4bd13d50a9ff24719f31a2b341e0229c22af4ac996877b69979b58976007292b3594997130f291a11b2db345564bf9ec310b381080709e09df00580b4f485d9ff24719f31a2b3ace809b64979b90a80a0b27c278,
  0x13201fe3262109e59cb9bb9e427d8019439edad29d886d0a13ca34f7dc94fb39a21ba1acc382367b35ae831f1f6a569494860a9b345564bf9fca0b31027bb389e8a7e17180e006a09a0848c37b5911fca0d8d78b7389b389e827780d50985d870,
  0x13117cca56a559fd27780d90fa7c90d90e93aa19a643528078ca9c78e8a24a7aa0da4d93b8aca17b74b73a168c4a149f8b7ab78b79b44b01b69ba1ae6adcb6fa614c2a81a7fa7b174ba037880f00494610b02c9454242c2ad180b10980a996a7d,
  0x15a48a187186e9c78b0a00a24a63a83a0db7ba50a62a60b47b7ab78b79b9fb69ba1b08b6fa61a5a37880f000a7fa7b170ba017481148927600a9faa022734878b8a038b727c070a8380ba8210980aa7d3222079f13208089f0b3a80e31f1f6876,
  0x1a7bba017481345997b9a1978ba2973b7ca82996b07b758a2a7989b87855e773a5299485d889ad2b4989486da779c78a5a2489cb7ba508aeb4794ca89b79b39a88950a877bba86a45a6ea6da43a85a4134e2b327c1ad86610809f9e8a84175812,
  0x1a89b79b39a88950a877bba86a45a6ea6da43a85a4134e2b327c1ad175144a919e8a848142f24480458b0a6313a8695a3a6237880f170811b6c179a90a8fa8ea8da8ca8ba8aa74a73a72a71929a70925924923b5ea6f921b9c91db5ba6ca81a7f,
  0x1a88a871748138e8a7ab49ad227d801a7786db6cb7bb74b73b7db7ab78b79b44b01ba9aedb6fa614c2a81a69866a6634e8158842d498e9179151088129743261baa79878a78a5295c85d889b49ad2894a7786d9c78a5a2489cb7ba508aeb4794c,
  0x110803c9df13c8181b7a7895c24000924719e55630f45305a00035ba9324824486703913b81701d10aa1f01741d2af4192a610d02310702041e2b700031a31931510ea9219f31a2b741f023a4fa4e0088148a2878a5285d8898a589489c8aea89,
  0x1069451a97818b6cb7ba51a50b47af8b79b6ab16996b07b57974a56753a8555a357a933152b327ba968b109f9e09d481945997b9a1978ba2973b7ca828a289b246a5746c13e99381799199055e7738a5994afe996b07a408b255a35ba95a948b1,
  0x127d1ef9108cb8e89c706b35ba2489cb7bb748aeb47b70a8995ab60b6aa88950a8794eb40b57a324850a2000901a952b3a96a919f317581a45997b9a1978ba297341fa99a988847643261baa788a224674186055c32155430623f46945f077459,
  0x197998e861974426030b7e85a35b35534f24414210903c9df31a81d1ac24674100032024423e55d81c00514506ead30008b113a45981b00098e9daae9108819a923141da3181e38899c49c5894acc31b1eda5627a8bd486277485273483481099,
  0x158b3669a80a13c197c9d795790494f4ba111aef3837dc1afa4b7eb94eae0a30a0d000a3190534f07048781f0ad8d8b7f00031b87f9ea48681e30f55719e45305da37140a9ba9a81c13b81799099197e3222cd52a172aec92b93d91891994888c,
  0x14980daa03a0d8b5996a60a923220c78ada689ad9a5b6e9a8360147a4d9a48acb480a53b49d9a155c63dab7d9ed94cb46b45b44b01aefb2eaffb078d6ad4a0185aa93315b4b177a9106ba7e2478200a89b7a09a07a17a83a1427d1ef9ad8e59d8,
  0x14eb24281713a81bb378b235b355a9324885f2118b110703924482246b13e8b346913b468a408b235ba95a948b110803c9df23f8213c9a883867cea6435273f8868858a993f95e9a1ba2b7ca8210981da17a1493ba1639439359c21c860554198,
  0x18c32b2a73a72a71929a70925a9eb5ea6f921b9cb5cb5ba6ca6ba6aa69b65a9d04ea9c86f45030644c2fd13b4ec55519655118f24482223f82193f95e9a19c7ba2afeb7cb079ffa40a24996a828b235b89734f34d34932331a315246b659d4823,
  0x1aea94888c97998e97491500031a24624514213d03700810982500098e9daae9108823247820a929cda689063220c79a89a5b3e36858a1efa9f8d88d2877b7531b81e17581a3837dc8d348781fb6c34e815a4da158ac8c4b3da5094ca0da51a60,
  0x182538ea54a5313c35b32e93cb96935a17933b31aa3a5994f2af4acb79ba3244009aa2a58a21b5099687710b50a24146a45f077aa135531ca0db9d9d1979aa045981baedad4974ad09ffa1185a45ba6931a867a3f9f3038008246826502aec93d,
  0x1ad0991b82b81858a278abb80937ad5a608b5963b1d961b10b6bbaab2eaa5b69952aefb07b9d979b5797487da40a9d4c2a81a69a94a5b9d482738d5972124930d092a95db2b9b80c727caa44bd9ac59276e323804ad12983117c3414011106a1f,
  0x1517a5da6931a866a8482896735c9ddaa69f927caa47cab2caa3aa2451a9786906b45931e35573f886885a0fa17a594c17438a955c1ad3202c593f9774cc1483607aaa1a31029842402a95e93e9725681c24140119a199697a975a8289b246826,
  0x175daf69414c713c94035b32f93f5631ba93e92a92b380aa9aa8aa771b8993192a793d30f28d88c98eaea91791695a246826ae9108827991b82b81858a27900a0db5fb80b839368afa60b0fb1daf4b2fb6bbaaaa5ba9948b57979a9da40b6e974,
  0x1ad5a60b0fb1d961b10b6bbaaaa5ba9b57a9d753a6ca81a69b6531a82b50aaa085cad09ffacb45b14210b03c24682a9b80c797c9dd9f91764bd3107d89ac59276e2471b3a118b255f38b8c99f62ae87f1428f932282976006b35b9c19b9a8327d,
  0x106b45931e380aa9aa8aa771ba17a59a5835573f55c1ada1a8998863202c931029c31981624682a42502c4150133142a541901810aa1f0304272d332282931e2c0a1e10d02310702041e2b72af4ac008828877b75b82b81858a27a0db5fb80937,
  0x1aa3aa2aa1aa0a26a253481dc8799ab27b1ed910ae39a658b36690797c90448681e8b831a82b88bb84b81b5ab5f93a8b0964b0f933960aa5a9da0da6094fb78b60b91b51b67b66b92b6fb6e9dcb6537d82c09247daf735caa627caa47caa0f141,
  0x1aa3a59aa2a58aa135531caa045981ba26ad0a25b82b85a50b63b5f937ad59bcb62b0f961b100a092e3ad861a618ada5a9ba37d82c94fbaab69ba1b08b6faaba5baaa79227d1dd5853568e8ae58c937c37834931507006a82e24738135c935aa6,
  0x18e59a79a8b2c94fb8698b4af0e409f3b535531c3432e6b0630813b053b77953aef85caa3affa32aa28b745e4584504461ada1006b0378308108d827d1e59ad8e5a099a79a8a0706a82e3141902469ce18f24146a9915502f9858a0da60b2ca17,
  0x13f43aa3a06233f50a244430e2926253f67ba7ec0064323422ec6273f71ad45571e44a03a43838a38537634675244b06e43e78644217a0068f7965ae261d40562b4046213ff61f3fe61b3f9000a10aac376a179efa59a009ada5816f7fc27d1e5,
  0x1ab3960aa50a57175b3226903aadab2377340b98b9faacaef912affab1ab08d6b88753a4227b176b872b383583045f077451a9786906b85ca32aad37734094eaac97fad08b745ba10aae0374588340e6ba8857953b4ca29a11892376aad3f8628,
  0x183776636114834e1103440ef9d0b4f0a47de1ae4bf2b3835aad3773409cfb30aac9509127bbab4b5ba4227bb871768368e67fc8e527d1dc9a89008f8907b48935942aa3a38aa23492f845105644d04f140a9b834b84b85b63b5f8ad8b0b62b0f,
  0x1aa1aa09ff2471b33230c848f38188b89a59220aa9f0714cf88ab8ab5a8ab8ad8b0af5ab3960aa5b8994f959ba3a21aefb32b88a3227b8370001ad177b870a483839339539959c21a4980da8b5a3c07048b176836b2eb07a5678791ca42b8727b,
  0x1aac17783817983a27b8379388ad9368af962ab3b2faa5b892b2ab6ab58399cfb98b9faefaffab08d6b88753a85b871ad83b08a47a8ed7c68b78ea27a17983a76636114834e1103440ef9d0b4fa5f3b63ac1ad1428960a583935caa6b2caa3aa2,
  0x1486364a0d38611d3780f1382112ab7ba847a3404be3ceb4f857376833a291ad83b958b30af0b16b64a11b2daaba5b06b83c7fc9b78e527d1dc9a89008f8907b48935942aa3a38aa23492f845105644d04f140a9b834b84b85b63b59b62b29903,
  0x1997aba4993948e8ab938110839514aab7ba81ad839ab84b93bd9d0857a11a5f3bd3b694b3ac3aa38a1b087f14206e06a8960a583d96f02897697a1090214232c141529d41f2b8008b9b877b8ba0131e0b531009131a0ac17683248a36d47c349,
  0x11788404db008b9ba3d8f487607083ea01413a5ea5dabc37635706a17783f38359220a8e8ab0a9f000abc35717706a07083e01810a96f01e10901c97641529d3107d64182a541c2ae3230c831509b31991374ab2eb0732d0dab56b539d39d2abb,
  0x18961ae84222737683a9899998af98aaa50a58399cfb30b8cb168b72b317914209e8961ad8410aaa008d1ad8b53abb8e8903aac17783f9388ad937962ab3961936989aa5b892b2ab6a4b7eb0a583d9cfb45b91af0aefaffab0000abc14206a896,
  0x1b4aabd3a00a24449536283f47ba7ec6273f738a38537634661d40562b4046213ff61f3fe61b3f90006246221ac06f845ab54df1ae8420707c6178840b8894eb6406b83c000a5b144843007b9a857a291ad841b8995994faf0b16b4aabc179142,
  0x1abdb2d8688492ed97f03c84385cabd8681428480069d29d3b53aba997abb8e8ab7381108ab9ba8abeab84b93bd85706b340956b01a29376833b4caff8ec06f8456233f530e2926253f60064323422ec1ad455aac17945117744f71e44a03a438,
  0x11474ae0e51ac7eb36184b3428499cf3ab922921920ab491cac1ac571f46533f03c84314384a145ac4ac136184b0828b5534ac3ac2a13a1d44d0094da46533f03c767753ac136114384a884ac0abf75b2464c98760094da71f44d03c767142848,
  0x147c34900038738337917710e00906b84fb9ba3d17683247a340b3e84d8b5a0dadcabd413a5ea5d53543139438037c37707000600884e0da4993948d89d29d3b53aba997abbabeac517b91d91cac139438037c32d17806d84d92e3eb0a139d4cd,
  0x137ab2b84f38912938611d3821123780f1a9fab7ab9a2f1ad4deb9aabeab84c13d84be3ceb4f857ac59d7b02af1af0b16adcabda1198010e03d00917785000497a10902110d02897641f2b84232c141529d31a0ac31e0b531009148636448a36d,
  0x1108ab9376833a2f1ad4deb9aab84b93bd9d0857ac59cf956b01b4cb32abdb4a03d8520069d29d3b53aba997abbb2b340aaca0dabeac517bb5c91cac138037c37707017685104fac644c2ff88a4583233491dd45a32c35520158535635783e591,
  0x176714284303d852145ac4ac18548501434da00884e534ac3ac2a139d595bac785139514aab7381
]

def certLeftp9 : ℕ := 0xb9fb9db9ab95b93b91b02b0caf9b58b6db19aefae0b5db55b4db3fb02b24b23b1eb0bb00adcaf1ae9addadbad9951a3d9d1ab1aaaaafa21a278878b089a8f893a8d29159f89728ac94f9d79cf956a67974a50a1593ca6094ca40a61a66a248ad955a2aa5a951a30a5ba408ae96494f9588aba4ba47a45a438ae8b094e8aa8d8a3ea3ca3a989a21950a33a2da2b950a22a20a1b9438c495a9d79568cf9ec8a78dd9058df9f89db8fa9ee9559ea8a39c385c9e39d78d696195498a8b48be9359679629608dd99a9a69a399593794f98d88e9b698b93396195a95595398798594e98197093998c96498a96398a9599549869888b88d687798f9388919339579539508d78aa94898498385c97794c96793496396095895695495295094e86193e93691891490e8ca8d78b78fc9088f58ee8dd8e38e18df8d68c88d58d18cc8c68c28af8aa8a089588f88a86388487887687286c85b85617681b84c75343021300000530e7ed84638a38235e0fd3b44df1af0a57873de3da27338503c06b83383214482f5bc4b934d1e50031761053010540058103ab82400545855d52300413c14434f14431a81609f35a3543480714c64c04b43c925e75806f00000881080400055638b03980680327c80219f33330e5bc4b42b23563c83c23b40a324903b4c216f00037d0a313c03c07011c3a52327fe7fb3c95170001ad03c7f83d512624145000a5ca4c74681050fa7d72c013c1af1ac6280a57bb17b06f78703b7530003574390a12910884db0c60c43870fa7bf35603c3c53aa45538b7ed0070e10e00df0de7ec7eb3447e704f2f87e534d1ad7de0001097d771f19c19b18a3c90712683e33e23d110f1097d01767cc1707c617538106c0bc0bb37638107632e48b48a44f0067bf0707be38b2464880923b64b131f38631103c2093840c50bc1713ad3891ae16e0a406d2001fc37b0bb58010e07003c00837f34c38b7af2a73eb00341c10f0071080960a10013f342f24509a21238d2464c90770013573603571f80040a02757997981ab3b10cd23c00648f0060ee3bb3ad2a72a92ab2ad6281790a22072030c50c335b35c38037f2733de12f00438337900210d2b200507049009b35579179078c13b7821b11af03d2b32930e33a139d39e4a54a44a34a64530000a178014277f77d1790020080224321681610112b32b62bd2b429877910d7784bb4b10a00c747d06c06b3860863ca3c13c23a73a615c45903407671f42a42341641140a4033fd3f84484474314bf44c1a93ac3b11ac76743745c0342d408823c3b129f1590081622b224727e25e10f2532322273ba3e73cb5bf5b55b30a009f10313a2c22d43bc3bb3b73b43b03ad3ab0a36287bb27f17b78775321300745b45a03502b02101c0084902771e91f41cd3710060070cd1d91d835335237d36734709837d75e1e51e237844a35237d06e75808708508434708a17517317116f47a07043e34634217700237816f0a009909838848006a06d49144100038638107000644244b4380b40aa0a908d1ef1d437036734c36834d38237834227d1033d03b50a13b50a221174e27948e48d48c17844378674b74a74913d71e1400f00e511c13112611143b1681ae06a3211a42447411a600506931c03635273f1b33261972a835503a05b31634e7ba73c10700511a10c00007106f0643013251a62bd00371b52000617317817471f10b00028d00a00943643547347547471e04505c0542f230d03734d14414134223e14213f2ed03900943d19623e00100543c2ec7523427183a120f709
def certRightp9 : ℕ := 0xba4b9ea2fb20b94af3b33b0297aaef866b6ab69b58a49000b4e9fc959b2593ab1fb0cb0aaffaf2916ade8db8d3953876887ab28aa866aa59d188a9378879d18ae8d39168c4975a4d94c95a8ad9d786697993ca608aca509f88aaa5aa679c794f956a21a40a2a9501448d693a93398a9d7938a4ca48a46a44a278aba308d6a0187aa3da3b961953a2aa34a2ea2c9522b31aba1c93ca159cf9599589e738f0058b89f506a93c8f89ec1729581768a68cf8d685a9cf94e96295798985596e93c06c93396394e9bd9a59a49a293899697089193998c96496098a95795498698895098494f88e9b698b96096296195a95695398794e8d794814393a98d98b95895598594e8618fc87641386193e8c396893b96496195995795595395194f8d693f93791991590f90d8b88dd8d69098f68ef8d78e44848e08dd8da85c8d28cd8c709e8b085c8a787000288b03600447687700003885c21044f1400a443c70974984628d29138b75378648f48537d4b50714bf7de44c4c209f5c706f06b1421ac47b00038b2473ba1055890a08104b934d45113c27c40309f13e81b3212b32b40541ad35731a34f0091427c613c1260fa7fb3e23d04bf5c238644c45503c1770047f800055603c00917737d06b31b5625573d03b63ac4bf13142f41c7ec44b43d4397f87fe38b31813e09f09f4be4b15b416f07100077874e2b31424c25c44c100971f27a27e3e723f34c34810c42235a3f87de7ec4317ed44c44244144b43b43937d75314200530e00917517148f4b524638b0a14ba4b07537860a51ae1a91a71a51a31ac0a434e03914144c03737827d1af7d000442343624324154c5c37c63885ca4c65c44374531ab17827b0a017900638937117317148c38613b45e27b27971f17214116e27538f31127547c5bc4bf37838937807035659248f48d0065b838b24617410e07035427759048d58e1ae0a406d03906b06d00016f0034cc09e3bc79143600816f1730364cd3c800931435a59634214313d03835b58858435310a48500a06b37c0004b44935b917037f16e3114234113f84a34a44a54a643117527b27317316f48458859248e38a5c64c310625e2532320007914bf0a127b17748110d32345b00527d24323f76700500930f0a54af5b32ab2a92a72ad71f7781ab10900044755e00606a20a10b71f21120d10741f0075275234150050044133ca3c13a617736734c00238b1734bf4bb5bf5b54b152120b42b45f4353c23be3bb3b73b43b03ad3ab1b10a36282b27bb0074b43b51ae14321320b10742a17737c5b831551d21020f52338038e38731b3833793775bc5ca5c33c13c23a739e0034b94c732132742a41c41641140a4033fd3f844743144c44344244b44a43720d20b42b42541e41d0a417900a27527927358f17843217127927758448038106d07148138217334c27938275306b38607017517517116f47a17908808708608508434778706f37600606c38100617117517349235b35200217906f2ec38f38214217617b78775317517317116f34f34548b48747d58b58138637d34d3143184c04b80033b60a400851700a27727527349027f00027c32c43000500014234534335335635434f03b5261b013f45824524655d31f14013d45832535555b32255e55531935703c13d4573520001af00400031f10e00213f13b14145045a55a31e00055452700800617a17646400400400327c24610f00724124524375213b13f13d44945300134e23e00500024214400544600124224924524603c13a14503b00034423f4ae008534

def expandp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2133 then sym :: acc else
      let shift := 12 * (sym - 2133)
      let a := (certLeftp9 >>> shift) &&& 4095
      let b := (certRightp9 >>> shift) &&& 4095
      expandp9 steps a (expandp9 steps b acc)

def unpackp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp9 4 (w &&& 4095) (unpackp9 steps (w >>> 12) acc)

def certTokensp9 : List ℕ :=
  List.foldr (unpackp9 64) [] packedp9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp9 : ¬ FormulaSat formulap9 :=
  check_sound formulap9 ((List.range formulap9.length).map Nat.succ) certTokensp9 (by decide +kernel)

theorem lowerp9 : ∀ s, HasCircuitSize 4 fp9 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp9 rowsp9 rowBoundp9 unsatp9

def fp8 (x : Fin 5 → Bool) : Bool := (4294635232 : ℕ).testBit (tableIndex x)

def permp8 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp8 (x : Fin 5 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 5 → Bool,
    permutedp8 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp8 x :=
  ⟨wordInput 2, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_false : (fun y : Fin 4 → Bool => permutedp8 (Fin.snoc y false)) = fp9 := by
  funext y
  revert y
  decide +kernel

theorem lowerp8 (s : ℕ) (h : HasCircuitSize 5 fp8 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp8 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp8 5 :=
    Rename.relabel_size permp8 fp8 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp8 (Fin.snoc y false) ≠ permutedp8 (Fin.snoc y' false) :=
    ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp8 false 4
    depp8 nonconstant rotated
  rw [eqp8_false] at reduced
  have := lowerp9 4 reduced
  omega

def fp6 (x : Fin 6 → Bool) : Bool := (18446743699727379456 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y true)) = fp8 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 6 fp6 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp6 s :=
    Rename.relabel_size permp6 fp6 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp6 (Fin.snoc y b) ≠ permutedp6 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp8 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920938220279704567107234562048 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp6 := by
  funext y
  revert y
  decide +kernel

theorem lowerp1 (s : ℕ) (h : HasCircuitSize 7 fp1 s) : 10 ≤ s := by
  have rotated : HasCircuitSize 7 permutedp1 s :=
    Rename.relabel_size permp1 fp1 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 6 → Bool,
      permutedp1 (Fin.snoc y b) ≠ permutedp1 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [14, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_109016__k10

theorem PEqualNP.Outside.V_meta_109016__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938220279704567107234562048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938220279704567107234562048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_109016__k10.upper, PEqualNP.Outside.V_meta_109016__k10.lowerp1⟩
