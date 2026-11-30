import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_105525__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x185fc3d4b985a859aec38faebc3c846ae81ab12584e5be32c2ae2acae72a61ac09e4cd6a984d04184cae644d2a98494522bd00055634f8488470396a400b846ae58438422af448841840ae483f0a583e15783d20f15620d15520b15400021283c,
  0x18722cb0392b314340a14140655d17e554169871af886eaf734c342246af62406ad46d2b11f086c86baf53aa1ad0a56ac0d185f86ac4083e1ab46c4ae86586438c4cd6a92ad2442a7241863aebc3fc3eaef5d086032c2ae1ac6aa00b2b344a841,
  0x187903caf913f45d13d45c87303c8762c514340bafb878af886eaf787734224624224003623e6af84d03aaf987303c8762aa5501610372cb14340914140513f40255d17d2406ad23f16e86f86e875af7afa2465576ae87403baf913d45c87303c,
  0x13fe44703988c14340814140413f40113d3ff23e6af24317024116f0372b95576ae24719532d1e588b27d1ba88a889888afe8858844ba35f883882afd87f86f2791e32731e00a56ac2771b52751b487e5c486059c58a56987dafc27e87a1ad6b0,
  0x11e12731e0b023602e7b012df46407345e06cb0024340324140287e59c56935a27e23e03c13f6b53fe89044703913a87940413f40113d3ff86f14340887e34288f42688b17845488e2b11f027d19faff5b257e2782762742721ac3436b12a403c,
  0x103900035434389689535f0a08576ac4bb0f000086089434e87a1ad6bb89340c24140924340a24540b14287907413d07213b0714652e713f6b5b012e9c4187e59c56936035a27e23e03c6b718d5632de24489319532d1e527a8921e32771e2275,
  0x115989e89c8913426b214340887e03c89d2a2b0400054a4468963436c315f24800924515c24315b24115a23f15900024654b6c203f14487903c13f03b13d03aaf900014289c40c24689b40924340a24540b87089a87e03c8992cdb0445805c447,
  0x1ae9846ae8c3eaef5d08601ac31a6dc1ee8a92ae46cb066ac1af0d1c4086a86b83e83f5d05b23c98a70a20a56db0378a643129c8a510b4581098a432d8a38a28a135f8a089fc3d882afd87f856854b05c421af44a84e5be31a2b31ac09e0a46cf,
  0x183f3768b600b2b344a8411ae8b50fa8b48b38a132c6aa2af20f0038b26dc8ad85eb09aed5c38b18b08af859aec6db863856b08c43846ae8c3eaef5d08608ae8a38a20061ac6dd00b2af4488418ad8acae48ab5b98aa6cf0a08576db863aebb07,
  0x145810a8c901e41e26e1078c88a431ab0b8c66e703110a8c502b42b28d4272841070258c452e1528c38c28c18c08bf8be8bd8bc326b0a2110086e603d8bb87300034230e23e8ba6e54130718b907816e8b84191734161714148b717942217741d,
  0x1b13b128d3b11b1089c8408998ceb038d18d00005c24bf0a51ad6fc00821112f20f12e20d12d20b12c51624db0f29832d1268a94cd38f86b855851b0e8ce83c8cdb0d009473b0c5bc4b90a51ab6fa0688bb45b2db87300035734232323e8ba6f6,
  0x18e2b0c4cd4c34c14beb176fe00821112f20f12e20d12d20b12c51624db0f29883cb0d8a900947332d1268e089f1af0fd1ad6fcc404cd38f86b855b108df8404be36a83e83f5c23ba2acae72a61b00a56fd005b168dc8db8da898895897b15b14,
  0x1c468e503d6f683d870c4588f86eb1b361b1aafab0b32370387905813d04184c13b0474572c444d2a98490003528488478eb00b8462b344a2af44884184e2acae72a60a48ea0048e910b02c8e88e7426282b198e58bf83d8a1c4432210f8e48e3,
  0x18ff5ca5c65c4b0b0a47054078f88788f7b218f42471878f38f2b1fb1ec47af888f86e89c87eb1aafa3221427048fe8fd03010702f8e742a28b8bfb198a18fc8fb32618e32c1958fa55b2c38f94560588f88f7b218f48f3b205622dd8f2b1fb1e,
  0x170702410e8fe02210902110702000010c90b24d8c390a909b2a70400528632370388f90788a906905887885888886b296fec3d8838844c6383904b28903b2790236d8568be901c7db24b238eaae886fb0d2ad2232a72202a922c2ab23884e752,
  0x1b3085f34e2bfb2f45305230f24db2e909840b2d1ad474911005286aff5c652b5225164ba4af3771b0b2c1430a500632270900a90e90d17845427d1ba88e2771b52751b4aff34f2b027a1ac58a70845427d1bab2b17990c88d34f31a2b01ac27b,
  0x135231b2b01ac17a92017870b04c31808e4512b791f34c1b017991e91d19a2751992791b6273198b34b3358830157e2ef484300c4991cc4a06d30d83f38238137727a14307003d58b70a00617707cb3417909ab33c49b3130d58a70827b707841,
  0x114370d00a27d42790e90d17870b3532c945605a31e927b360522771b52751b44522bf34f70858b70a909c4a03c92588d8ae3883873823813772b01ac14307000627a70c006b35177098b3392248730c06c92131358f1c227c45487e388387382,
  0x137727b1b01acc4c31b70fc7e9289018bf83d0096e7c448bc30fb0b31a70e1d427c4545921d317942627a70c3800e7841b3085f3572db1ab11045a0683227098d68d4b3886b8d3b058511ad474ae8911b375c652b8ae516388387377b2c0a5006,
  0x1006b35b3392248730c92d177421b2db307873ed0004ba38827b92c06a1af7114492b045485f27d19fb2f57f19c30fb3e70fb12c3f3422a41ad474c4d44637727bb0bc4c03d710006b34b33c49b3130d58a1b8177421b3085fb2d1ab0ef83f4ba,
  0x1b3f89889e8978d1b140004ba4af44631b0a503a1ad7141735572bcb3f89889e897b141ac70f31a70e30e71203d710b12c3f891c4d44692eb0bc4c27b71315db3f89e86c92f1af71106b2ef57f19cb2f0004ba4af44692e27b1b0c4c89630e712,
  0x131b7188799329312bf13d45c13f45d03c8762bc24315b24115a55617354a15e00034e31b31930f84703a03624771709891fb3348730cb3592200038838231b93006d716006b34177098b33c49b3130d00038237731b93092058b7151735572bc,
  0x16c224771789734219e34c1b03481a757e2ef5883015842f834f70893431808e91f91b17307a17107991a484300917b3171658b71591527c4548413800e737c0dc9141ae8a87141ab0ef8d4b384b434f86bb05c42c4e89cb3792e27ab2c9330a5,
  0x10b91729390af4933309231750b192248f32700038e938b4006d71a6e63270bc3230b33210aa48f32749333092292d93647b07c07146593500038e38a92e30e27a21106e0081777192bf45305114084d04144d2ae84c13b0474512b703c6c354b,
  0x15c6b0b5c471d6c386c8d192f1af47507000254b15d93693d47b93c71a1777192af1edb2f0096e730fb3e71827b71386bb23c4f891b415b21f283e44793bb3d38e938387377b0bb2c1420a517871c08017a00691b17307a17107991a00093793a,
  0x1376945b2c944b3e0ef8a9b060fb3530a348b31a1af475b4790eb4694093f17871c14370d38b23438f23f3761f15b26db4be36a38922938621dc405c26fdb1283e0a47052ab2382a922c8568beb45901b08af2b44b43b0d2ad2232a7220c505ca,
  0x100306b722c5132d4c711a4930b8957956955954953952b4a9508e794f8e44c36fe00094e94d2b3b17930b4994b94a003b4894907c00030e17894815d947b3f89f89e1ad0d089c34207e89994603d472b4789188e90eb467533e794093f83f4ae,
  0x1c5589c956b1bb56c54394961b55b4017216e14294a174725721b548a18e68e583dc448e38e20009624c14be94db53930b4994a1ab7240c016e8b80c3173c53b51000394386b4006d723c5295fb4eb48b4d95a00094eb4c3832b3b17b4094b0a1,
  0x100f9684122531078c88a430eb0b8c6727004967b4a4312968e7b0f29883cc448bf8bc32c3212110087260058f78f5b598ef14153913f51cb22b0290588a885888afe907b297244c63838845cb23e96696538f32d9644980c14930b848d0a6b03,
  0x1b5eb5d977b4097694a3547296b0b2b9669139758c3b5c8e632172631f1c132d1e588bb029654980c39748df8ab8b6c5697386a84f97288e8cb971970b20b4596f27741b27541a96e487096b5b96d96c36184896b1adb5a9690370081757288c9,
  0x183d92faf8b66c5597189c8838c0b1bb56b6596c984b5eb5d983b64b6306b00832072a2b898198097388c97297f97e14153848709316e72585697d960af2b628efb6184f95eb223772ee84095d09f36cb03c5793a89c97b97ab1bb56c54394979,
  0x1966b6a96448f0b048d0a714153a17272598c95b98bb698ef94498986ab22b68c55971c5789c88303b2beb5bb56b6596c32d2b3b5d97794cb6396934e72b6bb97334f2b938330a988b2b878987986b678f0354729b2e8ef8c2b2288f8bd93ec57,
  0x10058f513f06513b0638f198ec4790688ac57b296fe14153a904884b0298d966965b6a9644980c248f0b048d0a717272595b8b7b03c5589c95ab5bb56c543943612b327a27220eb5517894c99096938372c98f063b2198e8f190688a90488498d,
  0x1b7134e99799672cb2091c8ef06d723b22b70885b6fb6ec5988886a88ec4ec7f90744793b88d962b4cb6b96c961b5599597699499327a72e6b058b30b9669659649734980c248d0a748609587e5b25693bdb6b96c3822b327e1ad87a06b17372d,
  0x172b27a72e32c72632072a175728c4799d885b5f90788791c92f06d723b70b6fc5cc7f856900b78c5bb23ae8b77b76b6689cb3796299cb751769909930081aa72fc5a99ab7327c4ff45905db7206598e90690498db6a48f0ae16e72517372d84b,
  0x17310f19811ac6dd5bf9967228a0913b198e31aa72fb31723944b6fc5cc7f8568bfb45c80b44b7bc5d5d1249b3796299cb75990993008176730c5a99ab7327c4ff45905db7206598e90690498db6a48f0ae16e99ec5349933859c1e584bb7134e,
  0x1731c55903880b28c5fb08b2483d39524aae88ccb83c5027db7517799000806b7328fec60431b808c23217269a549933859c1e79071ac6dd97339524a9a4b7f9a3b7e9a19038abb7db6c8bfc5f855aeac5e84fc44c5027db0b17714294a008382,
  0x17348fec60431296b199a5b87b519ad06c9217329429acb869a917673039524a9a8948b70b6fc5c90309f388c7f8e58bf855aeac5e009727ae8b85b419a4007252c50b7599030e7331e79659079a792f32c7261ab0fab8431e927b360974869a6,
  0x19af4062414058f91408744b713d4b613b4b5247195b20b8c430037b8b01d41f26fb8a008734c4788fafe88588890792f31a70e1ab0ce30e733c55903b89b88b08b24b23ae8c41b4189cc50b750a1142735c7eb189289018bf8bc31b30f211008,
  0x19448df86a9a4b7f85eb90b09aed8abb8fc62b27902388856b45901c61aeac5e1b19b89b79b69b59b49b39b29b1b3d9b08c70a47378c903710bc604312978b3b1871f3e38bb92887390a888b291250005355164cd4ae23e945b2c8ba00832c736,
  0x1b15b14899b13b128d1b78af2b030a4737b92b42b91738c5295fb4eb4817709795b9bb95a48b314b3131658e9ba4542b11f03829b96cf9133522c88c39a84570598e63426e59488e3947b061273612ed46407632c7369038bf90991189a142735,
  0x194eb4c38331a2b3b1793094b0a100306b73c037b8bc6000010e9c0b3e0ef8a9b06738c404bb9bf8657371af739c3fc659bd71d5cb23e98d96638f11f38b1143891094c7386b13900b7883e84f0a46ff843ae5842c4d9b08c71af739c81895b93,
  0x19488c3b708e686a9c4b9ab578e3b6f971c67b6d98a87f5be6cf9a14af0cd30f70e09f35a8568e58bfb26c66c5e0096e79c0ae8b77b98b03b41b838a0c659c21ab31a73e40324289b40287087e246af603c9c1c5295fb4eb48177097b4d95a000,
  0x12829d4b9e4965931d43572d455f18587110b4a09d39d29c1ae62471728759989d1b9d3491a834e1b934d1b19d089994258a30e03d6e588f9a99cf3436b191f9ce9cd9cc16f0819cb9ca9bb9c99c89c79c6b9c57f2f206c92173c4cc1269a8b9b,
  0x19dd86f9ca9d88999dc87e58e38f9db31fb5eb6413e06d9d916e7422c355a17a8fa87089d8f945605887e9da2422409d91417410ad17ac52000178b499d89d733e9d69a79d500039538632d31f06e06a17773f23394f38b3294c310f48f0b2323,
  0x183f47a06d9e926141c01810a8c50124192583150d94b534aba237c2fa4800813190e44b93535bc20838030348408a0009912b31ab10e9e89e700516f7439399e69e5332ba15971dd5931d4ba045f9e29e1879741b678f58f08f19e09d0942b9f,
  0x18719f59d345905d9d29ea141058ba64572c49f2ba57429e03539ba91d9f19f09ef9ee7439bbba4b77af8ba389989d9ad9e99c5b5b47a9919ed9ec9eb1ab93713e9e809f03c00506d74649f10a8c548a8c18bc2461429e89ea2f357f1983766de,
  0x19bbba416f7439ad9e99c592d9f647b94973f8dfbac95ea03baba00baaba99fd41e26c8b49fc8b39c09fbc4ab00b188bfb4589daffba8ba731b96b1ab1789f706a03c0087480b117499e09e17109d16f09c48f32c48a31900038b386b409f617e,
  0x18df95095ea03a01a00baa9fdb848b48b3b77b768cb9fbc5fb5b48cb4cba731b2b32722111ab176bad17874a3879ff4cd1250a1342b8c4ae0ce9c030e727a063aab1710e9f7009749009ba6b679f29f5ba5a0505e13e7469e09d0942b9f9dd9d8,
  0x1bad27274c1968fa2451942431932411925696b759d1e635b0be3610c7493335baf7533e749933e03d472b4788e940b4693f83f39538f32d27217974b00514306114105f13fc6813b055a08a0703c7489e09d0942b9fba49dd9c592d9f606b31b,
  0x174c8df950a03a01baa9fd8b48b3b2d8cb9fb526a0aa0988dba8ba738331b96b1ab16ebad17674d0029d606b30996e487096174a0b74a9f617974b8dfbaca03babbaa9fd8b49fc9c08b3b2db189fb526a0aa0988dba8ba738331b96b1ab17616e,
  0x19e803c55a7518762c40372b845605845305100035234f896a0c009ba69859f29f59d38989d2899bafb030372ca14105fbb0af79da13e03c45874f061142874c6814105fbb0a07a080008ec3218ba74e00293606d74493a9f63766de179422272,
  0x1c659c21ab75300584ab219988f1b012c555a751a0c143a0f74e9e034e1b99d098b97c97494291c9a99d6071323b85b039ac9aa9d548c0aa9ab935a0eaff395389a0d32d32131f9e817775205d9d245874f9ea9c186f89d899ba6b1b3559da140,
  0x11a30ea1a71021a5101a15a1400096d1b09c21aa09f75674306c9d732306b30948c0a548709316e74d1777528df98a95ea03a13a00baaba99fd41e26c8b4b849fc004a12a117490a53624ba0ef0038b273e856c5fc86a1083d9c084f9a4c5d9bd,
  0x19cc9ad9c89c7000bb1b40a1d005b168dc8db8da898895897b15b14b13b12b78af2b0e89c8ceb038998d08d10005d13c91ad0a5759a1ca1ba1aa19a18865902756a161ab753856c82c659c2758007c3d882afda179911b09c21aaa160ed1a8007,
  0x1bb73869ebb91bb69d91777641cc59131d88a88496600048d3bdbb594a388763c7e9288bf90183d934c44946bb48bc376278272b0b93017707176100a9dc88e97496f96e83f38631fbb327427296917575d740b4d00048d937a1f0069bb9cdbb2,
  0x187a06b9d9389766062144005b21000142a27a2630abbcbbb2b8453a24879741b21b67b1f9e097c38876348c0aab8400492627090b8bfa23bba942bb99a9bb87618858808bd85483d9c084f86a9d6c4ac45970899971a0e9aa9ab9ac9d5b5b96d,
  0x134f2b8bc4453a24a2f741b67b1f88a4c0a2ea2d766bc3bc2177764b9d8879c48869c386ac4eb8f881bc1899b5bb65bb73863529ebb91bb603c767c6aa2a75d97dbbf84abbec698b6a1fb9fb0386a89907132395f97caff5b23b7a299daa28937,
  0x127b1b798c177097b4da34bca952bc90009ed38334e31ab5e06b76a4b5986321281424028b8b01d41f26f31a6e78c1b8a8bc55db0b14213b009769c7e9288bf90190983d8bbc4487390a8bc34223eb0b144a36c83b4dbac95abc698abc5989ba0,
  0x19429cf9aa9ab9ac9a9a3b92d9a894830f24d06b76a90131ba3aa39769bacbc698a93e8b6bc598983d86aba034f2b8c4ab0d9718f0bc498083f71e94d894388bb1355b53a38b6303700413b76b00ab461780068b78ce7533ce03b2bea35a37954,
  0x18eb31f767899a3688f8dfb609c48869c3888bceb8fbcdbcca10b26854c438e588a9bd84f83db0388409f36dbcb8ccb6106f2f48d0966b86a0e9ac83f71e3bd388376321b53a380a106c17776d0aa922a3b000388bb132193006d76c1b958a30e,
  0x153a98cb4dbc9bb88b994976d06d76c98a8fb9898fa34f7508f9140a3e76b899b67a368f08f188f88abd08848b7b98b03bcf966b5bb65a29a1e3528aab91bb603700438876e99630a989a2534f750942a3d9a991c8f113b76ba3c8ef48b0a08e6,
  0x1bb606c037004176771c5132ea335971db9e495745f06b9559d29539879c1b4a2471728e791393eb5483da3fc45899875b1b5573c398423eb91a40a2794a9d9004321770028b8b01d41f26f31a6e74252811078c88a43218a38a2a3f939539173,
  0x1a368ab93e8b688f8d385483d9c0afebd0b43b76b66b18b28bcf970000bd296dbb73893522b3c6cbb600406c772c6aa2abd3a441c932177097dbbf84a9d1bbec69b9fa1fb6289991ca369a88b688fbd0b85b03bcf93a000bd23b7a433522b3c6c,
  0x1af54863b7a46a2087a06d34e77623338b32994f5931d4a3200048e3bfbb50a106d356774c51332a335971dd0004923c3bb50a106d35a77304ea45bbec699cfb2e8f1a239e0bba94297cbb99a991ca3c48b0a0b869ac176771b9d31f7678998df,
  0x17769cf31ba3aa12a1172730f07d47b2f19429a99cb9ce9caa3ca3b9c69c9b9c06c77238876e8e631f767c46a3694488f8b6b45c6dc5988886a9c4885b6f83d882c629a0b6db77b03b41b8387f000bd2bd5bb7a42b55a410a487a77730e98abd4,
  0x157f2f2bd8341bd7000a46bd6a50208a4f380304a4e5881b10003b42b3bd6a4d1fda4c37c2fba4b5841a80003b02b3bd6a4a02f95342a28b8e93260bb8e74927733200a99e4a4910b4a045f06b99a9d29999c1a2624717287584a9d1452a48a47,
  0x1322784009a5a247187c6ebc40008ed322248af603913b78304ea459988f1000a57a56037780750889a3da158f7862b5984f8ef8408908ebb03a5189c97ba50bdab1bbd9a55a54b53a539e727d77e21e386316a0358e1c3a52a172b3bd6a5119f,
  0x10048e8b4a4262828e7b548e6a3f8e58fc8fb83d8fac449f3b678bc55a323bddb0b55d785187a5845b06513e84d06b45e2e156318e957955953b4a8e7b54a3f8fb8fab679f5005286a268be13b78383dbafc451439258eebdc244b0b14003c039,
  0x1a6089832176f0372b8bafba3b8a980b1bbdeb0b03c00913b787a5f02d42227742728a008b361728c28fc3211818faa5ac6e5562bdbc4453a24a5e2cf55d785322784bdfba57808bd93ea0c83d89d899249a5da5ca5b9b18eebdeb0b03c352786,
  0x193f83f38935527217978a75c95f95a91c9f60009dba0d17a176a6117878900a9a98b688e91f7873d49cc27d1c39ca1790a3a3c9bb9ce9cb9cdbb206f2f49c7b9c9c99c69c8000bb137635330f17a06d78828a42602d3227838a68759515562bd,
  0x126554a15e41d019c6f2aaa6431425c4190142469af406241405140a3e78730e25341300f8898a6a15951862a604582cf84f32176f898be3b98ba389d899b8a0372cb24517fb5bbe238b9ecbe1353b53a6203c00955c78b0acbe0b4788e940b46,
  0x106ca6807078d4b6b724b713b9312bdba52b9141407988878986b6755c78b8a6951a6032176faf8ba389989d3527869ae8a5b5bbe29dba0dbdeb53a6203c00978c31b91cbe8071be778906d78817978a8b6bd8341bd73422a1c708aa55416c318,
  0x10a56a22b324939533e9a732cb808c23210aabe007078d9bd176789be920b14020f13d20d13c840b2d8cdc44c5f83f71e38f9dba0d35321117800806c78e0008e69fbb8731a09748b31495a58e1c391c942b85b86a0e9ac9a983f8aea0d353177,
  0x19579559d4953951b2b8e98e7913b1931f1c100058e8ae9ed383321b6494b06da6827b79127d004b361b758a30ea1fa49b5c9879868c08bc55d529522a6d2aea6ca6ba6a32079041ea69a0e9ac88e9a983f27c27807017778f6ff843ae5842ae4,
  0x1a0388eb68a2683d27d77ec44a52b5b9f9beaa6da55a54353984b91a6fa2709f03900806d798415a699e995693a9cdbb29ceb7717778f9c89c983f27c27a278178174a6e3807972823221d259232948f0b017200695b48630ea354923325971db,
  0x190914287906d13fc6813b05545b2db45f2e4a0703c78686f83d213a5b9b18eebdeb0ba7178a90e83f389355a7091d9f19f09ef9ee4ff9d284c8498874b93535bc20838079727b7919e932079047b94978f9ca1790a3a3c9bb9c5beb9f58bfc5f,
  0x1a4bbf13482a945004744c04013a79800978c17778f9caa3c9c5beb898a038b7891037780a76a70bf0c71beea73bde979c6cbed03c79f53a17293953916f53887e27cb64a722ed46407691187e36132dbec270b0f2863230688be90b8bf31e059,
  0x178fa529aba7683f3ba353a281779e77a2c7290932d79bb2a7a0a729bba769ad06c7898dfbe9a03b2db41a70bf08c0c71beea73bde979c6c09f1767a1005b16bb04532c0a0803c79f86fc71beea73bde979c6c1409e71427a075abf2a4fa4ca4e,
  0x1a1309e777b45b77b0383d9a4c44b5ba7abd5bb72aeb5d9779f71aa7a545cb7245dbb0a08a79242240144a5603d7a447107000200878e06b31b06d7a2be81767a18df83da03b7aa70bf0b5b9f9beaa6da55a54a78c6c09f3207a33199adbf4070,
  0x19f19f09ef9ee4ff9d284c13b047849038a7e7a4b6755c1818874b93535bc20838079703778093d27b791a3c9e9a7247b9497a29bb9cabf8a7606c78ebec32c7268bfa3f3207a3bf4bf0a70950906a04905907bf788998abf6a02a7ca7bbf5a15,
  0x1745a3788c592329bfb48f0ae16e74dba941e26c8bf9e9a7293a9dcbfa8b49bb9ca8b3bf8beca709fb8df9509078e2bf731a0ee98aa03a01a76a7bbf5a15a138559ff84f9fe88eb688cb970b45a52b5b94dbf99f896b1ad1ab9f7a6a3537a691d,
  0x15224313b73952b31ab1779f7a610037a8776a7f07133e9cf9a7a3b9ca9449c5b9a85db799c48df882c629a08ab87f8d709f35a8a0913b9bb198e385b4bf0fb3537a6be98b7b41b83526a0aa09bd2bd5bb72111b09771abbad06d7a74f3a69246,
  0x1b5ba7abd52b3b911ab06c00809f7aa0fb9d0974bf4a7f91c9ff07133e9fe9a79fd9d59fc31e9279267a89129ab83f5358ae431992395a281ab9f706ca681777a90f19811ac6cf8a097187f863bbd9cf91391c85107133e84f9a7970b9b000535,
  0x1c5988894786abceb99c620a09027aa06d7a70097491aa7a5b450a575983d99d1ac758c87be9a10ae8b85b039a4c449bd84ebfc99b20c7ab789387a82a816fe1777a9856851b45a7084f83dbe9950bf7a1098abe3c5d0a5759bf6a7bbf5a80a13,
  0x14af0cd00087b31530e87a1ab7aea8592624c000516412a68bfe2578c300725b00525800051d419008a84c6aa2abd3a441c932110597d97abbf84aa0c998c69a1fb9f95f97c38876e8e6bb88b99497a9b01a83a0f6e588fb70bfd8e385b9c4c6d,
  0x19dea88a8727d1d4a37b62952bca95e95095d94f97aa32999bffa26875ae688e86f8999d1998affb4c3523483263152b327223ea38a869699d934f7b02a8a648fa9d344c041b720658f3af8899b1e98e87e348315af6a279d9bff0d988187f9a1,
  0x1c84a8aa16000bd9ae71b09c287a1aa7b6921309071323a1f48c7b3c0198ac00a13a0696d2b3b40a61a8999ec5349933e07092131bb35000395389b40a6148c7b373d13e00524718e13d06b5622dd8f29054c63835cb23e38f32e5971db88b96f,
  0x13772ee90b973b4386fba3b8393ac75a8c97244793bb3d486a8b178a6b06c06b7b90119534197aca903157aea8f9478e38834bfaec7b71aa7b6c3e856c3c90bae88c1c7484e71e8602b3a8b09e1ac7b81ee2ae46c8a986baf53aa1ab0a57b7007,
  0x187a0717ba7b0327290c083201c988b96fa88a8795295094fa32bffa84955418011c0797db9fa8f95f97c31f766b4e97abbf87584a9d1bbe8ef89088f8eb8df8888868878858ab8838818824bfaec3624ba0f19811ac7b88569a88b6b61863c80,
  0x17bb005bfba7297dc09b038d886c8d18d0b296fa5bd2075901c538130827246148408aa949bb48b31a38621d5c26fd2ab1eb2a91ea2ad2232a7220c40b388d54ae8658643438d25b21f284f3762f59668b79a497093a38932383f48dbd9945937,
  0x189603734f7bd004968c779098c18bba9710d02390a873000526a9635234223e144006a958643420a5474bd71ac7b8b613426e5bfe41300cc0790989ab2a7b9bbd3772eebb87baa89aeb8d2c85b7bb768c1b8393ac06c0aa1fc4da8b93706c48d,
  0x1c0f87e528526a9c48c422b4cb6ba46945b4087aa610060a17bfc83bacbc6bc5ba0bc4a45a7298c98bc0e8f134f7bdc46c0d888b03b6c88688788588a000a9b5164c14be96342294d3b7a46930b49b5a06b0061ad7be04ea458f1bbe0008ec142,
  0x1141a8cc0a007a9ea9db3da8b17606c1787c100c953a98a90009473c78c0a8a9b0c4af20d0a51ab7c07ab20d3f320b3f210a8c90231090121070114197ac3157aea8f9478e3b067be884966964bc38c185bc5cb35a9788393a97020f13397bb89,
  0x1af53aa34387a1ad7c3c81b93c09b0386c8d08d9c1092f8d6c12c408d3b1186b84fa8a97003d4720a1343a17991a46c1117987a0715b37c2c81b93c098d9c108d186cb297c0c404c3aa0a9f9bf8658647bf48d7bba89c8790bae8c4ea8ea91527,
  0x13aa20d1ab0a57c909a48731188998ac13a13b11ae809e7c484e71e2b3a8b1790711aa7c5007c84a8aa161ad7c334207e946bd87c2856854c76b9271eaa198317907109e7c4c81b93c098d9c108d18d6c128d3b11a8a84f0a1342b03970bd78d0,
  0x18e2a7ca14a7b09e7ca0a57c91aa7c589c143a0f472856943b8d8d28519c0942b43891b18c759a494190e2778e78c490cb3da8baa371fb7fb589a3b7eb57bceb8fb8ec5686aae8bcf97097b87f000446a461ab1799f707103a09e7ca7c086b000,
  0x100010eaa6aa57aea84418011c07a8f8e39478804afaa49027ccb1090b8c1970c74b0ca7a87d3b020d9f71ab7cd02fc149538b3a90a93a239c032611a8e48e2b18c75a7ca14a7b8bca7a3bd20d1ab09f7cc02fc149538b3a90a93a2332611a8e4,
  0x1bb594ac17c5a591aabaaa7bdc699cf31b26f41e01ca7f91caa99129719abc168a583f3bd8943522b39bc17714210eaa6b5a06c8960370097d1086a84a8fb879c79ad000c1538637c17706d7d07c1a1d8b7aa3c4dbb1a8b1767cf012108aa7011,
  0x186b87e3bf96d8a7983aad30abbcbbb7bdc17a7fbb88b907cbfe41300cc070097d106d7d09ab1767cfb9dc1952714188f8dfb60bf2886bd08abb89b7dc0fbcc1ac757b25c43c18ae8b76ba3b83c74c0ac4daac98309e0a17d3c5a99a97a0003bd,
  0x19c0c01b18c00c75c1b8bc5933c996d9edaa193009fa617d746527b1d23230b348f32c00059338b1770717d67d387faad8563beab2ab1ab0aaf9b8aaeb3daac983c1a2d645a0668f8895b168dbb048d78d986c89c8998d18d48d892fc40b03b13,
  0x1095172006918487311b35be0000a6d272b400717daa3e0638f198e8efa0cb22bdaa50a5106c7d75921d588a889b03a14a1589c87eab4bf9bea357aa11ad930ab306e27d7d8aa702f8e9c14424c1ca23a93bba3200a93260bbbb995fa34bb87d6,
  0x19c38faa4ca5a8f3a4bbdb3482a99f3bc444c04000055ac153b08ed2b327bbdda62ab813b7dd41a274a4454d2469af4062414058f9038ab7ab62d245805f96f17479eb77b0083f86dbb32729370700361417dc051a3d84a8f1998000a57142ab5,
  0x120d1aaa6b3157e105013e0058dd000847a274527e005b144874c6813b055000a56ab934aa4bba23482aa37c2fba645841a6a84a8f8fc8fa8f49859f5459a3e7ddbdf898b0089d87ec153b0b1a2b327b1adbed03603c7de7ac3151a6a8f9c68fc,
  0x1abd74fabc0087ac3157e1a5945f06b9cb9c6c6f2a944c0419d29f5c1886f8c1a26a37c74b1b5933baabb35598427e27c272aacc1da279e703c03913e7e202fc1432618ea92b9eaba27ec088fb93d27b1a600925daa5c78a918bc58456355d2ae,
  0x193d9f227b7de885c1fc1e38631596f96e17493951c9cd9c8c70bf145004916f51b13e7e29f5038a7e2c04527e0459a2f7dc9e9c18b77b03b1893aa37ab5c06a91a8cb5b5933ba991bde98427caaca41937ab3a6e13a7e300aba49c5387a82a81,
  0x1c1f9cc9cbc1e9c79c638675ac6f2a9bb244c0409cd9c8c70bf1038a7e2d245805c45004713a7e31417dca379e9c18b77ba393aab5c74c71bde98427caaca41937ab3a6e5937e42aa886a644b534ac20ba28b337c2fba93a8f5841a28fb8fca69,
  0x1ab5905bac90695e88a9e988999da7ca02bf6a00a1406c7b4c13c8693a850b43b2d8c1b83c1aaa3b37abf99ba6f0701767e77de03d2c8ab987ec15abba542b327b1adbed0363527e641ba88c211c783f38993716e06dabea447de96f885174006,
  0x1395a6d930006c227d8a7f9ab1767e7bac906a02bf6aa2c86c4f9a4c1aaa3b37abf99ba6f0707e8286c083201c99dd9d8a8f9bb31f1c1bf8387a82a81abd7e63231d327a8921d12751cf1417dcabea87ba15937e4c18c0652a14ba91a8c27d7d8,
  0x17cd0a57c91aa7ea20c7ab856b8db25ae9b92bfc1ae20a7ebc7290932d79bb2a7e8c22a1090798a95ea80a7ba13a00aa2c1aaa352213c855b11be9850b7b2139b39b2a9ea9db3daac9837eac729a5009be799ec53b3549933ebe0000535523431,
  0x19ab93583fc1596da2937c2b3a539949930371777ed7c920c73a5d124939512a1ae7eb20f3f720b3f5b8b02c8e88e9426289a6032311032110583eb13b78a8a8ce84f0a134209f3878cd8c19704ae0ce4cd1258e0a063aa32c30f0a20091ab7ec,
  0x1b6ec599c3bd01ac757bceb99bcdbcf87fc4eaad9a483fa9ba9caa8c7931f1b0c2407000609e7ee30a98abd4c23c1791c9d69d5abc0083ef1068c93f51093f020a7eb20f133b7f8ab8542ab4402a943f2a743e84f9a1a7f8c19129708d0ac0bcf,
  0x186f97bbda87ebe2a5730fa28ab3ab827d7f10018ebab5143a0f6f688fa51a50bdaa7fb039abaffbd9357a573232b3a62a6e1777f0c83bacbc6bc5ba0bc4a45a7298cb4dbc9c0e8f1c2388a4c0a2ea2d76691ca1d1777edc46944c0d8dfc269c4,
  0x131f30f984c1dac4ab87f4009a5ac6e45f9e29e1a5e74f9c19f4bdf038ab7ab62c8885c1fc1e386316b00ab958e1c187ec27abba5431fa28bed03627b7f353816e7e52767dc9e993aa70aff38935527c176a6e036ac13ac84f3ba77d840352702,
  0x145b2dbac9b03ab50397f4b5bc27c2935bc2831fac8ac7a4009fa6e1427f5740a4916f4f35911c6a699ce9c9c2a9ca9bba4eb9cbf18df450047a03a45a524582cfac655d18055a17a93d27b7f3ac127d7f19e993a88ea70ab5b5bc27c2935bc28,
  0x100609e7f97f0071be77f790598a88999d95e9068409a4c2babca7ca13c13a00a7db5bc15c7935532332030fc1106d00909f7f87f50717da9e993a8b7a70b5bc27c29c7a31fac8ac7a6f9e71767f747091187e009c2b05c13a7e08dca084532c0,
  0x19a4abcaadaffacba96aca959b6b8a7c2400900609e7fc7f888aaa2a1409e7f98c0abcb5b526a9caa8c7932332030f1b0c2400906d7fa0a19ada3b9448df85b9c485eb579c386abceb99bcdbcf87f8b79a4aad83fa9ba9caa8c7931f1b0c2406d,
  0x1c1ba7088ac01aa2c00a1409e7fc06d7fa1ab7ec32128130e253b8c3222890083ef41300c9d4424025953418acda5f3f510b3f21093f052714051c1319c0b2d8c1b8351712caffab4c799450a2acc9494719460707ee94485bc5c880b28bcf87f,
  0x1c0da50a4aa51a4d86fa7f3237f09ab83fa9ba96bd9bdca78a62a6e0061777ff0048e88e9426287424c1ca23bbabb93200a900328395f3220b2c019529c0c0091cc1b00052a5283c996d38b2b393010eaa609f92000606c7fe33691c4990c4c16,
  0x1a5610709fab803600534c80405c13a7e04532c0a08000a57144a56ace04713a84d4002409af1698499c19f324716c9f25552b3038ab7ab62c8c41ab9af734c321319a56036352801704a4aa50a51a4d87ebd9bdc3222b3a539e727d800908704,
  0x1954a87ba15931d2323287ad0acf9bbacc9889ad8ea878c2d243177241176a0355a2c64beabd801c2c950889a010a5374a15856c61af22ab4402a743e2a943fae898784024716caf8ab94c010797b9d45552b387ebef355321319315984a41b40,
  0x19c69c7c6f2aaa6493d9cd27b1af9c89c9c7034c804898c2cac127d800ab5bec9fc9e99539c093a8e9b77af8ba3ac0a70c2042427e318262b5b528521ac2c29361bde3223212b3ac7a4010c09fa6e0058056a48864b534aba237c2fa480082956,
  0x199510cc2e32180a17e8719d39d29c1ace34e2bb9869f54527e0459a3e78386f8cda978c0000bdcb0abdda5603924480827ec08000528424a68321807457aa98a500020c8a2aa6009806c6a8b8bd300a9ce13b783bdf885c1fc1e9cb9cc38675a,
  0x11d2b5ca03987a52986ac655c17fafb244808898c2cac127d800c2fb0f27c950a018d3b0ec418cbab5a70b5b52a5213bac29c7a984c1daa6c2e42580b8051ab10f3232879d4b9eaba8078b3b18906ac0a93b5b52a5285214c3ac2c29a55a57984,
  0x12754f327b4f62794f524674588c86fbfbb1b9ed38327e27c272178a569e8ab816f80d005bfba94a49b5c98798655c17f9bb9adbf4a76a5284aac64522bd86fafb98887ea7538934f979ac7a6ca6bad1ab824580c7409bba879adba1a498df593,
  0x11408104928719d39d29c19eaaf889dad2b1b24420fa5610910603c00524680f0821708b8bd300a9cb9c79c69c3a4c27b1af9cd4b4a652aa9c99c8c2aa64a4e9e98aab7793a55416c83f9913193152b3bb31ad93716eac4ab824780e4f427600a,
  0x11777ff90b8918cbac0c31ad5c32ab5b5bc30beec7a98420fa41c2e14281180eabe16f80d27d77a8aa55416c24680fc2031826200492628332280824580c898c2caa99e988ec41b1893aab5ac0c31ad3a70b5bc3038f9dbc7a98420fc1d106c2e,
  0x11428111ab10432180a1777ff06c7fe00980620d137907ac0c22a70be998a95ea1090b8b7c5d88988a906c34bf5a80a7bad2c33ad552213dc32b5b4c33c9bf9bea35b98420f20aa62419812750a5103d2e427c7f245e06d14081010702542580b,
  0x1bf5a13856c61b0585199dae8be38c18d097b71f3e4a173b031f3152b327ebb3272a62ab8247815097b69a1391cc1ba0696d31a2b3930ac4a61814779348702a4d898890a50a51854b0eb03ab589c97b87ebe2a5730fad7a539e7813c7232d79b,
  0x190b84fb77b76b66b18ad252213dc4d2b320f20a09f1ad8167f60083f414280d10a7ce107011419812ad2c358ea2ab4402a943f2a743ea94c211c6a72a69bfa9bbba4bf8c2da03a52ac655a17aa70a0490595088a0a537495e98aa02a7ca7da01,
  0x1815abe16f80dc369e9ace93aac11777f027d81306c81431b26f41e01d31425c107011c22ab51ab12530e253322289abcc2bb8c41300e0083f442702c10a7ce419812a04a02950a01a10a8099da70905906bf798a889a7ba7ca7dbf5c34c86be9,
  0x1968c778a98c186bb0c5235168941aba680a581902a9534262878e98b3424807ad8a238e2a9332210f8e41aa7561ad816a7bad2c33acfa7dacca14c879c0ae810f9b2a9ea9db3d1ae09f8171c19c5bf4a52ac6afb24473d13e84d4a09879ea247,
  0x107c9abc37c7b8b606f2f4c33ad5c328e33190e4947b5bad9c54bb13762b320f178bfa1ab81c1053202804250261088fe02c8e8426289323110008819ad2c35b8dc5684f9708c18ce856a971aa7d4b1387e5235169598949450060a581b8c900f,
  0x13436b11ad10735a1dd5963329c69c957f2f23561d45923299e0b9f9d0a049dd9c595892d4c711a4930bb06b32495795e95042b03095d94faa94c1104be848f0b24c310f10701632127ac2f41d2609718c3ad8a7f851a8f9a884f90b00526247b,
  0x181e22895d38932097a99a35570435a7733567744930bbbe848f0b295742b030108aa701632127ac2f41d260b0f26231908fad8a8fb879c8c1990b86fc7b88fc33ad5c329ad87eba8ada352afaad720f1adbfa06d81d1a834870434d1b1899c0d,
  0x19a452213dad49ab935aff4be963b65a29a1e20f94587a177820004c77ad8934bb494607092181ec46c0dad506d81d90bbd0b03c7bbcfad487eba8894ada3528482b320f1ad177b5a06e27d81f30aa25c0ec23c1797100096da46a20b6303706b,
  0x1c2d9c49a3c6db7ec59bd09a1b6dc67bcfc88bcbc4e97b89c87e2b327c99599038982400597f97e86f87e27c933a2716f82300f8a610f010968c38000adc004c77ad8bb493494607078f27d81f885afeb2981c944bd8adbaa485781bc7b912c55,
  0x1b0ec4e97b87e2b327c1ada861428251d2323287bca95094fa32bff9d4c20b9eaba807aa58b3ad8a8fa933201c988b96f1749ee82384abbe8759d190bc69a1fad2c33c358c1a9700727631f766b9fb62bc3a89bc29448ef89d8ea8eb8b6890c26,
  0x1b7f9a3b7e8889a18abb7d883c88c3797badc87ea28a8627c826c8395094fa329e3a04958a339e4bc4a45a72b4d95ac0e8f1c238ef89088a4c0a2ea2d82489cbc3a89bc29448ea8ebc26c2d9c49a3c6db7ec59bd09a1880c3ac39c0fbccc61c85,
  0x19448eac2d885b589c49a3b579c3b7e86a9a1bceb8f881bc1bccb8d8d2c85b0ec4e97b8d0adda861ad8286e589abfead4c35c888cbc370097f691171f3e3adcaffbb13421ae17614382712eacf5167adacc8cb90a71f3e389a9110097f6142825,
  0x1adda8682b1808fa8f98f3b1e8f0a3d8f18f78f2a5a5622ddb01829899b0089d87eb1ab0a03c82a0581408084572c4bdf000b1ab0abdd142039829c5132ea335971dd35b2e445e06d1407dfa07ac98eb03781e143827afe27c826888bc3a89bc2,
  0x111a9deb62950957b4e94f42b0304c11044c310f108aa701632127ac2f41d260bc3a1db0f26293ab70ad2ad8c33ad38e33190e400925394786a85bc358cdb188e01aa757b7f9a385eb7eb571ad828bcf8dfbf20a534fb6dc67c88bcbb2d97badc,
  0x19140a46ff900b7885184484584384284fbcbb2d7873ed0001761af82e71a92d93693a00038e38a92e17a17692017882d0591427df14106da0745f2e403c82a35a1dd9d09e03561d459632e97494296fa0496ea88a8795827b1c99df952bca4c7,
  0x118b240009c6e45f9e29e1a5e74f9c1bdf87089d87ebdc31f246a5603c03935283013d52381bad4acfa8aaccc8709f817850b0e8cd8cb83f1ae0a071e82f423a6990e94090d93f27d42717882d38f11f4c738638b1143760d13891098d686b8d5,
  0x1abd83089d898aceab9ac10717da9e927d81393a06c7b4ab5a7090590695e88a98a889a7ca7da00a14a13c139ffaad31e27627b3e62473e41433e388ec3bb0385630e252c861ab3e90063c8ae871e82f8409121af82e0a182b8ceadd176752831,
  0x1aebb78c85b0e8ce8cd935176832add1ae833a1ca1ba1aa19a188659027561ad3eb7528318568d2af21ab3e9ae871e82f84097b1af82e0a182badd1768321c69dda699d8abe16f82313b9312bd9889ca9bb878b9c243177241176bf455a2c64be,
  0x142628910d01e41e26e008000a773210aa3230b39a59c092248f327b51b1893500039493831a17791683529683c002a392538cca779a5b5192d93630f07d9c0b18935adc00039437717792047a834820acf8dfbf2accb6dc679000a082f09f817,
  0x19ab9a98d5914b384b434fc848d2b24b109121768320a46ffae58428438407873ed1ae833adcadd83873a20f12e20d12d20b12c8408cd83f8ff1af5178377ce10d01e10b01841e26e41925d41d26600031a3193158c68360048e910b02cba9a60,
  0x139500083b6ff8448458428430a56a2ae48402b383883f83983631808e3140854843004802f7b3183531b718c2b00324c0087ad93451783747a8345d124939512a38b1141794274cd38f8d6b18a7f3891093800e737c0dc3760d18558d38cd935,
  0x1007c84a8aa1609f7568509708563bcae3ae2ae1ae0adfade39062339130e2526253921ab3e90063c83422a36273931ad3eb71e3e003a3ce3762f41af3ed7523e106e3d478683962b3a76213a261f39c61d39661b
]

def certLeftp4 : ℕ := 0xc82c80c80c76c73c6bc42c63c43c58c4bc48b26b18c28afcc06c0cc0bc05c04c02bf3befbe6be4bdbb9abd1bc7bc0bbdbaeb8eb05b97b96b94b6cb78b81b45b7cb18b79b24b74b57b6cb5fb24b57b4cb52b4fb4bb42b2db03b3db3cb39b2db32b25b22b1db18b18ae9ae8b03af3ae8af0aedae98709a099fa9986f89dacca15ad6ad4ad0991283a6a8adace7f6a4fa43ac5ac285b87d0a27db7e959125836521ea6b8b37b47d5a9590b7d2471aa8290aa28d49838d797198988fa9885012d899a93a90a8da91a8c86786b95ea007af7ad8859be97f0a187c9c595ea7da00a03a779c32b2a719919db9e779b8df9ed9c00a9176a4ea67a658b787ba543239f2a5723ea54a58a4d87b5b30d09e79929892789faa4188888388099f85688e32595a95495294fa32a309a8a1d971a2ba26a0c972a2534f0c43369d7a2296aa2047127608aa1e05c870056008950a019fe01b9599f89f38729ca8c11fd3299e39de8c58eb9ad2969c38828708c78de8da89889c84e9bc9a29a088190029c8fe9ae8828830a19aa91227d9a41099678c38ad8ac99f83c8b78cc86a8d28b786f99b95d9998749988b68df85e8ab97199132498a86f8f48cc96d94c96a95f1f18878882729781c98ee96a8f185e85c9639458bf8c70c13399600a695d95b95938f8e916e72194290d93e85088e8ff8c19376c231b8ee92c92b9298b335888d8b292391a91830b9169140cd8c391290f1b79088b58818588d385485283d8908f52e68f02d48998cc8ee8ec8e68cb8e18dd8d886c8d586b86284f8cf8408cb8ca8c732085d8548628a88538978911e787689188d88688087b17834203986f86d23e5b286886685120c20b86185d85b85785585385184f2a884a8444553bb3b63b53b13ab6282b38224af3804b83f427d14714212e1383f709f14c7eb8034237fd51d3c30012b31ad2c53200704223ba7f201320d7e535227735b4247df03923f03d7db3c909f3bc3b63ab1b10007d420a4c135500441910710a7ce0a07cb75620d4c14bb2b200051652600d00c7ad3c84227bc74027a1501463f12773f63f31321ae0037b47400ae0a10047ac1435c34be38878f03d37537e3873c33552b329777d3ba38f36179e79a79914206d38317814200800a0065b94b434816535b09f06c28010d45803b21300718b2e12d834f14035b3551420fc77d77c3530e677a34a0db77932014134e2b376527b38920e1aa17676f13b76531975a0020091781d07680b832d11c11106a0631415c538913f16e1753861ad13a7651b913a29c3950a21ad75c37c75a1a91a71a51a34ae3ba75735a36c35b10d00924903d41d38375048c5230002d22c83c945923e36537f37636d0033660fa2972683c33b43950a27472cf17a1782c527559048d16f38b3862b374574410606d1734922dc2d345b13a1cb1c71c63201c138931f0377400713150a102a4000052b91c30971ac08c0821a21bf3043032fa2fb3162081fd1ac73d73b4ae20e73a1ad09f27c5be62817b06f14521310f00700020e24345731541f42041e4212f50c53820c54552011f534635534c1734422b31ae1cb2ca2b85bf3831760a10703b73b00a113b2d32331b930a2126bb17145318017e2ae1aa0a26bb04e51b4ff1cb31c3ee1062b31b01ad14231c3142123093433da41c09f3b739421109e06b00e03422833831b4b44cd20e0a731b2283710960933093bd38328b00602f0b000432402723337a4be3bf17410c06b1777200ce2f51ae71f42700a42342442613e45306d00071b1713881762ee3e507c14213b4521780073770020a510910741224d0040030000a80a531e06b06e00627c27700207b0780950942ee06d0f34752683d76c01a61a24224250007066e547014212711111c37a38c09f12f3c05d010b10917a18000940700506a05e05d17d1852dc2ca2cb00171e3573527026ff02602a2792741431040fa1251ab3e921e05004f0662bb2d61121070f137d3743623b93b24743eb0053e13e03cd3cb00010d10920a00910927b00027d3cc27f3f814d14871e6c103d47b1753d86de1ab27400031a4b95b94b55222181f43672b30cd1ad1b000445600020c10e6d30ee0076c36ca6c12414086c000129d03a6bd3aa2472793d12a46b23d975200500a1060f00d00e60db0fc37134235434b3660037523ba3b43aa09e14100934c03917113f2a40370093d33d22a33550cf3461f20cc0cb0ca0c90a40a135b3a67865b20070e10d50d40f84b54bf0a00a53453c53ac3a039a3943de3c77ba13d04905104e2b23481423df4454444474464493e27866a200869f
def certRightp4 : ℕ := 0xc7caeb855b07869006c66c64c48b6db3b855aebad2a63c25b18a9ab24c06a8ec03926aff9c4be58f3887a42bc884d981057b99b25b37005b95b8eb8db828bdae9b7aaeeb07228886b28b60854b584ae0c2b5023e84eae8b2d000910b3a88e917b268ef8efb1c8ccb05ae9870af4af2af1aeeaea8b78ab882a9a840898acfa13ad0ad3ad2ac2323ac48df89d1439c4991a54ac388594d98334f071a493144bf5c2a4127e17609e899aa535407151d42aa158d51b08d888198aa95a998515178958b3953a8ea92a8d868866a10a8035730f8df88d97e17787d9ad88aa01a148df2969c434ca52a75a74a561439ad87b83c48d471a4f37da668403b4a6348d9f38ed24835ba59a4a9f986a4aea20959a2541c88d8c786a9718ab88188384059298ba35a34958a33a3191c93a99fa2c99999897398a98932c49806a991a212b300927c16f38613b89d13d9f7a04a029ff1079fa9f99f40389dc8915b848e9e49df1068ef9c532c85e9a09129be8dc8dd8db89784f8a39a388299f85532d10c8a588088131f9ab88e3208cb0360352968ea9a29a083d84f91285c8d388e9128a397597a13c84a94485b88788088399238b95a8b798589194d93098297c5b388588627e8a359183f0a28f285b85d94e8c78c396117149900617195e95c3c395895194c4c19439418e583d84f88d8cc17a24670e86190f8fe92a2514b884e92692491b91948706a9151ab9138b791058b03c1ac8824bf9008d28538518eb8f65688f155e8eb86f0008ed8c38c18a38de8d98d78d68d48d285100284f8cc71f20e3228ac8558541aa86289886f27d03687000088788187c55a84813b8700002440008698678622ab2a900085e85c8588568548528502aa84b8451ae3b23ac3a63a039a3940004133433864be10b2b352952751752010d14052b20e03d7ce20b52641903c30f2ae35234f09f51d41914110b71e2770fc31e3b002645706d0016ca03771e1423b93b23a63943c70a520d1cb10610842200410c4183421791ac2b337d3743cb45551d75210910741271f51603d16e00352f52910900910d10b51c20d0a409f17416f17625131470221e3655d027c0014c24c64cc3c900034f00527d71e3aa3831413521791aa0703891aa17606d2740081fd34a0db5503831ad06e4247067653d33d13cd24156255e3551423613571ad4be3533435bd4b834d5b94b434948c2b87503aa13a00a3aa2ae1ad1aa0097651400711762680001ad27703d1714924c74c345f45b7653712284ff51b7403aa2b314045958b04e0093aa17827d48738006d0070cc0cb0ca0c90000a14ba4c05be0003f83946c027338614174014313e4594560002ca38e5c35ca5c65c409e0a14be32c00371e3ba3b00a407155c24724555b1c71c632074038f38931f13b27310c09f0b80b035b35706a06335427727559027b38b35203c48d00206d48a42724113c55635348727717317127527958948548158558f38137d1ae13f43036271e5d020a1751c32123de3c73d83d73d23cd3cc3cb5d000910948b27727927527b07149830932d2b22ab2a90a55bd5b90062af39420a5913554526bb2121ad0a209e3ba3b414200545a5c727d58a3825be55727a2472432b31ae14234e45313f13d27d5907874c132020a1ae17438958f5bf3835b37bb27948a3bd3aa2b30a107010b1075c559d3894b871e2b317348c3885c417516f4863bf5ca32717042b17310648e10b38a5c64cd3c317610e0a171b47b30f47a1b017907027c27527727b52324671b6c147b00638a17806b71f30e17805104e17a1ac38806c17800e00d00c0032740006c017516f48d00207017642700a06a17516f17317147a00238307131b06f03c1a81a427327942642330e0096c036035635a4c24cc0035173c271e00402731f32024624514013b13f13d24124345e45855c03675235b3550391af10910742400552632031f32c20a71f38713f13d14145345b35735534f4c34c14bb3be3bc03d7530007877532130073e900445620c10e00442500200510f00710d52a5280001421442f500617b27300731e00426836735434c5272ad2a75c334c30e0073aa10c10745720e20a0094bb1aa54a23f44700923f14303803703c13b3b700900a03b03d23f27f78613a27a35434e34334d3493534c04af4b94b54bf0a00003bd3b73b00a200524435200124500544600124224914503b7523424ae3771a91a71a51a334600309f3b67ba5be1ae1a71a51a31a935434b3660030a33c83bb3b53b13ab1b162800000513f14113b45134c1442b52a92a72ad2ab2b17bb0002b2210534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2108 then sym :: acc else
      let shift := 12 * (sym - 2108)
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

def fp5 (x : Fin 4 → Bool) : Bool := (65224 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 2, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 4 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x183135534634223e2417182ed03c46844703e83683583483383214347283134f34c34223f7172253420e483082f0005b23aa1ad0a571600b2b14b32b544982e82d82c2af4b282b82a1ae4bf8290a582817c21082717b20d17a20b179000212826,
  0x105384384245130484100035234c34683b13e03971b04e840a4130445005500034c34903c03a83e83d04113f04013d03f13b4c54462ed00034283c83b03d71983a03f13b4c54462ed03c83931d0392f313f46c83483814347383755d1a954e186,
  0x1850a4284d82a8288295bc3b42ac2aa2a82a61b00a573124634c10582f0005bc4b90a51ad73008014084c07f13d07e13b07d00083b84b00584a84984884784045884683f71b83e03d71900084534f34c34934634283c14403a14271c00584413b,
  0x184313b05384484145130484200035234c34683b85e00b2b54492af4b22b14b32b34b40007ba2ac2aa2a82a60a485d85c00f10b00e10900d10700c41228c00285b2e132d14682621385aa450e20094dd8578561af1071ad7304b83bcaef851830,
  0x127b49086427948f82927c17974708c17a86308717308617108516f08400086286125c35211b82f1ac0071ab739aef8511af11d85086084e82882a85f8295c23ba2ac2aa2a82a61b00a573a25a31e1192ae4d60005c24bf0a51ab73905513e005,
  0x101241729d31e0b53180a331209148a36d48435b47e34986da4610fa4508886a47a34051786986838738137b37717706b74f14d20c82714e21114f21315020b14c00086700f86610f01010b00e10900d10700c00086548c27200a27548d27748e,
  0x187403c10c86e03b10903a10703900010e87385c03c10b03b10903a1070394312df00285b2e100975000053532c32031a31410e00631f751004a4787086f4242c941e2b700032031f31a31410e0097502c142202810c86e01d10701b41d2af109,
  0x1b12af1a4d828a4ca4b88182f000388a4a0a57542c942502c87e87041e2b71090261070254222c031f75131b0ad00887d2df0052e032d0da4993943210bf31509b48736787c87ba4974f826873af086a00039438838738238137c37b377876875,
  0x13538988975851dc0005b22b3880896348756006895a5489248736787c87ba4934086187438325337d23d37a23139528a5bf2505b923a5b623038625d5d128734f1113490fb3460ef3762265c273a361148380247851a534b23aa88f5bc731850,
  0x18ab8aa8a9a4a8a84103b73c384e8a782a8a68988a58a48a38808a234e75b04414483d04113f04013d03f13b03e0001428a1000a4630e0424462ed0094da03c4768a089f23f472a58241473a5783134200689c89b3b10a5716a56a5589982a37d,
  0x10a54dea558c103c47682a8a0a5d23f472a582414738311ad8c044e71e4358a0006758a5814271c24171823f71734875634e75ba5c37a5902018be8bdaf48b98b84bf8b78b68b58b48b33d18b22b28b18b07548afaf3af189aa5906f8ae8ad8ac,
  0x18d28d18d006d3448c58cfa618cc8c48cba605b339c8c38c88c285d85088da56af189aa59a5f4ae0e58c7a5782957f4654463893432482408c687f03a0a475e4da00887d2df0052e032d08246533f8c58c48c38c24ae0e5826873342758a5eaf0,
  0x18c2a5ea558c782aa65af5a668a84ae0e557e1cb000a4a8dd83f33a8c736114834222485188fa5ea65a6484ea6382a82f03d4de8293891ad0a575f2e586d873a4610fa4518232c0d986a8a08db2451812431808da8d9a628d64983918d58d48d3,
  0x121010c8ef3187663c98ee88e38636f84e8ed58e1f882a3523178988ec48a0b60008eb8ea17709f06b03931f76543610e0048e98718e887086f8e78e68e541e2b08e4a683218e32128e28e146883383283523e75e8e08d68d2a678c409e8df75f,
  0x18f78f631f7658f58e28f431409a31a0ac8db8da8d98d58d4a61a6ba600a53f385088da514cc148af184e36033aa4c84ba6aa62879a668d38c18f327d8ea8f203900800606b76715d8f120b45a20d45b10886e01d10701b5212ab41d2aaa698f0,
  0x18ff03906d76b4163ba3c984e8ee82a8fe8988ed58e1f88a38808fc35376a7668f98f88f78f68f03188ef31e76940a3b43b784e8fd82a38035f8985881e68fa8a38808fc34d76824838035d8fb5881e68fa34c3055541984840a43187668f98f8,
  0x176e35da6e88ca598985881e68fa0004858eb8ff06b34d76d32190713c8e106f45a32a13f46d55f1b155d1aa2429061a4843a6d90584183190424683c14290335276c23290237a34d9015821d434673634d76835376a88aa59834898a6c8a98eb,
  0x18f591432c0d93220c74983918738e2af031a0ac31409a8f486a8db8da8d9a6248e37f8d58d48d3a5c76b8cf913a618c8a7591185d8cb91090f90e8caa740a53f3850af7a724cc148af684e36033aa6fa5fa65af58a88dda6390a83c909908039,
  0x11718f152a2d091b42702f10691a01220d15241729851b29931309247f34b9199025821d49013462f210b50a44a04613c83d47124491819513b05345130455530583e34d76d8f88f94840a48f68f791791648b36fa7658e1f88ed35276c247767,
  0x135577100592e84a84734e75ba7f922a7eaf492ba7d8c892885d927af3af689aa7ca7ba6a926925838a669248f3342a7789677000584913f92307713b076840922921a4176e9208bd91191f90e90da7aa79a6faf834391d9008a9a7787f09f76f,
  0x1342a771770a106d34977245994394294187110d0198e8a88a878e593d3201ac93c8a093ba8693893793693591692c3190a430f08993485e93347b343a858bba84a83a82a81930af3a7caf0a7ba6d83886a898a6ca803493422b3a771770a106d,
  0x120e10c10a945321773459943942941871a878f494459120035577110d0198e8a888e593d93c93b8a0a8aa869163190a430f08993693493347b34392ca898cc85e8c8af485d92ba82a81930927af3af684ea6fa78a6daf0925838a6686a8658f3,
  0x1a8a30f08947b343a483190a491686a8dba8c94a94993394848b94787a770a7e8608bc84d8bb9198baa8b92b93192a9464b38b58b48b376fa6b927b12af6a55a6fa5f925b138a88dda6686590a8c687f240774459943942941871a69a878f0210,
  0x113f46c5631b755d1a954e1868c08313422418c60a43557770ac31b2b09549538ce9429529518a58a483634f30b14147155719d950a7f2471ac94f92293792694e48d0be32177310d0198e88e5a8893d31409a480357a8d5851dc89734977293b,
  0x137709f3d05912004c1958777a6b927925af68a895783683713f46c13d46a55d1a954e1862407748afafaaf9a5f90baf834391d9008a9a4a23e7783e29568c335b3330a13a695590183691e88a3462f313d46aa558d2a6f03731d8a1a6a838837,
  0x146883383283523e77890b8dd8a1834a6390a87f95c0a491700487d2b000929c95341701131a0ac94295495b95a9518ce8eaa489529163130928f486a8a58a48db34f30a94994b92c9349339480392f3a62860a918ba944932a9092995992806b,
  0x10007ba23f1ac14213b0a477b4e220c95f4e920f4e591b94295b95a951247197935a6995e95d85785685d2ad2581a91182ab2412a723f1a71011a30ff2a922a1a50ea92793292b93192a946a92af3a4d554193a687ba23f1ac14213b0a177a8e1,
  0x121116352e2d952a2d05222b591b96842702f9538f594291495b95a9518732471b48e2af0967966a9796332613a85785685d2a724a2ad2372ab2622a926155f1af1a310a1a90f71a71221a5121a968c4a95a744c096196089b77aafba93885a55,
  0x177caef4c13d885fa534b23aa8308518280a477ba98b12a4d83617949182aa5f835832833a6a8de90a1ac14207023f77d4dd86da4630e0e28300a489b3ca09f3ac88e88baf988296a8778575178698684cc4c04bf4ba4b41ab77c96917520f171,
  0x15bc73138611d4c13d885fa538518280a4732a98b1282d82e82b82c1b196f96e96d96c8ae45700087f96b006895afc48736787b87ca493408618743802475bc73138912938311337d0fd37a0f13760e639514a82b82e82d82c38611d1ae0071ab,
  0x1a7d84e9287bb44409f3d09743b43ae1b01ae1ac1aa9734c078077c856aef4c13d885fa538510003c93bd3ba9723aa1b01ae1ac9713674860aa97089287ba5487ca4934086187437a0f13760e638024738912938311337d0fd39514a4b23aa830,
  0x178420d15251b299109012a69417298a9a21010c8ef3127852d042702f52b1718f187991ba9a21020c8ef10778410a962a993b84b80ff0003b73b497397611892b0a08b33ac4b50f70003ba3b19739751011a60071a50ea1a911892b1a30ff88e,
  0x11067888f98f88f78f68f03273233218ef31e78945e20e96945d10a91a78720b78621385a97997821010c8ef1067882c752916c8f187942502b20d45b00097821020a8ef10978700487810b45c10945a8f010c10620b78682745e20b45c87e107,
  0x197d37d97b31397c13a06d03c17378f18624076c14304a24718a54f2f384283190497b31323e90378e4618f120b45f10c78810778420d78a879a9a97a8ef21078b2be42302552716610678810d4608f097a2108ef20d78a2d952f17520c784968,
  0x117013a06d03c79300592e13d07713f07184792198200035b35734f83b13a9854768a0a5824147389f83123e03c9844768a014200593a849a9b3481dc84813f07194f983922982937a4178e35620992689fa6498194e9808de97f48d0bc97e000,
  0x197d98997b3218e398898798617006d13a79491846d24146c13e0058ea2451a484384455d32090584184235578ea9c35a21235620998d59638d98198c4930cc98b4870a816e98a78f8849847878ad8ac8ab8aa8a938f97d98997b321988987986,
  0x1a9e13a794a9d8dc3531f899494917709294a8de58f3719939349488f099299198937a97a8e398898710906d79532492694e48d0bc9708da9548a534f31245806d45205f14283d04813f06313d06245631a44a2f603c79317b99098f98e8a938f,
  0x1a6aa4842502b41e0218de8f039599299198937a97a8e331399810907023e797005a7f92e84a92284792ca6403978e98400099784534f34631323e03c79698a0c516f0cc48e38449238d593209597212357325996a413178ec2464f498403d4c5,
  0x11a81a297399d47214277d8de90a1ac07099c08214271f46533f03c79699458334b36021b3531f858f36f48a0b647e09235620959c3928db9261710cd99b98d99a8da9244923885923808d458a3658d5a5c79532c2e08f5a5f4309992c20092b8,
  0x14930cd9a79a69a58da4c713a8d53272d48ce9689529429a49a38789a28579a19a03c33b72b320e20c1ab87698617210a1088a29452117a085c45f99f943941a47a88a87a6993d00097894599e0071a71221a51214c07809743b43ae1b01ae1ac,
  0x194948b36f93b8d193806d371935af095d86095e85792a9328b992ba6858f9ab3bd3ba3b73b43b13aa31e9a88768750a17a285c45f1079aa95f7a017709a99b8d4a8d9a999ea6920f16c941a47857a879a03c39729a88761748a29453217a1388,
  0x18c4aa090e0003c99ab3bd97231e1ab09f7a386e45c10945a20a96917520f17187086f21116352e2d552a2cc41e2b05222b132613a9679654c63e79b39b25cb27e9b18a738f3889b03833644930cc98b4870a89af1770bea628d3a9f9ac3217a1,
  0x14c713a8ce8d999b3272d49528d49689a48cd9429a294d9a39a19a99b4878a4799e8578e69a03c39723212b39b69b594506b7a685c45f1079aa82716c94193ea478e621385a9799789459b47898f59148738e2af032613a967966a97963857a96,
  0x194934d1e6a8c9a496894899357f3449349b89339a29429599a39a1a4706b7a69b48e693b935a4895e85799da89aa8aa7aa6971afea94b14aa2a55aa1a5f99caf595c96b8de8659a03529989b70043217a70cd4923889a69a71770ac8da9a58d5,
  0x13449349b893300099138338037d37a37635232031a31427d98700606d7a891846d24146c13e83a07792135a21292e59638d9a79a54c713a4930d084a24719e9b984755630b98d92c90b98c85e8a14870ac8ce89c8db9523272d494a9943431cb,
  0x1afdaa2a55aa1a5f8e799c88231529f9a28e495c8de96b9a151d1598659a035232027d9b59ba2117a900994f98324719e9b993755630b92698d94e98c48d0be4870ac92c90b8db85e8a188489caf594a9943431cb94934d1e6a8c8de94899357f,
  0x106d7af87a37606d35e48d0bc4840a18f33808759bd0068da8d78d58d30009bc87698617206b7ab45f10c86e45c10945a99f8788f00089bb00699a8da1770bea628d58d3a5c7a88cd8ce9ae94d9529ad9a99a49ac99da89aa8aa7aa6971aa9aff,
  0x155719d9502471ac94f983a7f93792292c90b85e8a189c92634d1e69943431cb94e48d0be8db94994b94a9349b893399394857f3449aea89aa79adaa6aa98afa52b00878a4c8e789fa649ac8578988e48dea683523202b397c1ab1781720a1003,
  0x194541f7b186e45d10945b20c95f1635222b19659b25bf9bf3644870a820f17152a2cc96788d9b39bb84e9b1935a6982a9b08e485789898ba689ab9a810c1060a19be16f7b00ac9548a58ce9529a431b2b095394295b95195a83634f30b141471,
  0x1a8a84d95d95e92b93192a8b958f7a292887709f7a385799daa8971a94af7af2aabaaaa4ca4b99c96b8de95c86590a87f31e7b286e45d10945b9c593f93d9649c48999c39c21749c17b0870a699bb85786f0009ab3b12b32101ab8769c01708a2,
  0x19ae9158cb9c790f9108c4a95a744c096196089b3ca4be11a31e7b2873af085799daa897195c850b01afdaa2a55aa18828de96b0009989c60ab8d51747ab8ce9529a431b2b041f7b11770be2117a98d78d3a5c7af9bda9f9ac3217a73531f893b,
  0x14db1767449c98cca6b2ad2582ab2412a723f2a922aaa6aa9af3a598829c68dea5790a1aa9c80a17ba7979199024b20ee3122984160121080048e886f41e2b54182a39a39a151d15921078b96799c8f59148e28608cf9a79139668cea978cd963,
  0x1499399aad9ca8cfa619ae8cba605c496089b7baa98a93a55a4c8989c60a57bd0008eb1ae1781aa7be0018c703933a342224a6536114803d4de88f82f8c08511ac77f850b02aa2a59a648987538a98eb1ae1780a57bd000a4600785808886a009,
  0x117709bafcaad9ca8ce9648cd9ae8caa745c49608df7bd0a17c0b03a56a55a4c8989c61aa7be8a39980021ae7c1000a8a87795d31f11a95e85792a92b8b9a683ba3b43aa1ab0020a17c087d2df0052e0826873af032d0da86a0094db8db895afc,
  0x1a93af9aae8de9c68659d29d14d69d09ce9749722ae0a29281ab7c608817674400030e1789cf764879a97963857aa090e9749721ab0039ce73282d82e82b82c0a570c1ae4bf82a8299cd4b40a54df1ae7c182a8989c60009980022b37c2006895,
  0x1882a64aaf48409f8319098fc9d70cc9afa6249238d944a49377a5f17548459720d5911fb82938f3898620709d60da8dba548958929ca499399aad00039538998932d8760717c84df0a44b41ae7be1ab7c62af2229d59d49d39cf8e40027c28af,
  0x151d159a6859759134f3492ae2741aa86217114203c0032117ce034942a4742a2d48e68783262103201fe9dc00059759110c00327b7cd0019db0393049579da83683ea679d98bb9118c49629d890d850aa3a798fdab01415a213d56984b38035e,
  0x1911ab79c7ab6ab5aa0b06ab4a728792af4ac84e9bb8e9b05ab184bb048e4a638659e29e19c009f9ba1747cf57b13c8e19e030fab22f955719e5511902464bd2789df7cd9a327347e8649de9dd882a6496a8e9ab19a231529f9d12771fc8e49a1,
  0x10ab9c2a6898927c2749ba1757d017152a2cc20e96917552e2d53261ba9ea5623339e9a9e836844842ab231d55d1ac2464bd27b1fe3217a52117ce59638d8ba9e89e794e9e69dd9de4930cd9e59e49a69d79598d09d606b7abab99a7a75ab89d9,
  0x197e1727cf1757d09d69a7b089c7b0791eab4a79abbaba883ab18829d18e4753a809ed8f29ba1767d102010685c46010b45d10945b41e2b09c5a8893d31a1ec9ec98098c9eb959279486277485273483864a4b96aa699bb8e9ab106b3528e4487,
  0x1911abeabd9b2abc9c4a92b14a428998a7b05935af837d3538a68e4a6358e1f458b1eb5851d98c1a688ea9ef9be2797d448b9eb27348727548827748986427948a82927c0709ee0bc9445911fe32179e9ec9eb2791d9980a49352277482273480,
  0x1abaaf8a638f032027c2782762729ed1768a227a7d647d16e86348317348017147e9ee8849d182987f9f45699af9d117948f17748a8d79bd48c9f39f29f195831d55d1ac9f032179e84a93c849847a9b07137494992c48b36f83eac0a859d9abf,
  0x11ac94fa88983a7f9379228bd8b88b29f55911fe27a7d69bb93db16a7aaf387984e32179e8e9ab0ab1b1330f9f7900a8027c2782762729ed9f69be3157d731d92c8bdac08b8b0a8b255d1acb099f52464bd8afaf35911fb2af4ac84e27400a82a,
  0x1b168afa52b008e9ab0ab1b1330f9f7900a802442429ed1769f90a19be2467d91a993724000923f468836848a6d9228312462442421429f903c0373557d80099f823f46e1408e10769219204c63e75cb27e38f3895972103272d552f1759c5247,
  0x13809f55932055911fc2767d793c2467d9a86849a9ba7e83e90bb15a73af3ac5ab04479fdac49fcac327c2782729ed9ef0709be3497da0099fa23f4699f084a8479d99b28a78a658b1ec9a29a19b43201fe27a4bd9243889f29f19587d82af4ac,
  0x19219204c63e75cb27e38f38959720da7f9228bd8b88b29f55911fb2749df1da3157d72771d88d999b8d4584353a8d8973497dab1691eaa4af209f7d1ac59f4ab0ac68a1b04a639e29e19b79be2787db8e106f848982922a759b38b89b18b238b,
  0x18e98e79d18e496ba689e19d00707dd0099fa23f4699f084a8479d99b28a78a6a86849a9b83e9114b4a02a013532477d458b1eb5851d92787dbb16b1209f7d1ac5ab04479fd8ad8ac8aba009ffac39ed9b59ba06b7dc9fe5a316f5a21408e1076,
  0x198917a862a037095352df87932d7c88cfb088cbb078c39d59d49d30707dd850ab4a56a55ab0a9d87396a8788e99cf8e78e4a689e19d07de00694aa8c94994893348b94787a7dc860a91932a900a08b37d11ac79daa8b14aabac582aac7a4b96a,
  0x1a0413a7e4a67aca9d98ba8c4a969629e8b0688d88a84e9e79dd9de84ba6dac99e6aafac89e48a32469098fc1717e52f28d244a0469859f000035b35734f34683b9f903c03a13a7e44699f083413b4688311429f903ca040aa970afcaad9ca8f3,
  0x127b17a86217016e10c10a8bf7e81688f62107858f5877a9a31e31210c0020087e71b72400099b92431b156233323f46855630f9e98d289f8dc03732e955acb83135b35734f24603c13b7e6a051b79b92431b156233355630f9e98d29db955acb,
  0x18c4a969629e8b0688d88aacc9e79de9dd834ac99e6aafac89e48a327427290913a8fc1717ea7ab99b99a8d48d58f398917a862a0691a0261070114222c041629c0087e73131d299332220798197f97094931f1f687893458f3718f038b99137a,
  0x19d157e1c99dc8c0ac830e29397f4840a197ea68a0890913a90806d0091737ee1d9a0798027748297e1728637ecac69d19f482937d27486217016e07006d27a7ed00a86427948627748582927c27a2742720701757ec33f03c7e48c5aca9d98ba,
  0x12938658a3909a0900913a7ef50a87e24718310d03210903010701654b2ea4272d34192a68d23222079f09ec98598183e98090baca9139d98bb8cd9118bea9690f9629d8acd4af39caacaa3a569d484e8fd1415a43763448788a1834ac938035e,
  0x110b02241f2b831a1ec9ec24718354b2ea8be4af39c84198c9805b2a0b344ad48ee38637048a0b44870ab9c217498a7ee87857e1c99dc27a7ed1717ea9d78d2b0c985ad1ab99a7a75ad0a61ab79c7ab6acfa60a94af7a56acca64a4caceac830e,
  0x14272d39b8a6e9ea8fa9e934c3048788d28c19db2467e6acb9da13a7ef9d7b0cad1ab99a7a75ad0a61ab7ad8ad7b0db01afdacc8a1a6dac9864a5fa639d189830e293a68a0d862a0c0097f076c9faa0413c84c5218661070161090214192a6843,
  0x1adaad9ac9864a5faafac8000a0d862a0f00227a7f178e8bc8baa0a9e88ee9e78fe9e658e1f49e4a071707ed27b1c931229c41701110686e02257f75e41f2b83422ea10d0321090302771e131a19e55630fa0492d45806884944c04c241a0e183,
  0x19dc8c0ac8ae02742729098fc8ef1717f27e731378e9ea9e9a049dd8f98f731f1a6905ad48ee8fe58e1f48ba8d28f5a079e89db8772771fc9e7acb8c194e9e69de13a7ea2467e59e59e41707ed9d7b0ca03adfadeaddadcadbad8ad7b0daacb02,
  0x18d2b0c9dba03adf9a79aeadcadb9c79e3b0da7ab0e84bad9ac9a5f9dc8c0ac8957ae08ea862a0f8e17f33c98ee8ed8fe35231758e1f68ec31e7693191e49b8a6e8fa34c3048d29db9579da13a7ea2467e5a679d98c496285088eaa384bad9ac9,
  0x19aeadcadba969e3b0daacab4a51acca64a4caceac88c1ae0909a098ef2477f51a6905ad488e84e8ee82a8fe89858e1f6ae08ea8fc03931f7f43c98ed8ee3523173863708ec48a0b431e7691740063191e49bd9b8a6e8fa34c3049da9d71717f2,
  0x1ad7a95acd8738f5afbb0eadaa4884ea649dc82aa5fa639d127a7f1898000a0d862a0f00231e7f700583713d46a24076c83483190424623e14213e13a9033527f61985553058bb9d88fd38035f5881e491731f7f4a9c13b7f39598d0a03adfaca,
  0x191990210b50a9013467e413c83d5a4970949934a768ed3527f623f19355530583e8bb9d88fd38035f8f95881e49d71717f28f7917a9c13b7e69599d6ad2a060717c88cf8c59a7920913a75ab89d98cd9112477f532c2e08cb8c49c791f90f910,
  0x113b7e62477f58d0ad48ee8f58fe87758e1f69dc27a7f1ab991f9129109d996231e7f70097f0959ad19ae8bd8ceadb9e390ea60a94af7a7984b82aa5f89fa64898a638a3909a0c0021767f97e383223e7f600099784524614213a90313e7f87e8,
  0x12b37fa61b40562b4046213ff61f3fe61d3f90009e1a0c7fb2e032d7c88f58730094dba480707d286a1767f98cfb081ac79d8cbb07aa8affafd1af4b4885a55a4c8980037de9d10009e1a0c2b37fa46d242a0546c23f46b2451a413e7f8905a9c,
  0x143837634675244b06e43e61b40562b4046213ff61f3fe61d3f90001ac1aa0a47877fc79d885aa87bb4440a33cd3bca16a15a14ae1a113f46233f530e2926253f60064323422ec6273f71ad455a1003a4383763461af45775244b06e43e7867c3,
  0x11ad86216e0a113d7ff5a214083a5698349d183117814213e13a16f7fe79d1af4b4aa8b141b1a1cae2a1aa197fca180a4a174571ae79d8859759767bb4440a33cd3bca16a15a14ae1a113f46233f530e2926253f60064323422ec6273f7a1003a,
  0x1ac327a1ad8629f90a113a801470242a0546f23f46e89f9f883124603c14180087a37606d34c9e59e41708637ec9bd9d69a79ae9a59ad956a1f996a1e92c9f4ac0a1dac2a84919ae3ac1a81afe91eaa4b00b05af88619d1a6345f07790700027a,
  0x1a81aa590caa4a8fb0f883af8861a6397f4840a100027a1ad8621409ef1738050069ee17974717b990440a8c94a07137494993394893400038638037a27e27c27a27206d8043884930cda5c34c9e400038f37a8751718027ff9f016f7fe834143,
  0x19a79a595699695595716f0c348e37f9135c63de4c3131357325b0ba1daf49198bea83a7dafeaaca52b00b05af8861a639950009099c08a213b80606f98213a80191292d9b39229b18bd9b08b88d18b292c06d35e3897aeac0a1dac2a84ae3ac1,
  0x171a45b07145906a13e80113b806173805a5c80414180027b4509f4071a28a2744f24744eb0ba858bba849198bea83a82a81afe3bea26a16a25ae1a24ae4a1aa22a2196ca209fdac4a009ffac39099ef71f8078029a699a8d58ce9528a434f30a,
  0x18d3a9fa1fa1e45906a8d992c8d485e8bc8cd8ba92b94d9290a08df71690caa488ba50a5589782aac734971a787ac49fcac35b234c9099c089603c13f8089c10c38d78d948e37f8d38d49139ae8cd5c63de9ad94d4c3131a1f897357325a1e349,
  0x1878a6348a0b48f027ca2913e13a9ef07006b17580b7898f587700379e8f032732332131e8e300880a2073231b459238055f327b0b913b0a5c63deb0990c88ea8fb0faf8a634c313100045b27b8ea8a23568090719829129b39b19b098b9af8d7,
  0x131318a55630b35680993c99654f2f19d98a09fa45f07745a07044a046a049b2a863201fe924a9fa1fa1e9079f08495bf9bf364a9b31f1f658f36f9eb2794862774852754844870ab9119c48999c39c2b0ba85a5bae5a82a92a7ab12a59abab13,
  0x19de9e517086380b16f7fe13f80813b80692c9f485ea1dae6a5b8ccae5a7d9308b98afaf3a59ac78a1b0486171f807143ac39099f689617280c91a02610d01410b0131070114222c041629c00880a3262105963899ea9a79a531a19e55e326956,
  0x196c8aea2b9fb9099ef17680e3259959128368489b383e9229b19b09119c48999c3a7e8ba8bd1415a497f97e90bac29298b85c5a2a7ae17280ca1d84d8ccae5abc9308b9a73a5aa72b0fae7b04a638610009099f689680d376a9fa1fa1e9079f0,
  0x1a658c03c8a30ae4a2fac48aa9fb0a51ad8104db86d007a2e80786b30e7c59c90707d29d117680e8cc5b38b48b37fb0037deaf9aae881a17a57a189c880f00694aa8c94994893348b94787a80da1d861a89aa7aa6aa93bba25a2da24ae4a1aa2c,
  0x13f56253f66273f730e2923422ec3763466294163ba3cd00643203a43806e43e0a2444a1075244b78644c61b40562b4046213ff61f3fe61d3f9000a3177f1ad810885850b02a420001ae0a57ba81114836033a8d28c734222485103d4de88f82f,
  0x19ee0a581127d7b39f4b0896ba34b07abaa5fae8b06b02ae9a3509f8172e586d96687386b8c410fa450e20037c48c38578c2a98a93b10a57a360a44af81674727d491ae8a35a3477e0714df1ae8110a480f1794511ab453a107bba33a323f4623,
  0x17b3a34abaa5fae8b01afdb10865a3538981900694994a94b934948933884ae800038638037a1789c006d8180c39af8d748e3849441734825932055911fc2769df1f69d62791f458f3719139a7949934959a0690f9c7a764be11a31e7a31aa80f,
  0x127d7b3a3409f3d15c5a2a8199cda5fae83c2a3aa16a15a14ae1a24a39ae2a38868a379df1fe2771fc2751fb9242791f43217a6a5c8189bd58f7a231f11a86091984dabd0027c09469310a08b38179f493595e4af8161aa80f0a58119ee96b27d,
  0x1a3b000a3c4df1ae811a377bba33a3b9bf7df17709b8ca9cb9ae8cd9649e3acd8c39d59d49d39cf95e4af816aeba9daeaa93b10a369c881b0a117281893395991906b7a692b9469ee935963a8995e8b89320027c09318b91aa80f0a08df81196b,
  0x17fd55d31e1ad0fa3550c134909d9ca9cb9ae8cd9e390eacda99a40a0ba2808a3432e68a09f845806ba3f8a19842431a32411a223f1a113f06313d06213b06155a314456313aedaecaaea6daea3b0a3da39ae2a3335334d31803781e80f1ab81b,
  0x106213b06155a314456313a4181f3610dc4993993520b748a374a768cf4be11a3550c19ca9ae9e396390e8cb31e7a3a997c0a3eb11af5a32afbb0eb10a3600282071f46533a98423f1a855d320aeda37834a3200036035432103981f1243219ed,
  0x118c5512fc34909d9cba8d9a999e935857ab281e3520b734c0a534208a48a3744843629c995da898cc92aaa69309288e49ce002820a3eb11a5d8dcaeab0eb10865a363218211ad55d31e8a09f845806ba3f2431a32411a298423f1a113f06313d,
  0x11808e08d68a19842451ab23f1a855d320ab281e3550c13520b734c0a59ca48a3744843629ae95da899ad92aaa68e49ac34208a9c98cc9309289ce002820321821a3eb11a5d8dcaeab0eb10865a368221819502471822431808e08d68a198423f,
  0x135a48009d8cd911acda99823a171ab822b11ae888b0a3ae2a33825a2808a8cc8be9308b9a171ab822b11ae83abae4a330a1823009247182243
]

def certLeftp5 : ℕ := 0xb15b09afdaf5af2aebae9ab0a51ad5ad2ac0abea92a61a60aaca5fab3aa3a93aa4a42aa4aa5a72a54a73a8fa59a64a52a70a64a5ba50a50a4ea48a43a3ba3ca379cd8afa31a328a18bc92b96e8cc96ea12a088c59129ae8ce8c484b8349109e38ca850a0a9598d0a069d99628c090d84e95791282a8988848849ee8ab9fb8bb92a90b84d8be93293182a8649208ce91f90e8ca88d9d18398e79cd8c08829cb90c89a8c89309758cc93193088e88c88582a90d9ad99588298584097789b8af96491096291e88b8b991994688a89a94d94b93293584d93f8e69398608ba92b92a92986884885e92990b8a18af84e8828c69158bd8c98af88a88788982a8fb83490085d8348788688c58de8a18dc8818d78cd8c988384f89f8bf8ba88c82a89d86584f84e89389088d88b84f88888684e88488287f87a87787186b85885485284e83f5b20054dc3ab81d81c3bc0a341381a1ab0708150008138123ab78771f3af17b7533891ad47b1773bc3b53ab62827f17b44712631c3470a36282b27871aa7fd3bb3b63b53b03af62844a00854a1ad09f3763c909f27b00a7e92417e37df5b937d27d14317178714300046a13e4711430a13777d53885c44c100509e7d21aa1da00a1b332a3a523234c0bb08e3d11ad17845227b5a358645030a0531103b77cb7ca39e2273471787c70037c57c47c336c35a37e3470a43e37b30083b135209916f1723830037ae3837aa00319d35f07017a0a17a53de3c327337f0062683d51243bf20a0f81ab27e0063e710e4622b11634be45979e79d7980980ab00317835732e06f1d434d38b3867871457531ee3690c317337d27d1781747927901a93253843570c509838923e34631f0003213237827813bd0a23b177f0066287bb17b06f77e44a20d03412f14510e0f81243be5c409e2110e310477951f50900235505a13c0763690203c34f40091aa37b3b10a109f08e0b434c06c3a700337b00800416b1591582c329f19000018f18e76931d2f929337035e3cb3b939e41305d06a0013ca3b83a60033a12000e437713d31c32e13c3e242a1432404591092322437690b63c92e52731310fa3d93da3d03ac4232ed27d1780700692453173550393a50f075309f37124806d3b71060281682bc2bd0000be38909f00871e00525e11c1a627d1ad4320182922c229e28c31576413b17f0a545276043b0060a80990bc0bb2eb36435237600100233f28925223c2273ec3bf3ad4bf2e61ad1473eb00339d44e75d06d0e512611c1060f039d3d54b94b35b30a009f2681af0a541c78724914503b75300075c2523651ee1102b306b75900943d4754747580a144723c4580fa06b0aa0bd0ba0973c63b471641641040a4033fd4aa4ab4a84a944844244144b4551ad07000400337935506b43743643517806e75375202c02b02302010b00028c29144f41300074e00474d44317517674425e3ce73673210d00510f00730e4530071441431421413f342f3f843124813f71f05a04f06930a0363520460642f23162f803971a14123e14213d0372ec46f00546b43c46946e7523a14d74af4ae4b14b044c78670c20f709
def certRightp5 : ℕ := 0xb0bb0aaa48a1a52aeea8ea42a52ad6ad392cac2ac19ae9e3850ab0a6aaa4aa4aaca8f850946aa3892a94a52a8ea78a73a71a5d8bca5aa51a4f879a44a3ca3ea3ba37a3284e88288390b8bea238bea1ba13000a069a78bd9d98cd88a84e9c790e9628c98bc9d69f4a039ae9e38838c984b9959208dc8819cd86484e98f9008bc92b85e8bb8ba92b92a8e99cd8c59ae8c49109e38af8dc03893582a9d19cd9cc91e88584e9469769199328b98af88d84f8c89629ae9558848d293600009e85096591f8ca85088d92984d93188c84f8cd94c8cc93886094093e93a8bc84d8cc93293192f92d92c92a84e82a91e88b8a191c86091290d90c88b88688890b84d89f1438c88828794138d08c084b8348c08d88ce8ca88485088206a8bb88e84e89e86788b89a89489188e88c88a88988788582a88388006c87887286c85985585384f03639e14003d4031780a542a3f88120700000001798127537bb42f44c43540a7c344b2682723477444234163fd3f87c34434414c135507144844744c7c30001ac41c41641040a4033fd71e09f17f2b30a42274bf1762b327806b00923f0713b123c43b7c700675943b45524114024528c1763892733762683d513c0a11771ad31427a32255e4b35b637a48d47e5c40001aa05a00a14113f71f03745034e4b916f2750a15b237600027d0a447b09f2b248748148d47a1785ca07020c4b437d48100617625206b17338920b0702455890a11ab1782104c24ba5c738b16e3885c44c13c34594b52b338e1705ca4bb10d31b5230001073151aa23f17317575227d75235b45b34758338f38944244b43c34e58a48f00638331323e17603714324145a59258448f48138b27d35232143671e71e1a31a90000a43b70a517244843144c4421af75300842b32232c31a3143204ba3d03d100830f3191ad10d10b06c1264534c745f48641f5be1092442435905b817316f17117547f3705b700848c20a10620d21120f52851c31400224524300555c55000948b4855c35bd5b345514113f0364bf4b94b30a00a53544af59006a45845e35a4c63c276027d20b00437b00931831f5c300938a3563484c25c64c04b43be03d0001ad09f45900955b35703c5b74b275d1ad3865bc09f5bd4b810d21142352700432000017820e0000085c24be55a2b324771f10b00742441830f31b00300524100375334303b17616f17517317154a48648048c03806a03d39438237c3775d05be5b82b203723e3604cc09e0a171f14300234335435334d3474af4c03ca3b83a639e0035c54bf7323bc44144b43d43c43b4523885bf38358b4bb0000a14472462492452431430030a35b97874b509e17317516f1714bb4b55b23bb3b63b53b03af2ab2ad2a72a91b117b06f78775327d17810a00048d48100221310f00717a07017743010b10910d10700400800300571f74e74d51710c41327f00617847b3874be0391af00400043743643571f1aa1a91a71a51a34cd3c83ab62838100546413b14113d45231c35513d14144b45744c00113f00524014400500103b14113a13f14513d1410004ae2b02a92a72ad2ab7bb0002b2008534

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2086 then sym :: acc else
      let shift := 12 * (sym - 2086)
      let a := (certLeftp5 >>> shift) &&& 4095
      let b := (certRightp5 >>> shift) &&& 4095
      expandp5 steps a (expandp5 steps b acc)

def unpackp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp5 5 (w &&& 4095) (unpackp5 steps (w >>> 12) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4294766720 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 3, by decide +kernel⟩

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
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp3 s depp3 nonconstant rotated
  cases b
  · rw [eqp3_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp3_true] at reduced
    have := lowerp5 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446720850804654080 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 18, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_true : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y true)) = fp3 := by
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
      permutedp2 (Fin.snoc y true) ≠ permutedp2 (Fin.snoc y' true) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 true 6
    depp2 nonconstant rotated
  rw [eqp2_true] at reduced
  have := lowerp3 6 reduced
  omega

def fp6 (x : Fin 6 → Bool) : Bool := (18446725248851165184 : ℕ).testBit (tableIndex x)

def permp6 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp6 (x : Fin 6 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 6 → Bool,
    permutedp6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp6 x :=
  ⟨wordInput 18, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 5 → Bool => permutedp6 (Fin.snoc y true)) = fp3 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 6 fp6 s) : 8 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 6 fp6 7 :=
    widen h (by omega)
  have rotated : HasCircuitSize 6 permutedp6 7 :=
    Rename.relabel_size permp6 fp6 7 enlarged
  have nonconstant : ∃ y y' : Fin 5 → Bool,
      permutedp6 (Fin.snoc y true) ≠ permutedp6 (Fin.snoc y' true) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp6 true 6
    depp6 nonconstant rotated
  rw [eqp6_true] at reduced
  have := lowerp3 6 reduced
  omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366919987019972318425395452968960 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 42, by decide +kernel⟩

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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp6 k reduced
    omega

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [14, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_105525__k10

theorem PEqualNP.Outside.V_meta_105525__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919987019972318425395452968960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919987019972318425395452968960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_105525__k10.upper, PEqualNP.Outside.V_meta_105525__k10.lowerp1⟩
