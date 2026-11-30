import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109032__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (64704 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 3 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x100d79732de000177abd4668c47f0fd1f83ec658ca1920cc1b1fa0031a20306780b19a028658096445800025a32c650c90d2012fcd56de23feab2f0800bbc7f0fd1f83ec1b2f00d7330018cb8d632a354c98d400066a043eb,
  0x11a400c6880c19e02c6680a196024005fa048cd8c30cebf20a06581d67463d9a97f00400068a7e012fcc02981bf09b44926e1357defb5f52661f6fa12f0e57cdcd21bbe4e44ff667bdf99af65ebbd57a5fe0c8bd179ef3198,
  0x1c069b8e7e02c03801398000da4e5fd85720401082a9239801ce58dc39236ce38da38a365b49d1838698808481fe11db09bfbf60d4d0eafbf8a814c28d1f80e9aa3fa3c77ec1a9a16e4189aa831000aa94683a0703f5fb80d,
  0x12662a8988a925e2a1c31f0272fedd2a30c0b7a735323c0e1b6ef3fe00e725481c751e715471cb52273549104c0c0d0808331fe0c9aa3fa1fafdd4c88b5422754606f726831cda1e076b2d558af74a8c1c31f0c0b9a6f4cbe,
  0x1c1e008349f57181cb025eac1c1af06e6dc168c65da3297a8cd2d15f51869c0325b0709865fa3457c7bebd26db589b8352679829125ca4096e8ee5aa369668d40060a3399b0acc087d69e456a5a0da025655e5bc79ac9a8ab,
  0x136d0bce4c2736f7f14f2965243f01d03780a151b41cecdc6b5ad038000a854903a0703f6021ac6b40e07e6065164054466e35d08870e681fea1afe2922080eb089febde19d0b39b130e403ededbd783835e0dcdb84042392,
  0x1c4ca7c9e625c497933ea610ef7e33e67bcf59e73c677ced99f08675d739cb38e705429b83483a80e0ac695f905032c138001a033b0980738ea3ce6a922080107f839206140808413963e0e48e938a39f37b5b35ad9ce435f,
  0x1c520d48200420e0dc818342020cc7f8321fa0c40025ac517e4078cb01cca4b2e6c31f84c68b0cbef7ce3394d54a75c67af66da1707f60651a728039cd2007247f1c51f98448285886073c808566d073b374051fb01357e27,
  0x181cfd0cba7ac4a6553c9934f17e335e81d019ff16677ced7c2f9defc219d75ce2bc559fb384668c419867c0dbf203c6580e6525973618fc2600139a601a43400400619d031471c400e71d479c952072d489cd5257fefe03a,
  0x13329f8cba7d32a9f0c9a7b1a1032fbdf319f0363394d54a75db685b8c651316aa18080dcdb03b3517f713e2651a46314625c49a1f3ea610efa1b42e81d019ff42683d0513cf6df0bded781fe10cebae73962acfd9c0330fd,
  0x10766a001000c5dabf13e2653e4f14691800a60714625c497933ea6d125a1b42e81d019ff42683d0513cf6df07f8321fb8c3d117b16562fc359cf39671ce03f0349998209f8cc00632e9f4caa7c3269eef2800af402317006,
  0x12891890de2889e7b6f139b1357e35967acf39e33be76ccfa22f6e8cd17a2b588694dd045760cc00633d7b0fe008405449c800e734791cb1e27147742837a32c0e903092d80de6308b48273740566a5ff08b931118a533975,
  0x101e32c073298258bb12df8bcb99530877c119ef3d679cf0666086774dd0473b6671fb03af7e88d738af1567ece18c46619600c6545b99316cff8c3bf12c8008000052ca00137a6033466004006653048d403a80ea348c2a0,
  0x11018a757ea0cf9aef2769cd37a6b3ae69bd7ae9328fc19e0ea0a8562000107f85c206125b41ce6d875db01bcd2ea80a22a429b6b724647c8da5b4ae94d27a4b48eb3d1da370beb12083f31900632e9e8caa793269e0675f9,
  0x182e0108284b2021207f847206195b09c46e67a01d415d2f95b126a4cab88f5de54d79816f7669d74994678fc82ca18e300739a3b0e28e71fc010e58f8206140808413923a6179c96ce721af9b684e6df135fb8b27f719390,
  0x16e418afeaa0288aab2e648c8f91b4b695d29a4f2de5ac79a4759e59cb18d746e17d62a4b2b9bc6c211b371b66bc0fc1d9e86e41887e416c4d164feb90100990b732c02b7f718656d419f35de54d79816f7669bd7ae8028cf,
  0x127918507b981249b0c0e6c2eaff0643f71878bb57e24bc99f6fbe08cab88f5debcccd7b16565ed7a020ccc1a0ca408021010903fc23b733d041425b61389a5f2b624d4995711ebbca9af302deecd3ae87e03b8330101d9e8,
  0x101033e0e0e58466bb13e60cbf788ffe45d5dab7566abd55aa7546a7d4d97b5e9cd06e9860da8939001ce58f82018182842f392d9ce41cd1ca714700ff07308cd735b35b7ef08e32c520ee0ce57c4f9832fa6081833e0ba9f,
  0x136ed7cdb42335cd6cd69cd8377ef08e32c5395f13e60cbe73f01601c0192323e46c8babb56eacd57aab54ea8d4fa9b2f6bd52c9841d41d4f4658031954f264d3c199835796bde61c89a574a693d25a4759e8ed1b8af0ae6d,
  0x14c85bdfa0bd32c01b2b9951a064c67e2780465330664cbe00cc7a6081984cccc1a19f07317697c49a1f3edf7af798f31645d5dab7566abd55aa7546a7d4d8bf0d6bd011078039cb51a72474902008404209c51c03fc1cc27,
  0x200c6582c19a08c6882a19e0a5a09a066e6399d99701107af25f74dc2693c0acc11aedd2228c9da71cd2168b5acf2ce58c6ba3715e15cdb080021050963fc201030764041d361388d78dd35a3620ea0ee268b27f5c8080
]

def certLeftp4 : ℕ := 0x358eb7d6bad3586a2d11a7f4ee98d1f9ef36e73cd190f20e3fc7b8ef1ce38c6d8d30be08c9b92f18de2c5994727e4cc95842f0e49c6191321640c7d8f31d60fc6f8d719e1bc3385f0ae0bbc9822fb61ec3b7c711621c3f80ef1623bc17d7105f4be5872f761ac3185b01e07bfd84b06609bed79b025fdbe17b6f18004cc7fc9b1f40eeb1436dad8d91996e2d6830558442292905009792c10e8810fa1740a8114f200af67fc9b1393f24c4fd9fd3ee4d63339e8c5169c913325eb59692ca0db0520993259303c008a02761ae04c082424a8b026d54e4e09291b234844ff9f6592b155f86d4064ee5f32380c0de01c020ccffa5f000802ffc01a7100040d2c243bbe41c1cdad4cc995325ac002fd86686e14601448073448840fa9ec0049512724947c8e51a26b4d49693025f4bc021363f2
def certRightp4 : ℕ := 0x352eb8d6da6568ea3d439ef4f66ad2188f44e74bff91321640c7d8f31d60fc6f8d72ede2c9d93325624ca794b2864dc978c70760abfd91721e41c7f8f71de39c718db1a2d1c358630b610bcb7e311df4be5872f05f5c41836f1e08bed88b10e1fc3d87705e1bc3385f0ae14bfe0d301804c117a2f6dfebe37baf20044e222138c5571890d1c95610e8a600a581faaa93346c3f27ecfe9f726b199cf4628b4e480026d0109c5538057e45205014025e4b043a2043e85d02c138050052a24e4860d4332984863441a1317fc9ac82b55526a5c04dad3fe7f4fd9f93ef1862cc554928f91ca347fc9b135bff676004e39334081b5353ff25f77c0057b7ec0116e2ca4b499932a6439e41c1c80006cc8c01a5b4e44d89a93173ce65c6b870d0b59692d1592b155f93b0d72f8cd8d300e80101939

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp4 >>> shift) &&& 2047
      let b := (certRightp4 >>> shift) &&& 2047
      expandp4 steps a (expandp4 steps b acc)

def unpackp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp4 4 (w &&& 2047) (unpackp4 steps (w >>> 11) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp4 rowsp4 rowBoundp4 unsatp4

def fp5 (x : Fin 4 → Bool) : Bool := (64712 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 2, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x1314022f89b40066a2f85efbdd7b49cc3c26a294978a22662489887fbd99a2f4b874517a333e66ccb786f0000bbd169febf63f87e8fc1f632c650c90d20cc0183643d01080d5b2015ee7fd7b000bbc7f0fd1f83ec1b09cc3c,
  0x10703fc1b8fd06cd50ea66abeaa34e303a06b118ece693a8d541b0fc0083fd6841d1e84156c9035aa405695f3b5aaac0029251a0e81c1c788a034690031a20306780b19a028658090017c8018d101833c058cd01432c04b22,
  0x18921c3001055b8730039cb25c724969c525640c388ff0de3f43737343f0ed1066988c71e22aab188a4c4728c0f6e953ab8d47e0ed8adffbfd9b3359cfbf77eafcabd0001b6fc00739ab70e2ad8392b68e5adb2097dc1c901,
  0x132e320ca8c7326319f5188009824c1a5a0f20258a5edd2f7fef15e1cd79c003aa8af7126fc4bd4f19bc36a8d8940149d87dd2f7fd5fe014ed2ed3ba5a3137e09babb00ca9659a84982a0e5ca7f96e9fa5aa7a0012f036d7b,
  0x1c2978b35e73c1f7b49d87dd2efae266982718446519ac14324cb8c832a31cc98c6000fae2660a19265c6419518e64c633ea31184004b1400660f038075509683ce0fbdba5effdf8bc57865f67155783146c4acdf82f050c9,
  0x17ec6b0c9abfc3d8773aa43bcf872f25e2cd79c1c8095c1e990d0b3b058cdc13b2f03acb00c6764de99f0d005c320cc67618062344150cd050d04e9b373829e060e177489b70b67545002000007550014c40033069683ce74,
  0x13f0d68f3000532a4c83623c4ac187e004c4840d84800394720e2106c460ee2b0386a876c1d2d3c017cc81ad6beaa333be2159e3f8020fd6557cc82ad8206b5080ad1c11880e60cd38b1407561f32e39a011c77fc6f8cc8dd,
  0x1bec7156c1c75b27256d1cb5b6d541d5f551896882c615a2402fbad438801f35621beaa30e61ca38d9de2f1fd6c21487e62808cd68f59035af89f3c0353f30a4894232097d54ca93c460e8e5c5d0083f42910308e40423360,
  0x1cde9cd33a6133466316ac432c018caac3326b0b03e2033002316609384014c7b3b05ac9807e2bcf401cc96204e6978cc0ca01033a322c8330018cbac732ab18c9ac5c0f8800462a5ab9e5695f3beb9df14adc39801c1d9db,
  0x13e58ab39e27c199ef078353cda61afb5a51896b19137074a4e340d732c018c9ac07ea688caac1c579f316e2cc0f9eb0780734800139a6f4ce99130937c6319c01e2c1a38c152e7b4b660c6983019a0b46581d674709971a7,
  0x164e63df5c4cbe58813225e33033b1edf13698e1fe0e2c6e0013626101001b1e1425207871dc201ff8e92f18f64c03c6663902aca0cd67cc718dccc467c6d87b0be8072290b0ee7fc679d5225e7c39853336998b0552fe296,
  0x1415a1cf92972a9165221971a4fc0cb686d0b8d6f7e36c83903345e9d088e31f2938d0da43135e09ad6c235e7c2979b41e65cd7a0b40e7bc1983c1db08d30a312d6323904dc80c6b030cb4d08ca0078ab17a5b31033407e13,
  0x10cedb109e8740991f235efc6d90722e2a8cc9a630a56cd17a627a29cf77a2f80674c979f4668bd07997451055b9a2744681c1ee7c5c6986cf8c89b83a4e51b0138ca00633560e1f3263919b1b97fc6eb0bb9a4c118cb72a1,
  0x1bcba0f3ee89d1183dc8095ced8c8e51c83884df11a658dc0c069618058334168001a03399dc6d58387f159931b432c0e9971a4fd8d432e34efc0cb686d0ba02f6640c918f94c9f8526799b08556b611f3cc6bc423fc340fd,
  0x1c4379f45e99c53a2703dad55783f3de0cd21a3ce568e5191c233e3c00e692f7e17d00e652a67fc679d52b5e7c28b4729651ca180738e4fd1a9cd3261a8c31bcaa2963e716521036c9b15a1310dc4b93325e4ac939d521de7,
  0x1c61a35009cad1c19f18c7207ed60f2100beec24002903959571103b8e200316e3dd0b8d72063e52679af75efc837b2f5de9d0892b242993f1a1d026468c31bd32c6e38ab51b08556b611d3946c076c25b305ccf31ace645e,
  0x1cd77db3c62ace60272de5ac9d84b47e8e3951cd6b6795a6720039c58a07347fc213c20db26c71cb38ef1d62b4bd1933e62dc4b8bb0f617c99a0325df0c3b85b25634c6792746614bcb9fb45629bf97db3c62cb5b9632be56,
  0x15a6720039c522c402fb85c39a3fe17a056ce812109e106d93638e25cb38ef1d25e31ec98078ccc720572332833586630a54c20e6053e384d91a71b9988e58a74964cc6b92f3fe4ac679272f65dcb8a32385e7c2979b48e65,
  0x1c440ee3b071cbedcd1262407517725e495546032646c4dd92aff691bc07248568984e42efaa013979dc33c750e397db9a24c480ea2eaaa30193325c6c4dd92b24e754639d2f2e9939242b44c2721782efaa013979ddc5c74,
  0x132da1b42e35c818f9499e70699363b03740a72485646bdf8db22c614ad9a227a29d091d720b8b8e90b88cc2922509c85c232097cce5473bcfa2f41e7dd27a0b40809cb796b27612d1fa3a3bdf7073891aa1db000a30e4655,
  0x14d2e7c5c273385a1882c61c5d91b1b659c83916f84614ad7aa29a32bd313d14e11d2979332e8ad26cee36e081a38c346b6c6be804cc13719c0e8040698f0b070f8ccc30074c98da65c69dfb1a8bdd7b0cb8d2c90a64fcbf0,
  0x1398caa109e1cb38ef1d25e8c98af3e6270067081aa13d2587b23e7fc3b19932e758f03f23be2ebe179f46614bcb997456936771b6d6e61cad8c346b6c6bf983118ce0758c63cc771fe0f87e8596b2781b3a04cd284f23c66,
  0x18c31e9fb8ddc5d7c308de5d15a4f39e0f7f838b1be766ced833003a0106663d8083febd900af7271135c307a4b462403469bdee652a635c679d52b667cd87dd769f95dc7ed779fd5e080d5b4bece393f46999c351863d0ff,
  0x18f8dc83736d0ced982cb610a4d7825b5506c3f23be74cfba5717e0fc177cb31e60c471f63c8cfcc51ef078006d8d9db035fcc188c0403a8f90f433a4ac90a64fc687409918fbaed3f2bb8fdaef3fabc0cb8e132a344c98d0,
  0x1d2d9af4467ac1edc837b6d0d0d601f35506f9d900e531fe020334808dace8e168600e64b1562cc409cd3225ec631fcc046c4dcaad1265ecbb971461dbcecdcdaa2dd57c8043503b8fd8fd3765d8da6032e2ab448a30ed83a,
  0x14ce9852f61a7e1204829cc681088f38ce006334168cb04592d9d1c266a6ca2a23c0057c4da38d11698634bfc1c46623fe1e73c9a71b5ef8ce5dd52a13d0e78148e64465906f55ebbd38baf45f00771faf3e11bfda52f267e,
  0x17168c22914252078334a13c2f91f1adeec3d85a33265c678d30e8669000ee3f3720dedb43435807cd541be14c4d81f178fe8fb9d30e5e5d33a571760f647a3f29c82c720546680f6506699398fcf59f003992c7183c0026f,
  0x126f20c002d7596b149d1380cf21039a78182dce3f3a44da0e96e65ecba73003e5c38ab60e3ad9392b68e5adb519185aa83a20920af85fe400c02fb611bceaff00e71c9fa349c13790713b080ca8c98b467e621a6fc240e41,
  0x13b52fd3cd7a56e0e155abe4576b15c06a5632cd424c15072e53fcb74fd2d53d000bbf218029331244d45292f1444c43fdeabd77a742484d2999b3f5e1bcf9f49bc83cec4e2ef4851124c8029351384c45a92f1698cf1a61d,
  0x2020fbaf23f2bccfdaf43fabd4ffaf6402bdc9c485406adaefc86ced2213bcba4ec968c4cbd4f001952a8c
]

def certLeftp5 : ℕ := 0x33ee72cdb913045e6c4d7bafee12ca988b0de1cbcb782f9e08c878f71e63fbfb82309e35c6978ef0610c5d8ab14626c4586f0adfec2781b06e07c0d813015e2bf97cefa5eabcd792f14534b4664699370080091493900f5eca119b1a634482201208b29622bfaf61b41d95c2949291c15c2ee5989caf706e00041a3c0ce52a3546946020c679961a625445a4946e734cc57b3146263346500718e31101002aba2e3081fc3f22957a00c2e13229e000022270cb15e96c34a98552c8e2680057777ed69da89666401ab75540003c0770ec1d65f004458a89412b820e0e6d6c47206ac2d603555f10c0287a14e27402a4e4aa90d18802456a4d46a884fa9e55aaa4
def certRightp5 : ℕ := 0x33f06dcdd78afe61cbf985ef286dc0d94f27611bcd912fe62606990b16068bc98ab03deec2d7f6f1619c5f84c815f32081b4335e7c1184b0760864781701dfdbc17d81b5ebbcf796f19420011955ba0120419834c4e31462548ab7554aa48325a26ea4d46a8256eaec00a9852516a2a45b548a7d469390020092fb8c005154029998a6e28018037e2995303927188040446301201c018cf198344e380406c0e41a9012083f8e48003289c9cf2d68964dc658034dce68012d21a712dc3804af6a915c0390da018005ad33710c9a9332624bd3c90070cb71625df560abd5713900873c0000120ec8c0025b4da9989b392732e45c58680d6b45652c9586afc9dcbe

def expandp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp5 >>> shift) &&& 2047
      let b := (certRightp5 >>> shift) &&& 2047
      expandp5 steps a (expandp5 steps b acc)

def unpackp5 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp5 3 (w &&& 2047) (unpackp5 steps (w >>> 11) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4293980288 : ℕ).testBit (tableIndex x)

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

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 6 ≤ s := by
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

def fp7 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 4, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x1bcf994005ac53ca614b28d0750724691339d790881c921e71c871c521b78e0ec8b01a34af100c19e02c6680a196024005e1600808042016827fda0000bbc7f0fd1f83ec1b2f010b330018cb90a32a424c990800066a0447f,
  0x1b58c08352fb982b365cac996eb125aac0966afc005ee1084d0029331064c44112f1037b6f65ebbd40009c1360db77a4780739ac98e2b2238ec8ce4b24396c96f48ff0b040c341010a43f42836145cd9d2035f44b7a01aa08,
  0x1b5b2504a93200a4c44592f1157f2fde6abd7a8c9c1362681a64996fbf19a5374542bb7c962ea20d97dafaa91be8e5858b9113f7cef96a14007f836135922aee5dabc97aaf52d1b3518834032ef070bd65fabe57c99ebd301,
  0x18b65de2a15c3ed8099f1fd67f7dafeac5d447f83613992c014998b925e2949889dc03802ffe699277fb35debd424d89a06c271254029331724bc5293113b807005ffcd324c9ac91402c2036c8f272c1eff66bbd7a84ff136,
  0x152c4101bc9a9296b246c1d9160edafa99158a7c5f297146a304393891ee4d46b9953ee45425ed0d925cffb0626ec14e6b04bfd9ad5fe05ccd812faa91be8e5858b9113e4d24a93992d7cef96a13fc4d83649700580c34a6e,
  0x10783f41db5440f9c64d10564c732f211039243ce390e38a4360e48d5322b14f8be52e28d46087076d7dc9a8d732a7dc8a84bdb9c337e6ecd6aff02e660da4e64da2e6c01607f6090d0d9d201010a43f42835f44ba914f298,
  0x1c27791909c964071d8f9c563d79f5283a2072841e9000083f41d9056a840c1f0ff07984b5228c3980ee4fa02c2200cd68096bc9e46ba5a10a4da47ba55744e64dded8111ff086735b8bb15fe05be19cb0660907c4041e8ff,
  0x11980231100319e05468825cf2cace13333bb87c69e754d49893061e618648030ce0079e33b9971f632c0ee767f8791971d133785f3aa6d4ce9970ab2238801ce4b24396c96f3ea538d85191de91fec6880b1cd484087e03a,
  0x16cc8f738ca82072841dc9f20f8a311e6c53ea714ca96528a49462653992a512b5e0aa4131384bc4d895aea1cc49a914b294524994810379508b338a388584ce1492c07388f3629c5320e8e5ca7618338018cb61234f3a8d0,
  0x1c809b4f20cf61cff47de81cef9e30c619c7ce4140e3dc7987b1de3ac738e31b9351638d94a96cc6aa34ad6b089e995c3e30c5e9f62c974c5d83332e7dd4fa9963e2ccf79eb39138c521987f004c2984c7e85720219db022b,
  0x16c016321643cd29962715a518839aa83cc197f55fe82ccc8041d8ff956d48800041fad408283f2060f87f83cc240eb05a26392474e293784c49e1291f06a8fa1793b3992a72145a514e4c54a673a2cbc0ee418c0a71cc8bb,
  0x158f8b33de7ace516613b5f40240b23a6495cc74e400738ac6ef3ea53947181d10195a0ff0928d2b58ee27a65d0b7d1c88a026d25cff9724ca154826270a43f42835f4543fe55c582eba1341df257fa0b3329740240b22233,
  0x12003f81a9cc95e6e1f80e1328018ccb6b32eda19400ec4590066b74c7b87b1e6a9c778def0135163933446a8d0b80e2d97d39001d4ca2b38ac6068b9f19ee25b08571f989e56e14c95924e5925c9073493687ce19f753e86,
  0x1cf59cb2893706a3f658318389790929c96d1a072061ccef9db1ee1ec79aa71de34bf97ef42e038b65f7226505328af148d173e33dc4b610af7807e0043f6ce4fbb373faceb0a687ce19f753e86cd57b327e8bbc3a289b902,
  0x106a01034cb147d0bc9de418c0a71cc8bb4da791fe8fbd039e33be76c7b87b1e6a9c778d2fe5fbd0b80e2d97d5328ace64afc9194314939c04ce4fbb373face9b085720614f2535e0a04042235a085a1f4666ed0cb1f1667b,
  0x1d144087f64726f2cd931cc9477a47ecb0bcda0f451372043fb23900964c98e64a320989c33b6647b9063029c7322ed369e47fa3ef40e78cef9db1ee3cc7791b22629d583f6586abbeda133eeaacd57b345de1d144dc810fe,
  0x16667773c9991ef87dfd9de33785f3aa6a4c00165c4b3c8992081853c95941af222000a7d4be5126f95858e34c8b7d1c889fc197cef96a1cab297548049638d1c7e54ca78bd4c46131ea7d1eb670ce4025960ccf99ab27e8b,
  0x197601082847c4b8931ade88aa9b32b38c11f8fb22641d6396321e91d21a1337e6ecd77e7519022003f833a619740a86800319609c6781f19a0799a9eb65e76469e754da99d32e5761d8fcca8e1c4433af10250126f5f89ba,
  0x1d2ba45b20616be14f2ae87bcf9bf39ea6bf3a8c33903978e7c6800319ee247e00439a4d48286385a8e32ee368bea433cb9616787d354b84c32eb08de8d3195b4be3ec8990758e96d2ba4748684cdfa9f536a32003f833902,
  0x14c32f8fd403208cec1899400d88b2019bc2f9d53999832c3406700800a3325eb2139401ce69198468531ac554d8e3047a609718e1cba908bc61d4e237bd00ed229c964071d8f9c563cd9834611d31a5f1f03544590758e96,
  0x172ea422f18753929ce54ad39a4671cb8f4ea41423c234289c866c562d8a510e35c0964025de13c4d897126358aa9b1cf2a9c237a34c656d2ee3047e3ec83913216b12072f32c69bd35a6743de5cfb9cd6b2e8d4d9ab51867,
  0x1cf39771b45f52187dcb0b34d52e308e98bd195b4be3ec85907226b12072f130cbecb1a6f4d699d0f9bf53ea6d4797a569c7639a94e503a2032fc0319561664d850cc97a6647b8cf02a65c73bfb3bc345d0b2b384fcce1e38,
  0x18b05d7576acd61a709ae63cc598711eb22000e8e64c294784f22104c121848084bc4d8972eb5d4398931b2952d98d74a6acd57a72fb684d077cf3564fd1778c1bcc1bc4e8067b8a1fd2ec80cbf39a4d48286385a8e0e5ca7,
  0x120ac9b2ee26c48732615e806b30f1b635c5dab355e9c3f398b32628c47ac81d10098814c814b1c94990936486bc888e64c2ca187b54eaed59ac34e655d0f6b759100c8f30e5726596392081853c95941af222ce33070f6a9,
  0x41f1029598481d4c551a56b4a6acd5713d32e9cd0f6b703ea0d3fa0b334c795c99658e50ce28708184cc4c71d8e35e0a4d7025b5b0884026261ed53160baa952d9abb566b0d384d731e62cc388f5903a98b82430e25
]

def certLeftp7 : ℕ := 0x1a8b56ea8d3ba534968ed1b9f344e7ece79af3a66cccd99b3365fc579831665ec877e32ae57cb78070062ecb5926ffdf6ca592f18e0fbdd9371d634c197f722de6c097c711633bf97ef085f3c557c31061cc35863035e3c0983705de6c157fb04606be57e6fadf1be37bef29073f21b41cacf58f3011b8a917662cbba989732d65a38d0d060d00a235fc994e31672b8144b892306a990014ac50c5f4c780300c280001b410c23c4c0b392a61cb1a915249dd370680ced2979ac557e1ae5503920210c21213b5b2980780e3732940d8191da3ace41c91a75ee524a3944838002f45e4c8c0049c06ec0481dadaf60025f49850c7ed4ba854f8b71692764dab1d61a7d0d724834a7c5aeb325f5df001241342be5febb8020015f4be57c1cb39834645486
def certRightp7 : ℕ := 0x1abf57680d3d8df49e8fc679cf1c67fc5b9f30566d97d9a333e60c5981f2fe45c03802ffe15cb996321e29bc1966fc655bc193319610bd593b1ce4bbed7cf2360cc158ab1fe34c658c7055fec577c710e1dc378670b604c1f8381a5e7bcb81083e07bfb7e8335f70d77c2f349c96924a4e4985ae19db2a664d87ecfbc600120d49aa764da7f532c260d6001009fb3ee3fcfe9c7074e1c3403b8b4a614f0ca32c990010094b698531a6b26ca7549b978bf15e2aa6400480069ac7586af94b2f90083fc7eb5b5f064c668cb652014688cd332655963f45e8bcc0190538ed500219b00f2424506d0036b4022f96032615f57b0cf219cc392720b416538f71ab1d62c585867e40106759eb217f2ee92177dc32bf2772f88203639e41c1c80700000d91939

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp7 >>> shift) &&& 2047
      let b := (certRightp7 >>> shift) &&& 2047
      expandp7 steps a (expandp7 steps b acc)

def unpackp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp7 4 (w &&& 2047) (unpackp7 steps (w >>> 11) acc)

def certTokensp7 : List ℕ :=
  List.foldr (unpackp7 64) [] packedp7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp7 : ¬ FormulaSat formulap7 :=
  check_sound formulap7 ((List.range formulap7.length).map Nat.succ) certTokensp7 (by decide +kernel)

theorem lowerp7 : ∀ s, HasCircuitSize 4 fp7 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp7 rowsp7 rowBoundp7 unsatp7

def fp8 (x : Fin 4 → Bool) : Bool := (65258 : ℕ).testBit (tableIndex x)

def rowsp8 : List ℕ := [0, 1, 2, 4, 6, 8, 10, 12, 15]

theorem rowBoundp8 : ∀ r ∈ rowsp8, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp8] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap8 : List (List ℕ) := enc2 4 3 (rowFun 4 fp8) rowsp8

def packedp8 : List ℕ := [
  0x1be97cf3ae55ca60e556dad57800036ded00f952f51cbbd394880838ca394daa1d4bcea34e303a06b11729101071945aa1d40680041b9fc85044082ad8ca00014c28d0740e0e3c4401a34af080c19e02c6680a196024005e0,
  0x1310012ff183012c4efe80754f7f12d07926c0173b5f4cb17bef6deecaea3436dac88e01f2a5ea3977a4020fd07ad5cf01030e2404380ff0dedcd0fdf506b114e3c445563114c8a051e2154607b74a9d5c9a517128d81db14,
  0x100b9dafa44f27180af6e58cab78b00a8d89000300005bef9daefab0be81ad15df097c9da5da774b46249baba00ca92bd2b6b5911ef6cbd4f12cd44cc15012e53e4b74f72d53d0000daa36245ff19265c6419518e64c633ea,
  0x166e7046580e64a650045fe308014c425a0f29c85c26e15f82dcf26473496f0565c45182003aa7bf84d802e76cb77c6fbcbec0aac301e00caeb755f1380d58106519abfe324cb8c832a31cc98c600180d879ff26e9683c936,
  0x109b7d70ce016aa0e0002945180d30c1138507f4e661759ad842961620b1330ae1420213709e12c2394f0860f6ba7cb0760dc1979d4e299528a413303a06f13403de8ca979ce51c838c0e882c4c05c33af082a19a0a19d9ca,
  0x1cbce7c5c39b15ee4c4edeeca69cce126f37299cd3e1e6760b19b82765e0772ee1cc3600f0d00420a0eaf36516a876c1d450ca18070c000538a654a2905189992d0348a3136f15f5000a714ca945209981c034075140f935c,
  0x14d398517c51282a3ceeb5707d19cbbe6454a84efe36d0d19756bac1c36328350350063fe29807ca871d6c5ea2080101da00c6b8d3198fd0ce72c89632c638c2141f906914717e2ec5b8b331e29c5189f31624cc29272de77,
  0x10084171b9120768007e8528507e7035f1cbd9931ae654b6612fe632c07802f3e1b1fc0d401a998aab6f1b5eb38eb62f55e8bce7281d1058a9785620cf58264aff8ce32e334ca8cc19a0b5f618d67470b05a72170e2119b9e,
  0x1c0179f0d8ca0060d62b8ce330018cb8cd32a330cd8cf000649f6c56bc2b1066abf3257fc6719719a654660cf052fb0c6b3637382d370af7108cdcd260cc28be3196e8a25070d2a1414a3ceea8d3a8da43135707ed541c100,
  0x1596804e69370d20dd4c4580804080210107e3f5669058a8710039cb1fa7247e1c71f60ecf2b563ba7347f41e3bca38a0c50466e244125d31afb62b1931b4fd8d426613ae492766149516cae2998aa3fe29e07be599b2ae53,
  0x16da19f0b614c2b84f08e12c1f84307618c1983716663cc589303e77bdf7d6f7653cc80d62be01c7787afe61abc18eb1c99226e41034803075169610ce00633560608c703406500832b1648a4293f89984eb9249d16cae000,
  0x13b60ea2d61806b15f15e25cc28b9c48824ba6370d621be397b3299319787b2ee1cc3641001bec8b65df13aa5430e7c5c4352509cce133b05a330018cf586658031958b26646ebf63503441032e34e99a28a988b07330bacd,
  0x11ae658031951a2fbccca5f118664713fb3689ac53dfdbf990f21641000b39632c23244dc028698be0f0836522020e3288002099001d3543b78ff1f63daf6ae00061cc78b106800319eb0466abfc118e0651938b994b28b54,
  0x11bb008e3bfe37cfd8d633b058cdc13b2f03a32af081119e0406680f4e42e1370af6486453309d73c991cd25bc17829c9249cb917c025fe8b6fb62b65bcef99b2ae64c798ec03989c3d7f300657c3986cc946012a988d13f2,
  0x145f144a0a8f3bd07c7f0340020dcec607cd39a333c1c1f04e57b5f7cbc7317f6653fe4df0ce01c3d13c9c640c018e1462784c697d2e25b4024d88246257c32a2e1928c18ed2d87abf995dc328cc37184031951d465c73199,
  0x100a62301e570100192dc646240eb1bde98c49e4e9a5d328988d2a5e338968c500857cd0018b2b030c9c09b2401c32a2e57b54c66c67bec19787af063a4024d8c9c630098cf1a0fd0c18d718631c659ef35e45cd590f21661,
  0x1c982049a0052662009887f25e265c9249c1400165ac12744e09b64b0098d71a6331fa19f19631c600d228e7bc8e4de30e46c5991731e44c099c721e25ce17cf2de77cb197b01665c7b8f31c28c4cc9689c0698ca61001000,
  0x17e6689f79997f66d00026a4c4978cd19200b1a47519400c65c731991bb008e3bfe37cfd8d633b058cdc13804bfc69d9781dbfb5ed520004e69bd3399201001865c680aa40802634c678cb188fd0cf8c0002a5542a6483104,
  0x139985d66e16c2985709e11c2583f0860ec198370c5f5c999ef35e73c8b8ab35662c879c326e4b26f18732619c818f31de04be781f34e68ccf9632f602ce5942bdaa4c0201cc4e00bc18e89c25a8d4018cb8d732a344cc8e2,
  0x18d83e20e9d8398bfafae4cbc786700e3dc818e152aa1532a312d9fe26c4123580319a0b4678291a208065c686747099b1b965c69d391284dc484010008688621820f00b1a53591b4c64352f9066da19db48604cd194c9c63,
  0x1c33930e6ab9c804155c57a8d99ef166633fe4df35e45cd598b21e70c9b92c9b87ac0996e27938bd17cf11668ccf9632f602bdd94300a5a8d58031d1388dac48044640758def4c6b00ea9f1e80054aa854ca8c4b67f89b57a,
  0x15e67f57a1ff5ea8057b65dbbc4e63800739e3e4e58f63923d4e38f438a3cc001cc83b1bc041fb5e67e5791f75e27f57a1ff5ea8057b20356b7bad6abc2711b72ee4e59a71003e13c2385b09614c2b83b0660dc1f8430c5f5,
  0x10de3f41eb73448d5cf283a0020dcecc1d8e4aa8c00353a896c3d46c4dce1d13df3bc60e556e4051c5049b4668a08bf2e22989c4e7016752731c33a655c9d974825ac8e63dce646f00096a0ec7201080d5a9f75e27e5791fb,
  0x1cd67f4b11fb29f914fc945cd598b21e70406ad726e4bbef77d5806b45788b2fe7597c9da5da774b4624ffabb26eae8032a4402af49cabcaf4ada5ea78c9d80259a89982a025ca7c96e9ee5aa7a0016b63a64f0e2404380ff,
  0x4213573cb82d4714126d19a2822fc1597114c4e2738ff01675c7c4e6385f7cbc41239deeb5b1d32765d8ecb88fb008
]

def certLeftp8 : ℕ := 0xcf59e33766ccbf9672b61fc577a313642c5f8a325648c8d90711621be387ef1e08c5589711df2c417bf0ee09c0d7eafc5f7bed7c2f75ebbc779af25e22071b8014678cc2d05589900a294490884868e92ac5e8a8b695b45d314a3100d7a39601c2a8620d07e1052132b85b8bb9662a852d272604d29592223b0cea4944284566af40025a26f148edc4f38a0108c85c214114812054087ccf49ea1048b834aa853aa5eefc4b894bfced44933200d54aba0f01dc3b07556800000a2c542a353fa79546ade232db5aeb64822afb580e41b83655caa868c42
def certRightp8 : ℕ := 0xc5b9e737e6dcc196af95f7c597bb20e24c5d89f14e49c8f913035f2c417c6f75fdc5789834622c4387c36866c0f7eefcdf06477c6f7decbd0012f2de3008a30340350cee7dcdb9325c4d49993171ee2dcbb5507472ed69050120012d0008a8730819011fed81b436c530a815229d52aa462d4628cd17e2bc53004b3d63ac30d76b624a8c40232c1d90100e3f0e59033923fce3c2d6cb095acc214b8e20010d35acb4951b877d68001c86d00c000cdd7b26a4cc9892f2771081b3865b8b29602bf97d77c9c9cd38a7256d1cf00040c7f8fd20f6b401b23

def expandp8 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp8 >>> shift) &&& 2047
      let b := (certRightp8 >>> shift) &&& 2047
      expandp8 steps a (expandp8 steps b acc)

def unpackp8 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp8 5 (w &&& 2047) (unpackp8 steps (w >>> 11) acc)

def certTokensp8 : List ℕ :=
  List.foldr (unpackp8 64) [] packedp8

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp8 : ¬ FormulaSat formulap8 :=
  check_sound formulap8 ((List.range formulap8.length).map Nat.succ) certTokensp8 (by decide +kernel)

theorem lowerp8 : ∀ s, HasCircuitSize 4 fp8 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp8 rowsp8 rowBoundp8 unsatp8

def fp6 (x : Fin 5 → Bool) : Bool := (4294769800 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 1, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_true : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y true)) = fp8 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 5 fp6 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp6 s :=
    Rename.relabel_size permp6 fp6 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp6 (Fin.snoc y b) ≠ permutedp6 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 1, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp6 s depp6 nonconstant rotated
  cases b
  · rw [eqp6_false] at reduced
    have := lowerp7 k reduced
    omega
  · rw [eqp6_true] at reduced
    have := lowerp8 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446743665681416320 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_false : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y false)) = fp3 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_true : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y true)) = fp6 := by
  funext y
  revert y
  decide +kernel

theorem lowerp2 (s : ℕ) (h : HasCircuitSize 6 fp2 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp2 s :=
    Rename.relabel_size permp2 fp2 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp2 (Fin.snoc y b) ≠ permutedp2 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp11 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def reorderp11 : Fin 4 → Fin 4 := ![0, 2, 3, 1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep11 : (fun x : Fin 4 → Bool => fp11 (x ∘ reorderp11)) = fp5 := by
  funext x
  revert x
  decide +kernel

theorem lowerp11 (s : ℕ) (h : HasCircuitSize 4 fp11 s) : 4 ≤ s := by
  have renamed := Rename.relabel_size reorderp11 fp11 s h
  rw [sameTablep11] at renamed
  exact lowerp5 s renamed

def fp12 (x : Fin 4 → Bool) : Bool := (65224 : ℕ).testBit (tableIndex x)

def reorderp12 : Fin 4 → Fin 4 := ![0, 2, 1, 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep12 : (fun x : Fin 4 → Bool => fp12 (x ∘ reorderp12)) = fp7 := by
  funext x
  revert x
  decide +kernel

theorem lowerp12 (s : ℕ) (h : HasCircuitSize 4 fp12 s) : 4 ≤ s := by
  have renamed := Rename.relabel_size reorderp12 fp12 s h
  rw [sameTablep12] at renamed
  exact lowerp7 s renamed

def fp10 (x : Fin 5 → Bool) : Bool := (4294635648 : ℕ).testBit (tableIndex x)

def permp10 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp10 (x : Fin 5 → Bool) : Bool := fp10 (x ∘ permp10)

theorem depp10 : ∃ x : Fin 5 → Bool,
    permutedp10 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp10 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp10_false : (fun y : Fin 4 → Bool => permutedp10 (Fin.snoc y false)) = fp11 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp10_true : (fun y : Fin 4 → Bool => permutedp10 (Fin.snoc y true)) = fp12 := by
  funext y
  revert y
  decide +kernel

theorem lowerp10 (s : ℕ) (h : HasCircuitSize 5 fp10 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp10 s :=
    Rename.relabel_size permp10 fp10 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp10 (Fin.snoc y b) ≠ permutedp10 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp10 s depp10 nonconstant rotated
  cases b
  · rw [eqp10_false] at reduced
    have := lowerp11 k reduced
    omega
  · rw [eqp10_true] at reduced
    have := lowerp12 k reduced
    omega

def fp14 (x : Fin 4 → Bool) : Bool := (65224 : ℕ).testBit (tableIndex x)

def rowsp14 : List ℕ := [0, 2, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp14 : ∀ r ∈ rowsp14, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp14] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap14 : List (List ℕ) := enc2 4 4 (rowFun 4 fp14) rowsp14

def packedp14 : List ℕ := [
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

def certLeftp14 : ℕ := 0xb15b09afdaf5af2aebae9ab0a51ad5ad2ac0abea92a61a60aaca5fab3aa3a93aa4a42aa4aa5a72a54a73a8fa59a64a52a70a64a5ba50a50a4ea48a43a3ba3ca379cd8afa31a328a18bc92b96e8cc96ea12a088c59129ae8ce8c484b8349109e38ca850a0a9598d0a069d99628c090d84e95791282a8988848849ee8ab9fb8bb92a90b84d8be93293182a8649208ce91f90e8ca88d9d18398e79cd8c08829cb90c89a8c89309758cc93193088e88c88582a90d9ad99588298584097789b8af96491096291e88b8b991994688a89a94d94b93293584d93f8e69398608ba92b92a92986884885e92990b8a18af84e8828c69158bd8c98af88a88788982a8fb83490085d8348788688c58de8a18dc8818d78cd8c988384f89f8bf8ba88c82a89d86584f84e89389088d88b84f88888684e88488287f87a87787186b85885485284e83f5b20054dc3ab81d81c3bc0a341381a1ab0708150008138123ab78771f3af17b7533891ad47b1773bc3b53ab62827f17b44712631c3470a36282b27871aa7fd3bb3b63b53b03af62844a00854a1ad09f3763c909f27b00a7e92417e37df5b937d27d14317178714300046a13e4711430a13777d53885c44c100509e7d21aa1da00a1b332a3a523234c0bb08e3d11ad17845227b5a358645030a0531103b77cb7ca39e2273471787c70037c57c47c336c35a37e3470a43e37b30083b135209916f1723830037ae3837aa00319d35f07017a0a17a53de3c327337f0062683d51243bf20a0f81ab27e0063e710e4622b11634be45979e79d7980980ab00317835732e06f1d434d38b3867871457531ee3690c317337d27d1781747927901a93253843570c509838923e34631f0003213237827813bd0a23b177f0066287bb17b06f77e44a20d03412f14510e0f81243be5c409e2110e310477951f50900235505a13c0763690203c34f40091aa37b3b10a109f08e0b434c06c3a700337b00800416b1591582c329f19000018f18e76931d2f929337035e3cb3b939e41305d06a0013ca3b83a60033a12000e437713d31c32e13c3e242a1432404591092322437690b63c92e52731310fa3d93da3d03ac4232ed27d1780700692453173550393a50f075309f37124806d3b71060281682bc2bd0000be38909f00871e00525e11c1a627d1ad4320182922c229e28c31576413b17f0a545276043b0060a80990bc0bb2eb36435237600100233f28925223c2273ec3bf3ad4bf2e61ad1473eb00339d44e75d06d0e512611c1060f039d3d54b94b35b30a009f2681af0a541c78724914503b75300075c2523651ee1102b306b75900943d4754747580a144723c4580fa06b0aa0bd0ba0973c63b471641641040a4033fd4aa4ab4a84a944844244144b4551ad07000400337935506b43743643517806e75375202c02b02302010b00028c29144f41300074e00474d44317517674425e3ce73673210d00510f00730e4530071441431421413f342f3f843124813f71f05a04f06930a0363520460642f23162f803971a14123e14213d0372ec46f00546b43c46946e7523a14d74af4ae4b14b044c78670c20f709
def certRightp14 : ℕ := 0xb0bb0aaa48a1a52aeea8ea42a52ad6ad392cac2ac19ae9e3850ab0a6aaa4aa4aaca8f850946aa3892a94a52a8ea78a73a71a5d8bca5aa51a4f879a44a3ca3ea3ba37a3284e88288390b8bea238bea1ba13000a069a78bd9d98cd88a84e9c790e9628c98bc9d69f4a039ae9e38838c984b9959208dc8819cd86484e98f9008bc92b85e8bb8ba92b92a8e99cd8c59ae8c49109e38af8dc03893582a9d19cd9cc91e88584e9469769199328b98af88d84f8c89629ae9558848d293600009e85096591f8ca85088d92984d93188c84f8cd94c8cc93886094093e93a8bc84d8cc93293192f92d92c92a84e82a91e88b8a191c86091290d90c88b88688890b84d89f1438c88828794138d08c084b8348c08d88ce8ca88485088206a8bb88e84e89e86788b89a89489188e88c88a88988788582a88388006c87887286c85985585384f03639e14003d4031780a542a3f88120700000001798127537bb42f44c43540a7c344b2682723477444234163fd3f87c34434414c135507144844744c7c30001ac41c41641040a4033fd71e09f17f2b30a42274bf1762b327806b00923f0713b123c43b7c700675943b45524114024528c1763892733762683d513c0a11771ad31427a32255e4b35b637a48d47e5c40001aa05a00a14113f71f03745034e4b916f2750a15b237600027d0a447b09f2b248748148d47a1785ca07020c4b437d48100617625206b17338920b0702455890a11ab1782104c24ba5c738b16e3885c44c13c34594b52b338e1705ca4bb10d31b5230001073151aa23f17317575227d75235b45b34758338f38944244b43c34e58a48f00638331323e17603714324145a59258448f48138b27d35232143671e71e1a31a90000a43b70a517244843144c4421af75300842b32232c31a3143204ba3d03d100830f3191ad10d10b06c1264534c745f48641f5be1092442435905b817316f17117547f3705b700848c20a10620d21120f52851c31400224524300555c55000948b4855c35bd5b345514113f0364bf4b94b30a00a53544af59006a45845e35a4c63c276027d20b00437b00931831f5c300938a3563484c25c64c04b43be03d0001ad09f45900955b35703c5b74b275d1ad3865bc09f5bd4b810d21142352700432000017820e0000085c24be55a2b324771f10b00742441830f31b00300524100375334303b17616f17517317154a48648048c03806a03d39438237c3775d05be5b82b203723e3604cc09e0a171f14300234335435334d3474af4c03ca3b83a639e0035c54bf7323bc44144b43d43c43b4523885bf38358b4bb0000a14472462492452431430030a35b97874b509e17317516f1714bb4b55b23bb3b63b53b03af2ab2ad2a72a91b117b06f78775327d17810a00048d48100221310f00717a07017743010b10910d10700400800300571f74e74d51710c41327f00617847b3874be0391af00400043743643571f1aa1a91a71a51a34cd3c83ab62838100546413b14113d45231c35513d14144b45744c00113f00524014400500103b14113a13f14513d1410004ae2b02a92a72ad2ab7bb0002b2008534

def expandp14 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2086 then sym :: acc else
      let shift := 12 * (sym - 2086)
      let a := (certLeftp14 >>> shift) &&& 4095
      let b := (certRightp14 >>> shift) &&& 4095
      expandp14 steps a (expandp14 steps b acc)

def unpackp14 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp14 5 (w &&& 4095) (unpackp14 steps (w >>> 12) acc)

def certTokensp14 : List ℕ :=
  List.foldr (unpackp14 64) [] packedp14

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp14 : ¬ FormulaSat formulap14 :=
  check_sound formulap14 ((List.range formulap14.length).map Nat.succ) certTokensp14 (by decide +kernel)

theorem lowerp14 : ∀ s, HasCircuitSize 4 fp14 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp14 rowsp14 rowBoundp14 unsatp14

def fp13 (x : Fin 5 → Bool) : Bool := (4294900872 : ℕ).testBit (tableIndex x)

def permp13 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp13 (x : Fin 5 → Bool) : Bool := fp13 (x ∘ permp13)

theorem depp13 : ∃ x : Fin 5 → Bool,
    permutedp13 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp13 x :=
  ⟨wordInput 4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp13_false : (fun y : Fin 4 → Bool => permutedp13 (Fin.snoc y false)) = fp14 := by
  funext y
  revert y
  decide +kernel

theorem lowerp13 (s : ℕ) (h : HasCircuitSize 5 fp13 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp13 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp13 5 :=
    Rename.relabel_size permp13 fp13 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp13 (Fin.snoc y false) ≠ permutedp13 (Fin.snoc y' false) :=
    ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp13 false 4
    depp13 nonconstant rotated
  rw [eqp13_false] at reduced
  have := lowerp14 4 reduced
  omega

def fp9 (x : Fin 6 → Bool) : Bool := (18446743992098930816 : ℕ).testBit (tableIndex x)

def permp9 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp9 (x : Fin 6 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 6 → Bool,
    permutedp9 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp9 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 5 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 5 → Bool => permutedp9 (Fin.snoc y true)) = fp13 := by
  funext y
  revert y
  decide +kernel

theorem lowerp9 (s : ℕ) (h : HasCircuitSize 6 fp9 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp9 s :=
    Rename.relabel_size permp9 fp9 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp9 (Fin.snoc y b) ≠ permutedp9 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp10 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp13 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920938371985970688735523684352 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 34, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp9 := by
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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp9 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [9, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_109032__k10

theorem PEqualNP.Outside.V_meta_109032__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938371985970688735523684352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938371985970688735523684352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_109032__k10.upper, PEqualNP.Outside.V_meta_109032__k10.lowerp1⟩
