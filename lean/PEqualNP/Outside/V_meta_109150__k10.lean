import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109150__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 8, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 3 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x1bc6002d629e534a341d41c91844ce7007396440e490f38e438e290d0007320ec8a01a348018d101833c058cd01432c04800bc4bfd01008402d00ffb3f001778fe1fa3f07d8365e1217780cb90a32a424c990800066a0447e,
  0x1b58c04352fa982b4a5cace96eb165aac0966afc005ec1084d0029331064c44112f1037aef55e9bd00009c1360db77a4732339001ce293739ac94e3b22bce72c9d1010b23fc2c0fd0ae40c3442f482d8d173674819d904675,
  0x126d6b6498952640149888b25e229c8a76bf79eef4cbecee4e09b1340d3248c55f80cd7d1374542bb7df5606cbeb7d148df372c2c6f96ab4007f836135920aee5dabc97aaf52d1b3518834032ee070bd25fabe57c99ebd300,
  0x14dd18cc94542b87da429fb67a7f59f5f5bf9ab0ff06c2732540292f1804cc5c9311717fafe866be924b3e5e90d7a809b1340d84e24a00525e300998b92622e2ff5fd0cd7d2491359208058386d91c4e58367cbd21af501fe,
  0x10aed8d171030d0d9d206a153ca688203793324ed648c83b2281db5e5362b14f8be51821c9c48e72aa35cca9fbd61b24b1ff60a4dd821cd6079f55fe01cef802fa291be6e5858df22692509cc95d567f89b06c92d7fd50869,
  0x174aae89cc9abd70223f612d08b7175abfd0784307e0e0098375135440e0d304c9920ba04e591039243ce390e38a4360e48c5362b14f8be51821c1db5e72aa35cca9fbd79d6f1e80cfaaff00e770da4e64d6060b23fc2c0fd,
  0x1c2e32c18b303a2cd0f1b3a3eba8d39a6d4d385591104c0cc6c7fb19d424087e03ac28c80e5007392c7ce3b1e38ac76f2dadcfc7301d103940d4ef3e0dd44d51076a15187301dc9e404013099ad4b421404b5d4f235c9b48e,
  0x1d0d84307938c34065979ca19800c6581365a705fb0ec7e839c67b0dd46999320d001000ccbca6c32c2c66b09196c23518d001064e528031a20946781519a03c6580e666775969c26526e751a6a4c89830c0031a208067829,
  0x1950038650036526e066b0a19ec31f80e1328018c9ca532f298cc8f21a2081fc1d266074713b9451589b0c00936899c50a6513189712623c444d458e217269fdc8a76bf7880345ff50d83b0961fd09a1d65acd5938770e61b,
  0x1bcb6b73f29ec629b4810379564ce16a38cec8b21592cd4aa714d83ac5f2149c494d484d45468ac54e5344a6e8a8584ff49626f2a1301b87e0387445fccfbab194a6e00665654df44da19d50628736313075fcd589b930937,
  0x1cfca9550a9bc62a313726d4d49a1322604b4a7a5694039001f0a1c527c3f436637c6cda12342ac6b826559039400ee4f5e5d4aa9550a9e5378c54626d4d07325613a39401f0a03b4407349e63438a46c7e84985e90719e32,
  0x1c629a0e51020743f258804c784142de3b6c48af50a9f5369a0810fe1f80d6585e647a0dd09b670ccd6821ea553ea481d63a07f79f5160dd4296b1c80420a0ff06ea26a88381d6094830b89e0354590ac969cc95841f1c630,
  0x13d89ccfae394b66b71364200a70b54612d4f7f343e7bbd5a9af163f674cd99ab3265aca7468084c92cef324606e84db486c6b410b52aa15240e87ecb2d0379f1a1c523640425e33c659da5863ac2873f1ee38c619f94fa9b,
  0x127040c1d4b4c128dc1aa2b6c8185b185a2052c54f4ad5486847ecb28ccabb26c6254b8bf2664bc9592724647d2391321df373e335cd8c472a2a49b4964d8795309b73fe5edfe0fc7e238d349d27f23caf01959529aced26f,
  0x15301a532c6131f138ad29f48aa310703a968d541f64e6cc1a307607d2aaff0dea04ca4e081cb59284dc4c135150e453ab94d12a4a2c16c8bc61d4b21d5388df3b22bc85098906946c8185b185a39928354693d241af50265,
  0x1cbba622ca7573d96f2d659cb1a253b657c29838e7e3dc718c32b655d539430ee9f674cd994a9b4cba34810fc0740209bcb9c0c12c82847c64d6d09ea1c62984810fe1f80de5c05c2098182c8ff0b03f42bea14d240b27dff,
  0x165804d9400ec85a519b82c66809c36e61c6195b2aea9ca18774fe3e27002065cbbbe8a46f9b961637c89a494c1daad3293826d2eb40de738a4f8e4939c798df1b42e47d8ee15635c132e31d649cc18a1301b9d3392b2f64d,
  0x1ccd99731e4fc9b97713e8a729a253b642caf83b3ade3d019f3496a6c7e807320364cb2f2f324606e84db486c6b41087e4b9c939831426037397f31e15c9f97b26e98d34e632c6894ed95c9b4ba2072d5324b36760c599822,
  0x153699335669cd00d80426997c4f8e200739ac96f38fd0d87249c9c72718f07f866c6cda12342e47d8ef26e5dd159d74067cd1d99ce51020740d433cbdd0379ce293e1fa1b0e493938e4e31e0ff0cd8df1b36848d0b91f63b,
  0x1d0f9eef56a6c7fa373266b06d300148ce00785d9a1e31a2c46f01951f4ff0f219bcd9a171f66b0069b65fb0a1998658619400c664790d1040fe0e93303a389b0c623c49886fd868bff2f71be66ccb98f27ea8c25a6f49eac,
  0x15938770e601ceea6d00e6406e1a660b9e1a19b5b98cf7103f2589cd25b9763029cccce645da6d97e4142db6245799717e26c998631ce4bc4792b24e24c9189723e21d237ef22620c877cdca8a94d32f932cbcc85aa34de95,
  0x1d1d99ce56641f819c1d0374c330d888d0cda03ef01951c2ca4dcbf137466f36685c7c33b358054c130992904c0c12c7f843c1185317e341fa108e2914c998cb19b5b42708d0a639c9792b24e48c4b91f48e44c419d703e93,
  0x12378cf0a64a8b29d72ba64384cb00a8ce98498661e99cbd9734e5fdcdd79703ea7befa4b4766739465b34e680ce0e81b8081f93118e100008720039c52298e88284739a465ada1384685324e5dcc1852fc628ceb81f4adf9,
  0x106d3032160ec25a6f47df7d0fa9b1fe8d2059ac9bcc62d91653aa9643995d321c2658054674c2c48e35364542c6a4909b5e092d6821699cbd9734e5fdcdda9f3ee7b97d9df3566919419c1d0370103f66280739a4831a1c5,
  0x13fa60cfd9673ee57323e91d5581f49e7b97d9dc348379902c710e43be77cb076abcdec3067003c2ecd0f43fd1f4650030d104a6647bb333bafecef62372ea422f1875392a8e54c41fb31731e4fd3397b2e69c73196344cc1,
  0x13ee57310e4706f321c9a7fc8ce453b645bf7913106aad2184749acb59ab270ee1cd0784307e7161c3430cb0b19ac2465b08d46020c9cca98c32e5de22d299bf07680ce04e08100832532430b6546e40a60e4bc8588b4a5e1,
  0x1200ff47de994dc3132e65ec4f88af0ea4d357fafc5fdc559bb39e71d5434f39655d53a780419799929868b1032d3248185a6c48af32e4cc73898c9cca0126d30c6254ca261338a1c9190b0d623c4988b275e13fa60cfd967,
  0x119e054e64a0ce8cb4e103b48a0d515a6596ad98343630b432e5d90299264e6565f32f3330ae5ccbd89f2ee42c4593af0ea4cc5a2afee2acdd9cf38eaad21a9efe67dd580226682c19400f0bb363e2cd0f40d162033d86bff,
  0x1c320cc658271a20bc6682d6767f59a9eb66e7d0044cd4dc3132e65ec457875269abfd7e2fee2ace79c75569dd53a7a67963524853304222338a1304c2
]

def certLeftp4 : ℕ := 0x69fd3da234b690d1fa3b3f68bd0ba0b3f677cef9df0b662c238af0ae27ca7946fbe4ec3d7eb22e07c837b31f630c597e2fa60ec057bb01e00bdd82b04600c0b80f015f7bf37bef8defbdb79af200100401e6599698ea14668d30106589b8ca4028b000902466aa41ca6c000334c78bb8c5181cc39413001ebdad65a4b41662c996ed24cc20e30e5b0b195a5249dd372650045f573afd8ba6488386747b2be5703925891c1a11d43a871495ad954648c597a542a183308f1520004308f16725148a645e4b5962abf0d729c67ca40515ee51ca1006bcd78b2300126c1f03d0780ec1b807600406d6d7b000b465f4970cea814bae14dab2161a985b61ae4886950a2a16606b97d77c0048f4d0af97f2ed0080d57caf85ef22642806
def certRightp4 : ℕ := 0x2c5cf39bf4be0ec239034662e1a78333fdefcf59e069e27c3f98b2fe5cca994b0061ac0180b235e3c017a100839c5b8af14df5c3d7bf0b611c0382d92e0720f812fbdfcbf57d967df0bdc0daf28360ccbc83480026ae5001af3194804c91020010a81a137076e7a4dc550089c94f26c552a854c297720c0178c975ceb856dad16c48015003b53aa5d49a8d8bf1662ac4f0d0a696b06b0006597c9016cc3fdaaaf83970c1161c984ed7d4b2f73967dcfd9fd8c517142b8c4d00092da614d64d9cbb871a6b3d642c357d1700180519abc8019c700066c03c8f9121b4819011fe3f4009ccb5a0117c30092eb315f57b004e69cc2d271ab2562c605a0b0cfc8020cee556b2d15fabb647ddf70cafc9dcbe208004e7907072c8c9c998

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

def fp5 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def rowsp5 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp5 : ∀ r ∈ rowsp5, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp5] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap5 : List (List ℕ) := enc2 4 3 (rowFun 4 fp5) rowsp5

def packedp5 : List ℕ := [
  0x1bcb790005ac53ca614683a83910c7c9cebc63d8e48f538e3d0e28f30007320ec4101a348018d101833c058cd01432c04800bc4ad901008402bdcffaf6001778fe1fa3f07d8365e11e3780cb8f032a3bcc98ee00066a04435,
  0x15572fd3cabe4575e95bdac5701a958cc15132e542cb75012d53dcb34f4002f88782697c03b9310ec4bc3adefbdd7b6f65eb26c1b6ef44500e71d6c9c95b472d6d9c55b07356e104bd41347f84cc9cd84f9367409934eade6,
  0x1272af568605ce87f89b5ad8957c0449310fe4bc3f602c03946f6e50bd64d89a069892582ff066bf48ca2a13cbfab16fe66c0d97eefd24cbf37e2fbacfbed7d7362003fc1b09ac474ed2ed3bcbd4f0968c4a8c3b401952838,
  0x1c1d7e9265f9bf17dc9a44b27313167df6beb9b0ff1360d913706a410d28ca2d94d8a84ecfb60c5e87f57adfbc16b16fe66c3fc1b09cc4c00b9570466e892b4302e7426c4d0361388960172ae08cdd1249ac47402af836c45,
  0x162ae4d243994b57bef35e5bc99672b5ee97d93c369398a37a8268ff098d84f964e6ce81337a9e5304101bc508956b22183b62aa644ba9f152a303d93888ae4d243994b57bc3644d83b104ffabc26eaece6abacad7ba5f64f,
  0x1077154e7804c3260c04b144f23092d07926d115d2a75273146f7c0886b8632dadc5457bb2d616c2b850021030724041c0ff06e3f41b3543a984c1bc5020ab70e65e31ec7247a9c71e871479c1c886a644ba9f152a303d83b,
  0x16686c19719ec3797136a67c34b68e45e35b67156c5e6ce0730e31058b2b48800041feb4082ad9cde4087e03a38f1616b9ca00e7256b1c75aa7156a5e6ce07301d1038ae0e4815ea0703fc1b9056143f41b3543b79bd461cc,
  0x120f87b0ee5753ea59491cc19a0e88245e0b43faf505bcde410810fc6cf175618ce00633560e1bcb83406500832b1700319519865c691931a06646ebf1320fd4ccbfb3578632e26a4c89830e00319e090668231a206c65818,
  0x18b28ef01623c0313d14b874501a306a418b654f11614bcb97b0c61bcb6b594f5fdcbb946f7620ca178af5e1f5b271a2c9048bc0ee2ae7053ea594928c19a7322f8041fe0f8808466b6781af9e9c9a805b3c5d1faca881c57,
  0x11fc7322faa42ef19934b9f1709cce133b05a330018cf588658031958b83440d8cb0306646c1931aacb8cf3f633ea78b2c604aee645326d8b58a5c92450040030e0093158a12d87ac4f89b12935138a5ca5e2451a4e5cba4c,
  0x14521a306a538c25954fa096cd1848084d1fe131b09f7c297f562e2cc579b14ca012098a80264ecde410800fe6cd185841000083fd839030804141d0fd06cd68f23543b60e8008373e60d50a1c924c71c7dc2821b0d494423,
  0x101262b1425b0f589f1362fc278941b9e926a2714b94b73095dcba4c8b28ef0160170e8a3176610ce94f0a5e6cbd96f302c9c5b8b315e5fc2d855af9c838c7109c03a8c118c1b0fc8ba40c2035a3c8d50ede2451a4e711c4f,
  0x15a2d9c2db5e08d88b0a5e6cbd86331e62cbab2716dfccd87189c03a2031980319959065563618cb8658c90081a3194128d000632c110cf0343340cb35370cbcd361bcb89b5338098c8430e65e32170a0f82678b40080061c,
  0x1356fe86ede032b170e500739a3fe119e1c491551838c106980c7b2801e330018d18ca65c691931a033c0a8cb026fd4ccb2d3318c30d0098c989f14e2fc4a4d449b914739b91dc58296a58f4e4d402a78b2c608c6725699c5,
  0x132eb106700319a03c6580e32a330c98cb65263df8990c50e35184542858c1491e0c358db14e2f06a80712e2a53c5949a893cc2d681f665c698532f618cc798b2edffca19907f8d001019e3411285a7f318c5f496e584f26a,
  0x12cb19cbbaa5426a7d0080200187313627c5184f128373c04d44e62472e93301623c021a306c686da1a1ad03ec559870a65ec3796d6b29ecc194710650cc83fc040d08d2d00e691485a7f318c5f496e584f26a356fe86ede0,
  0x126912c9bc6bc2997710650bd78de3262fc539b9143860f4968c5614cacaff15e5fc2d854049378d6b22f019758e6556319358a34234e18c1d9907f8088d40b06500319e090668236747099a1b04e42e317b984aee7934c61,
  0x197d93f1cc5d2061547e83d6ca7edad9e0000d9d4e2922080de381db6aa0e81d2dc399164e3ad9ce0a312d1058df1988000438f1607fc6ac9d8ab1be61bcb9673246e4997e3175f9bef85167df6beb9b31c5fa4997e6fc5f7,
  0x15a4a62fee5dca24ef3683a1fb1ca2e90309c3f425b603df84c1bc706cd1bb151058de96c3d28d27389318e3acc3784fe9593f6518998893ee4ec9887f25e1fa2fa4d8b28ef01623c0313d14b874519c6f2659c43946f75ed,
  0x147271c929c923e72c85c582970d10c43041f8a1c6a308a8509491e08507d14b1e938ab39b68676d2183269ef6c212daf0446b40f71861a5485dd5016ec5f8a71be61ceb19932c624b99971e634c778e738de6cbd96d6b29e,
  0x1c6f9873ac60c9992f25653c9392323e46c3b91722643c85907205f6ce84123a0834c03f9c6a3084478a2a142c459d732e3cc698ef1ce71cb395aff93bcdad68e68375271ccfe42c2298c62fa4b72c2793545bc4e73003b91,
  0x1cd790702e748ecb106700332c01868820332375999aa7f66af130cd01e32c0719519864c65b97496ca4c7bf1321178aea611fea70fdc233c2a4e39e4d3de7322bb640aad842735b08040a2e8fd8e4d9a3762ac6186b17e29,
  0x15b80ecfb9cc8b2d80281c75b24123a629c3f9d732e3cc698ef1ce71
]

def certLeftp5 : ℕ := 0x33966dcd399f33657caf94f27e4fc217870563ec118531ae32c2f7f711621be784b05e0fc1d7cf07611c1f82f04e07bf57d2ffdf1be57a2f3b988b4e489a9f90da0e4cd8d300f5ed682cf2c2540a6a4100401638c6d8d8005292406cc410ae80014c00962abf0d71884a08311827a25942464c0146ab48c00e6d6c5b55316801aaa550c8c00452002aded6d7b001138339fb510290518907241996513b0d68e918a834fc94d4906b8901a52009c126b2835cbebbe002231334589e55aaa42704042e05906aac157aae3971021e006
def certRightp5 : ℕ := 0x339e04cd59a31c5adcb1953295f4b5b8eb1fe09c7b7eeff633c3783b0fdfdbe979310d7bc2f2fb09107c217f705398c0d80f005ecbe77a41b2534a490638c6d8911495baaa552aa2272923f67f4fbc5a0cc4d8349350120d9cc3920004e14e8044d81a141a7e4f20ed332614ca9ac9b2938aa8016786b530abd570051a600c0019b00f11a2006d0696b557ab789d5ec0143c5944cc9892f4a49014928856ae45c6ac958b1816827e3f200833b96726a35442b454911aef80570cafc9dcbe000010818fd00273c8383900ec8c9c998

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
    else expandp5 4 (w &&& 2047) (unpackp5 steps (w >>> 11) acc)

def certTokensp5 : List ℕ :=
  List.foldr (unpackp5 64) [] packedp5

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp5 : ¬ FormulaSat formulap5 :=
  check_sound formulap5 ((List.range formulap5.length).map Nat.succ) certTokensp5 (by decide +kernel)

theorem lowerp5 : ∀ s, HasCircuitSize 4 fp5 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp5 rowsp5 rowBoundp5 unsatp5

def fp3 (x : Fin 5 → Bool) : Bool := (4294762496 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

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

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 6 ≤ s := by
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

def fp7 (x : Fin 4 → Bool) : Bool := (64736 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 4 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x114140413f40180255717555016080134f80023f6ad7ff049141051a7444f2b24502bd7fc00055434d7fb7fa0396a400b2b53df2af4482b14492ad4472ab4462a94452a74447f91ae4557f80a52b26a21572107f715620d15520b1540002127f6,
  0x180a03c80d6a42431700372b900055480c80023e14403a1426af7ff03b80b4462a480a03c8092d40392b314340a14140655f185552169242009249a762a3a7580135734a34224623e5556ae80503980413a0050372c20392aa1458032a3143408,
  0x135434814481c81b00181a81981881700035734a03c03a8160764652ed03c40c80136132d2471436b881503710b03610903510703443129c00881426881381200527d8110005295204cd4c04b920e81010e0061ab6b580f03c13d03a4462a480e,
  0x12b14498232ac2aa2a82a60a41af6c22253201042ae46c1aa8226c01a90cc1a70cb1a50ca1a30c98218201af10881f81e7f94c03732b26a27f85c43bc2ac2aa2a82a61b00a56c11063552272b046d0005c44c10a51ad6c080f05fa7481d7fc000,
  0x1834833832b4682f81281182e71f82d4cd4c74c34c020e8101ab6c582c82b02582a82982810d3f80096c300527da7782582432d32332021120e20a1086c481503710b03610703443129c00032d20e20a10e1080096c300b2b53df2af4482b344a,
  0x140823e84240a24540b24140983e80124684103f14480f03c13f03b13d03a13b0390001428406b883f83e23f40824340a24540b24140980136132d83d00083c83b42b03041300d1086c483aa7b83835a4b96b50a5373837a7aa7900527d7f9825,
  0x10a56db85607c855b47851a7f30da7e5881ba84d7f838037734d30e07027d6da03710c82c03610903510703400010e84c00984b84aa7d06b84813b0638478465622dd45a2d3845a7c13f8432a4840249a762a384180135b35735434a8002466d0,
  0x12a94452a74448230a485e42427600a2798294262754232734228587f827c85d00a27742427982942627542327342217845427d6da2b14493810f385c85b1ae0071ab0cd1a90cc1a70cb1a50ca1a30c9a82a7a85981f8581ad474a8134d30e03d,
  0x11a710d4af34187287187086f86a86e86d3aa34331886c0a40a25b36df00386b86a86986886786607042186586486386286186047b07c17685f55917155716f556a8317355885d0008573c93aa32d30e2b31430a40a227c6de6c22ad4472ab446,
  0x187400058758538187931827aa8417a06e06c1786e246116e87846317746517546417146200027aa848758748221271ab0ee1a90ed1a50eb1a30f51a710d8738728718700003c93bf86d36031886c09f6e08220d01ab0ee1a90ed1a50eb1a30f5,
  0x106d2f23778916df89088fb4a88b57e19f88a88927c6de88885e0a56db34c2bf34a2b644f04b31725f45105234280503d30f24d51f139a89b74319268b48a7e88251712f834a8134932d14303d0032116e3006881880177097a8587d87c87b87a,
  0x18a555316b55d18089c8747873d48a48a381183a89b0004c04b64b44ae3b537e8a23188a127aa842478751440a106e03d1ab6e5472a8e7f803d89e4270714721786e289d89c89b1aa0071a910389a1a70e1a8d8971ad0d0a8ca8b892a7b8386e0,
  0x18b32978b20005354310088b138c86939533788a4cd1270003c92b38b08af3606e6a9116f0a5177097a8587c8aea908502f288b8ac57e19f34a2b63542d18ab81e44f04b45906044703d8aa8a9837a8f80e14145e81f8a88a78a624517f89d7f9,
  0x13ef10b3f282410c10800820b6ea00482710d0288c2a9671f3ca42527c41b2618bf0003208be2128bd0068bc880a9517707d8bab4ba936e68828b130e03d0094701426cb4462a43430d08015354ae4313c9a928a18750a18b403d1ad6e8296002,
  0x18c98b182844d0440094708a980e8a655316b14145e24517f55d180a8f8a88a78bd8a58a48a38111aa8226e881e1a91031a70e1a9da8da9ca9b895a9a8c78c6887a99a87b4e85981f888a7e8c5b4d89eb4c27d2471ae07003d0a16eb004827107,
  0x11a60071a30f51a90ed870a9f86e86da9e1a409f6f023338b3248d148f0b28d03232838cf8ce20b6ea10d01e20d13c8cd8bc8ae8ac3542d18cc8cb5202683186e52116e388087c88b34a2b644f04b459060a9587d87a89088fb4a8ca88a889882,
  0x13198be8ce0056f88dc2fa8db8da8d90003b02b31ab1778d53156f78d83038d748208f8d60003b22b31ab1778d53176f52830028b32628cf51e1380003233168d48d30cc1a80071a70cb1a30c98210a48386f086e86d3aaa9e0a20a01a46f110d,
  0x14500538e98e888a8828a980a23f17514145e80e84755e18855617a80ba755541738e7aa982e8e582f8e4aa8aa7aa6aa5aa4887aa3b4f84c81fa7e8c5a7784db4c8a12478de03d1ab6f90082113f820d3f620b3f58dd8c2a96aa041b2618bf824,
  0x13f21093f08278240088f26e732d6c90094701427ff07313b07114107413d0724652ed8c580153543103d8f18f00308ef10d0238ee42a28b82a41e2700028b36f83156f78d33176f51768788ed0ae48e3298ec3572db45a068a858eb5898ea2c0,
  0x1b4a88a8f585e2b11fb0a53468928c78f1b4e81f89e84faa0b4c34932d2471ac03d0a170183835a0a53464b90eb4af0ca1a46f10a16feb508f386c1aa1a61a20a21ac6ff0071a91038998938960003bc3b0a9e1a61a20a16fe3ef1068153f510b,
  0x1b508f331486c0a203d0a57058560851758fd8fc8fb08a4802f7851482300a7f33939512a37e0e737c0dc85c8fa4b63588f9821887884a8685b81f0a46dd82349931487506e1af7048560c58f81730c28f716f0c000032d8758f66eb87489088f,
  0x18940a06f1b503b23b09008ff1a41a20a21aa70804614400514304414104313f04200031413c13a44d7070d81aa6f11ad1271a50eb87387286f8598fe7bb3da0003c93bf86d8f33603141ae0a40a24b57066f11ab0d81a50ca8fe1ad4748f9821,
  0x1a8f8a7a8d4b57068f1a89b51b4e8a8888aaeaadaa08a589e85ea8190124703d0a470a906016109026aac41a26542428090390232d701aab1aa7088c9a8d44d707896a8ba8f886b51b4e8a88a7b48aa08a5a819012478ff03d0a17090e11a66ff,
  0x1315a932f74810851768780c216f0c0aac90390232d7038f88f749970485b37c0dc3830fe3810f31ae7054bb36b85a8f90a470ab52b4eb48a7eaa089eb4c24703d31470b6f99088f58f68e62b1247812aaf09e9077091aa7081ad0db8c944d707,
  0x13572db81f8f290e45a06600090d90c8af03d0081417130eb872ab04b40d50a53464af0ca0003b58f30a290b0d41a27088930a06f1b503b28f3a9e0a21a47110458a9a7400031514414013e44c70d0048cc8ee41c26e90a90931b0a148530c487,
  0x19171408af03d00320e71525751c1324180119168271093f110b3f310d3f60009010080039158f03f110d3f620c6c54c638391491391235b2e44cc12645e06d8ef9118d382a82f8289108bd90faab8a48b138b325896a8ba988ec8dfa99aa1b4d,
  0x13f782424620f10a03d13b71604844e2b692592413f0509239224512c092192091f8f591e177097a852b11f091d91c87b8abab484091a89c8414bb0f989b24770b31b27131926889a8a489e84fab3895ab2ab1832885b49a7862891882d90d810,
  0x18d013b716323aba10d3f720e71514171387a874890b4a06d2f288f57e19f88a8f52b11f08ab9158408288418bd24770b8f2aab8978a48c889ea7e8e78f1896ab9ab2ab1a98b52b54aa0b5332d92792603d71747b23e45b1068f048a841ab510d,
  0x138393191492f8df83682738f32d938abc4930b893700090d91710c93609e06b00317171827041f0208e49169358cc9348cb93381393293193092f8bb38130a87d92e88934d2c08c945092d92c84906445b2db92b1770b21738ed0ae92a929abb,
  0x171e85031e93d93c47b07b00038837606e06a93b0048ee8cc41e2708cbabf935931abe933938abd9301717181770b21738ed0ae9298e584f8d109f375833886aa2ab5abc8d082332292793910c93600306b71990602f8cc42a28b8cb82e8134c6,
  0x14930bb4c711a32728b91294b35b6d091692b8cc92494a34319f9499488cb94748f0b29469458cda8394493b7873d4ac08809410712fea95ab58eb94006f2f457f2f293f8b993e8b871f82d5883c338ba923222b324693910c93606d06a003381,
  0x171185990b7bb3da0a33453beac3ac2ac195039062339c3162646253921ab3e994f3422a36273931ad3eb71e3e003a3ce3762f41af3ed7523e106e3d47863d817a85607c855b4762b3a66213a161f39b61d39661b39500030e17894e94d33294c,
  0x195fa91881ac500087917aac406d72b3f82107f73f78308f282420c00810d72a40c2466cf80103c95c80d2a203729e34207e95ba8e03d6e47f854a44637603a95a03d1426cb00030e95995815d24915f24515c24315b24115a23f15900030e957,
  0x193d95a963acbaab8978a4aca84ea9ba9aac9ac8ac7b54ac6abc93748008247b07900090d91793686f1717333f620c72a83b41300f82430e963268834832915828ac68f282431931420e00400872f0ae16e87896296185072b96087987595d8b4,
  0x148a45305513a73683182434f80c96931414210903973780f40480223e958172a7596896513f0498a6acc44f2b296780180c31831414203913a73605414480f05113d04f00014296696572f8d381300928a93182a92f32271993887a8bd06d2fa,
  0x124718e8489739728465622ddad273797192492035a1dd94792227741892191f32728ba8382895c833ad100926e00525827b1b7ad0acf96e83182642b03096d96c58a31391cace59632e82438facd96931495e17010996a06b7381795562c6246,
  0x10a58b98ba93ba9373838e97997811a32728b93d42b03094e97795a96395781eab417173389a8a4aca840a7e8aa91a89c09f35aad3ac995cac88dfb74ab581f4bb0f989bab69692b39171761060a103c00310a73900997697513e73597413b06a,
  0x1b7592792600820e73c72ca85a9073aabb8d032328242702c10a73993d94e95a95781e89da9daca840a7e8aa89cad4ac995cac8886ac7b5481f89bab69692b39171060a103c00317673b08217072c8b893b8e9960a9217a95e8b406a73aa9116f,
  0x194992497197b93f93e97aa933129474850974870a0945ad786386017673b10702582991b91a4bb0f931b27189d82591989c83289b91531972f8288bd81193d94e95c95aacb03d7178a389a8a4897aca85884e8b1a9bad3892ac9ad6b56b748f2,
  0x195a14397e717abb09f3758288d0005262323aba51e13820e73c963acb81e8a3a9daca858a7e8b18aa894ad4ac9833b56aa3ac7b54aa0b5392792600873d97d05597397cad22b313f403552169242958172a755546af23f6ad34319f57f2f2920,
  0x141225300873d96383a888833ab590e9808c790b886b74b488231ae0a11ac73e0ee90993148530c92f38171e92e97f45197d06324718745a2d3845a7c81692492b94a94994894748f0b2945ac094194495f93f93e94093ba9371917173393d94e,
  0x141b2618bf00472f9838d3830ad88f29818243233198be00874e01741a26500881426700525896d96c0003198be00698300f10c98201010b00e10900d10700c00098141c27800a27541a8587f827c27a27627207017574582c00e10900d10700c,
  0x100032731b31621220a8d410775127082800926500525841f02041b01641801191698398400031b98610e98a314750004989aac98841898774e98382731516598432218771f3e400055f55098698500820d12d21112f51625130e7328dd8c28c0,
  0x191d0003832b31adac413a06b27c75300821113e8d352026c32228500481426720d3f142602b96d108906751830ad810b4a010d4b620b98d98c31b98624624514213d03700875213851f2628ce20d15021114352e29052227598b83c94b41f020,
  0x192581b96513f843805994558922993992ad99903430d0910a8ca8ba7b8383760a56c190f5c522827741838b32438931b07198f2ee8dfa99b4914153a98e48d0a792147b07a2a743e2a943f2ab4402ad441b4891f7f9a83b5791e7533eb58a313,
  0x113a06b1ad75623e91394c9129970003c32b38b08af99c8f002198941f27898800875210b4a010d4b699b98582731a1c03171af3261db99a99986596ead059632e91c99889d94c89c9978a89968479955512a897f84523f3ff45f06b44c041844,
  0x1a9821399f99e3e42466d09939929919903430d03606e691099c896a8ba7b99d6c197127c75358a3132a743e2a943f2ab4402ad44109f37690f5c522838b32438931b887aa3adaa8698e48d0a7b4891f7f984f91eb5891d7533eb0003832b3ac4,
  0x13ca8cc8cb8ef91182a30f24c4139a432331921220a9a525100481424c51775c4139a48d49a312d20c7f712e21112f21313020b12c00051775c45585e0a56a27f97f89a273e9a183585e8231ac09e0a475980f05813d06b97c846a7c81695c9a0,
  0x19ac81d3432a29689679ab9a083d9aa92b3601e694a92492059131d92294748c0aa32c0c448208f9458608cda839a9ad0b599a8b5813f05092959c33749833691cace92a80154a5354504464313959a7acd32131717813a9a675f00496310f99e,
  0x1ad6b56addadca8700925c831b5a840adb90e96582338832131493981c10b09f13a76100580295c1459ad3ce03b2d023e95818114105f8a6a7503d2b613f05092355d2ce81d96796844f2b200045035480c3212480397603ff92523e6ae14105f,
  0x117807003776280f04a13d04844e2b603c80d7609aa94a92492094796e96f59633297b4930b893717000694188027b1ca9441770aa8bc16f0a593e8b99408baa9375fb5b00472f9089988e6adfaa88f69579a2858a7e8e39b2adeaa49b08b19a3,
  0x141c26c98b9b6825ab351d1349639a54c06c58329a38f29088e78f6aa982f91b8e4aa8b5daa78e29b2ae4871aa4ac8ae3aa3b51b759b59171429b41787638b632e06d31f9128ac8f52b12275c5228998b5c9953542cc8015cb55d45e4593881ac,
  0x1adca87b759b59179b4142765074a7d0724652e89234512bb00036034c14481c039764b5e9b8880ace87ca7f30488b8f52b120634a2b3ae576255c18103d70b55216c24649f45f06a45805c13a761b5b31525aadb9b78ee8cc41e27532027d81e,
  0x12466cf03c72983383171f3e382331414376604aa7d04813b04744e2afad276434a0903610c734d09a4823079ba9b9a8e03d6e4178763b5b9af9b78ee8cc41e27541c26c98bab39639a58329a38f28e78e681282f8e4aa89a2aafaa5aa4b58ae3,
  0x146517146227b1d348c3224823071754640700029bc2751cf06d3049448ec88b5911cb9608b535635434b32317a06e27d7694ad99bae783e83182424221114213f10b0052467684ac24245d24770b83314376683182390121113f10b03d76770b,
  0x120c76c8560aab598808aeace87c87aae806d31fa7e88b8ac8338f58013959a7acd35534b34832d3212b01ac17876b45485d27d7693552ca8e5b5d2b12318333572d334a2b18015c755345a45844f8b53231ac03776a0ab1788780a716f08a177,
  0x18a524676897603d76745905e8189c081744d92c76514376631525ab5badb9b78ee41e27551d1348e43899bf9be6c58cc32027d41c26c98b825ab39639a58329a38f28e7aa98e582f91baa89a2aa7aa6ae4871aa4ac8ae3aa3b51b7520e1ac9bd,
  0x100039538187927d17976f04713a84904844e2af14104313f04244c2a600034b3497fa03776e29094b10682c3f31093f152f1509639a3a7700098c0080059c33118a048409a27c9c276b2b12063492ab34a2b234c2bb9c1ae576a55c18155216c,
  0x184e88988a8338c98f180153544c43139537c27d07003d771b5e9b8880ace87c84f87a7873d406d304000acd3172b317813a8b49c60504512bb13e764ae576e3480873610c74802fe14397e6e434d09a34a0909b99ba4823078a07879c5ae93e7,
  0x100034f34d81c9ca30e93a92e93034d2b9177086a959a95551718b848e32999b8e99ac9bc5532b18ec8449c997603d7718199248979c684db5dae7833ad1a988dbb557fd8d990e8179c80003b03959c796b31731590c1428de13f7720028ca8e8,
  0x13b03959c796b34d7fb31731590c1758de1427760029cb06d2fa93748008200038137c8b49ce00984a84b9cd9ac8a68a8a749679cc7fc9ab9ca92092497197b93e97a8e984e9cbb57abd80154a446acd34831727d81c96a17577497d05597397c,
  0x13166f3aeb8e789d91b8e5aa982f813b5d8f1aa78e1b5f833a98a89b4fb46abc8cf82327d20f9bd03d7786cf2476f99a203c72983383171f3e382390c8de14377704813c80f04344e2b692344c2ad4512c003c7748c583190e13f77284000054a,
  0x19495852f98da95f92087f92b9ce91c87b92a00044d38b9d28799d187581c8b403c03a06b77b77614377792097b4859d072c9499b893f8b98e98e888a9249c613b7162476f99ceae817976faed8d9b6091189a4262878d798b8d69a5963957928,
  0x1a89b4fb46abc8cf82320f9bd27d77d00984a84b8a69d58a89d49679cc7fc9ab9ca97192097a97babd94917472c93f9ce897b5db578db8319b89248d990e8b993e00054a4463b09c796b31731590c9d39b496a06d77c97d06397345a2d3ad22a9,
  0x19ab9aa84b9659d47fd44d77b9249499225852f948208f8da95f92b92087f92a91ca9085077c9ce13f77214397e778ae817976faed8d9b6091189a4262878d798b8d69a5963acb316abaaeb8e789dadf8e681282f813b5d8e3aefadeaeaab1aee,
  0x134e21b34b2063491fb3562318db8d92b04541436deb60911426287af085d27d77d8cf316aba20e76c9c382e98b9a582f813963aeb9a28e7ad6b56b4690e812980aafaa6b5f90b887b61b4909e759b480008ff0a47ba77e6ae9d59689cc3432a2,
  0x1af6af5b769d73906253926273933422a33762f462339c03a3ce06e3d46293943aa34531626494f71e3e07523e17863e20a23da62b3a66213a161f39b61d39661b3950009d600984a84b8a69d58a89d49679cc7fc9ab9ca34c2108169a0360247,
  0x14049cd80213b3fe1459ad9e41429e89e7a91a95ac5b648791789e39e274527741b273419af89e127a0709e0006855b47851a7f3398f617baf73ed39512a85c85b8fa8210a46dd1ae7111ab3e91ad3eb1793e732c29a1773e594f71e3e090b3c8,
  0x19f39f24ff8458a85512a859632e99894c99799591c45f06b44c04189d92589c97414105899697297c97f8449f181b935993afd9909349109659e7896ad33837562b29f09ef9e6afcae99ed9ec956b659ebaf15c627c9eaafb9669a603c0a1788,
  0x18d410778b02610881503242428010b03142b29398998800032732031910e00978a0504512bb13e7649ab9f984095c3611289f89f703d4748faa82145803afe9f59f4950af15b81ad0a57893025861af31674f99a86527741883f84796ead0482,
  0x196a09f78e25582831472f005261adb9b010a8f003042a78c96310778b30f9fb78aad800098c9869fa13e52026c8328d33222859c398b83c42602b96d10882c0319639a3830ad820b98d98c98610600842a78c27c98b83c94b424025000327320,
  0x17609fa32618e5622e145f06b9a892594814153a98e91f881ac08b893fa93756318172a0171f3e483f8a6967991a75a009689ff9ab37e72c9aa35a11cadf9fe9e79658e2ade4b89fd9f09efaf7afcae99ed9ecac3ac29fcaf137c27c9eaafb966,
  0x1863860a06858787af937627ca057643611289ab9f99f89f78408faa82145803afe9f59f4950af1a049e8a0378890f87a38b72c9e289a8950a099d7895b91fc09f78eb5daf8884835b00affafb96696a37c78f00a27b1ca9449403899bf9bea02,
  0x1b64ac44847971119103572d390f45b06338b72c13a78f93da07a0589ab0bad4b0aa0309f795b09ae2b083b3952b66b05a09b04037796773b03a9f885b02b0181c03709f79507b930b47b6495ea0775d30e72300947195b07042186582685dad7,
  0x18309848f282432331b8be00400879b0a58ba3899bf9bea026bb990a0e5b88dc2fa480081a9331291b9b148709cb10ab19d7a8888381fb0fb0e8de03916f79a83835b86a92f868381311866b0d9e5a0c9f4b6748547a0a40717980951729f2093,
  0x196793f9409489918e9a0006b3249ff98e37e72c81e91f8e5b139b616f79a8e1aa509e90736f4c0a022cdae579645f06a45805c45305513a78f071798484797a07a039e79a2858a7eb68b61884a79b0fb11b0437c79c1435222718328d3915828,
  0x190734c5b88dc79c071798a03484797a07b09ab1b123b1a11b06b05a09b0417679d906016aac10902b41a26590342728a00879b8bd31a179322187a0183f8485622e18a6aa03151a63211ca99986594435a11c8e2245a102c6a0f45b063ac09a8,
  0x18f88f79ba9b98e689d8408e38e0b69836b16b0fb0e07109f7a033e8e68f68e38b186f00947186a070421a98868865aa0376792ad7863860a0617679da039a2858b15b14820a79b0fa09b041ad79e53a1729f279a9cda747fc9909aba0ea1209e,
  0x19e80a17a4773b03935931abe383a168ad71d81ea9c8c6abdb5cb18aa2b16b0181c0a10371757a3794a0595b8c8b0aa03a1409f7a0840b6a820a79b0fb0ea15342a138ab0a099d4743abb674461ad09ea14341a138688ab37679203c79e176797,
  0x15397fd7fc990a0e5b88dc2fa4800828e99cb89d8e0a159372b2b1c9c59ada0ca19b1bb059d39b40391717a50b8a1899894c99799545f06a13a7359739fe93192f93887a9379e217079e1757a3a7cafdb1aa15a8ca9ab5cad5b19b6bb00affa17,
  0x1ae9a1c955b1da11b06b059d39e81767a86ae9ac9673432a2991a005ba8d83045861af9933167a6870999acbb17b083b39fcaf1555a1b31427b23e1ad8d503930e7a772f0052619b09af10a75083b963827981824a1b31430e3167a604113c80f,
  0x197798941f278988aac41898775d30e7a79683151a693f8979658db13b05ca2381d3486bb9924c136e31a1c099a5c422997a97b38831ea778e99999cba2248ca21a209d079e1717a59ab91bb1ea125bea1fa1ea1d9077a4a15a039e72b2b1c9c5,
  0x1b25b24956af5b23b1f95e81c8de13a7ad0069a9b59929ace87a8ca897b6d8db8e1b22889a23b21af79e5b20b1db6c95e13a8de3497ac066a7d06492345b2db4512c01459ad9e435734f34d81ca2400aad7945860863858af89e10701777a9021,
  0x18caaed584a32a312a944c04013a7ad9aba24b6e9f1b1ea125c6a2ca2ba2aa29a1e9fda27af7a309c4b20b1db6c95e81c8de7ae0069a9b5948ea2fa2e8ad85031fb6f8ac3546bb3497ac9aba24b6e9f1b1ea125c6a2ca2ba2aa29a1e9fda27af7,
  0x189c92e99697f45197d06a84699c87a9e21757a3a7c93d992a9db2aa8ca9ab0aa03a1409f7af840a07b10ab1b12b29b49a79b28b0e1767b07978f88f74857989ba0707ae8e60a5362a078e3872b69b02b289eaa179b47af0069a9b59929ace87a,
  0x184884689d89c99692e97f06b7b15622dda7c81eafdb1aa9c896ad4ab2a069e79652b2b1cafcae9a1c955ac2ac19509d9b1f1771429660a103c35b7b230a89d89c92e99697f45197d06a84699cb17b193b4b23b1f81c0a103706b7b121238130a,
  0x1a841780717b43324930bb32778d946a37a368eb8ba8b9a0600059658838f38896b17706d7b37a631a0a0946a36a3530f07d4863178ebb4b06ca3432248d0a932118155d2cc45805f91b91a4bb0fb58b1c234f2c145305883f84a243406a7d06b,
  0x1909b17b18b49b00981a3323e1ad17781c0a106d0374847b64812107f747e10682c49f10948a242009a7513a735973247172aa05542b983e9d782434a80031823e81081c10c03734d7b547100875d82617679430e72399995b27a6e1b6457e376,
  0x1a141767b0840b5cad5b19adaa86a79b28b0e09e7b81c297a91b91a4bb0fbb6a885628af14868b00a106d34e7b721289c38130e9965898ea7b59158288f28bd96383ba37a36a3530f07d8bab4b81ead9897b2a34329dac68aa895ab9ab2840a06,
  0x13b3b2cb1f8d534b7ba7b391299894c99735b7b292e13b05534d77397c34e7b74870a031b7a694638030c4847b6a36a3530f07db4ba937b10717b486357f19e34329d844941ac081b5871b05851a781e992ad9b1aa9c896b2ba9ab0a9e7a03a06,
  0x18668b194e959a989a3b4da06009471b17b1290b3c8af6af5b765893811781770717be8dc2fb8db584a32a316bb3557bc9aba24993b03870a9fa12b0d9c5ae9b20b1db6c81c8d57bd31fb6f8acb17b18b2db1f8d53557bc8d83048d788ba38b6a,
  0x10a09460713119aba18929acea24a988e6998b6e9f1b1eb4d8e39b2b70871aea840a06a12b0d9eea76afea399ecb2eaf4b6c1771429b406b3547bf2bb9ab9c09f913e79095c9f7a149f81ac7111ab0cd1af475a820a400386b86986a867868864,
  0x181c1ad7c12f9889aeda23b6a3b19ebaf148127da3b06b3497c0760991a005ba8d875f95796532027d8258329b09b7a968bf9c398b9a53167a6963aeb8e732c0c438931c13b05c4983365911cba3587daed584a32a316bb81d84da3a3220b231a,
  0x18dab609288ce2111489c352927d98b9a59638f210778b30f9fb78aa378aeb6f8ac3547bfa3a3220b2946a18929a90a347be9e75881ba06d7bd9aba12a249988e5b13b1e9b25c6a2ca3ca29a1ea1d7b8b4da061767b0b5caccb12b61b02b28178,
  0x144ab5cb14a99b4fb16b2fa3d01c1088150238ef91141c26e90a42628990931b0a13230b31767978f748731548f327902a9821399f99e3c88b232d7038f849933948530cb6439438a38238017806d7c24072448424069d48a87fc9d59cc3497c0,
  0x12ae8ff7c40288dd8c2a9642528141b26641925d3200a931608e31408548c31b4823004802f700875da77a0630e723176794851a7f7c239512a3830fe38b11438810837e0e737c0dc8fa4bb36b4c337d4c03734b63588f93810f385ca8285b0a4,
  0x1a47a46976a45ae79c8a4495c9a0a43993aefab0b33b3284da9827c7a9aa0071471a0684eb68a893b1b31af139537c3490091777ca2bb9c013e7909f89ab9f99f744799497e474a82b12836b16b01a42473980a40b781ae009a4146c980a40b78,
  0x12a154a15e24645327b1e4a479ab59c1e7a45a4aa492af2451ab125a43b6eb1e902aaf8e1b5fa9886faa0a468fe71f3c8b35b338b2a07a44b21af7a309c4b34a25b1db66a489a434932c9eaa1727d7cb16483fa352451634817c05502ab87a9ab,
  0x15502ab8d79aba38a46976a45a4eae744d92c7a827d7cb47ba4d7ca95c9a08978e6a43b3789d8dbaafb368e0ab07f6b33830a41a4ca3da4932d29c10f038b5db68a893b4af4b66a489a4349a4b4317ccb5e9a9ace48e961a3498f891341a13342,
  0x1870a9fab01773e51433e371e3cc10e6d94317ccb33b323bea25b1db31af1a4ba511635502ab9aba4699b976a4aae7b35249b389e434d34924613f7cd2fb8e95841a69cba224859d072c31416407198f891341a133422a154a15e246a4f16389a,
  0x19c8a07a3db36b22b72a49b09ae2b12adca87820b009819e195e10e09f9587d147003c7297539e4009a567ab356a55a54a53a3ca52a1d7a103c7a81777a9a1527d7c1b32840adcb02b2f13e0091427cf7ab03c7a827d7c113f7cd2473e4993b03,
  0x1a591767d3a918bc8b98bab648b595e17016e06d7d28b632406d30398e92191f9e027b1af9c631626541b01691607198f89134110902baaca1342728a9033422a132218731516554a15eae19cca0fa389aba4581a99303d2ad7fda41b6db3a818,
  0x11777d47971754644857980708507d2b6f89a9c18d755c17fa389ab99ba4581a8e888f97699359d1e403d2ada4127a453b3ab739c82af2458e61ab1250a5362a4ca07a3d2477d1b728e3aef4b89fda1ab3ba50afeaf6a5b9539fcaf132ca5a10e,
  0x1993b36b2288ba475851a7b21af79e5b20b3eaf137e34b34827a1ad95e09f27d7da1e759d1e427c7d332d29ca4384ca41827a3d873999887b2db3da5927b7d9353a38a4599387086fa420a1355964b08884a79b0113f03ca5c7a90714719e1009,
  0x19fe993b35a418e6b6db3fa3d8e38e1b5fb5dac8b14adcb02b2fa591767dc7da27c7d327b7d932d29c89aa45a5c9a07f6993a43830a41a4ca3daefb7210f038b17b12a89b2db3da594317dbb5e9a9ace92987a8749a82791ad9435921d5b6d942,
  0x1a45976a5c9aba4a81a9fe9937fda41b73b35998ab4a3db729b24c2a2ba1fa1e9fda1ab3bb389ed9ecac3b3eaf1a4b09f7dd8b632406d30398e92191fb3a9e027d1b19c6ae832c29a31626427b3e694f71e3cc10e6d94317db89aa45a5ca4a7fd,
  0x178606ca347b494194293b2791d12751cf5871b05851a757f19e9bc8ec84eaf8960a9235635434a80030f17827d7de22938831d9b68aca2d9c155c17f48c0aa99b9fa985a3a946a1887b31777006aa3447188ba4727c7d4a061767dc89a9cca0f,
  0x1a2248ca21a209d08789629618507d293da07a05b3a27d7de34329d992896a518e55532b18d1844a628199c9976ae7817a57a14840a5681ead9897a9c5bba61a60a5fa5e8387dda49a42b32b09ae2ad1b19a99b4fb40b00981a3ea5d07d8b7176,
  0x1a589c9ae781797613e7a895ca1481e9598aa9a39a1826a5da429a2b15ad1b19b52835b0082434a32d27c95e09e9a61ad7e038399791435b2dd91356318e5971db32778d318172a0183f9749725542b9b03935931abe9993211ca59131d933938,
  0x1a401ad7e08b17f69a3ac6a4c10f038b41b7834a27c95e09e9a64317e111c4c638335b2dd91491356318e5971db32778d318172a015542b983f9749729f19359fe9313211ca5532b1abe59131d933938a2293cabd9309a9929abb844a62819a4e,
  0x191f91e87e8e58e187faceab4b22b21b42a26b2eb23b3d06b09f7e33248e598e8d191fa62a4ea589c913e7a8a144479943e30a099da637c49e02af3ea27b3e671e3cc10e6d94317e1a3db09ac8b080a39daaf134a27c95e9a609e7e20cd821980,
  0x1a07009a6ca6ba0da30afeaf6a6a952b66b3da696e7a9821399f99e3c88b2000008a687868bc8ba8e993da0706f9deaf9a9295e06a7e70cd30fa67a663ea8219802ae7c4a40b781ae008a65354a389a1a423b3a649daaf134b09e1ad7e40b0929,
  0x11767ec0fb34f7ab87103c7a827d7c183da439939feaef872b43a69b41753b34b2eb23b3d13e7eb2c003c6ba9c003b9c49e435780c13f7ea2338d138b325a628ec9c9a14840a4483d3606e627c7e206a7e793d81ea9da9cad4b0a34b7e4a42b43,
  0x1b693abb6749947a0a4a6d00386a86b8688698668670707a994e9a3826a5da0685db693abb674991770a427c7eda91a4ea588b927d7ba8e9ae889aa5c34a7eaa4a8e69939fe06b7e38e3870872b439c0a69b4113e7ebb5daf8a893b4a28af1a09,
  0x131b79b8bd3220b2a3648e3298b9a358b8a378ba8e99bcabb8ec844819a629c9817976ae7a4495ca1481e8aa89789295989a895a6d27c7ed9a194e86434b7e4a429a3b43ac6b41a06b10b68a99aa1a79b2f17709e7ef3439a186b868869866867,
  0x17707fda18ace88b9c8a0f87a9ab89aa4781aa5c97634a7eab73a449a083d27c7eda98a6d94ea43998864aa09a38268739b2a68a06356a70a6fa6ea53a2ba1fa1ea1d7efa42a65b41b5cad1b14b61b02b2f1777f017983f97497234e7b74870a0,
  0x181a34a7ea89aa5c9768e9b26a4aa6d06b7e3ae4b739c04980c393cabda07b1eaeaa6913e7eb1747eca42a65a3da5d1777f0b45b3ba50b24956af5b44af1a7131d8ac48c0aab6f9c155c17f99b9859cc3497c09fa8daa3a3147a631a0a0946317,
  0x1b0d9e5a0ca28af109f7f37e6009a734750a47591ad7e4a8ea71af87bb9d834b09e7f20db4b57fb2aaa7255074f37c2fb83f5841a624517f3147a655d2ce9a39929844c136e99931a1c099a3171afa0f5c4229a229ab38831e97a97b93e27d7ba,
  0x17e6009a734751ad7c90a49073555ba8d830748309034b7f209f7f3a8ea71b6a3b3a649daaf17f509a9fe9b91ac77e1af44a89d0a5362aeaa8ea71
]

def certLeftp7 : ℕ := 0xb76b71b62b53b49b3cb39af5ae4b27b26ab4b1faa1af8b14b12af1b06af4af9af3af1a88aecaeaa85a7eae2ae0ab7a85ad5ad5a98aa0ab8ab6aa2a87aaaaa1a98a77a97a94a8aa86a79a80a77a1a9eba659e5a3d835a56a2895e8189eea4ea519c49938709c89dda42a3d9da956a3e9549d99d98948c8837a33a2d91b803a269d98e0a27a258b09fea199de9d99908df83783381f8338879f19d79e384e9e181ca0d9da8c89a184f886a0b9d9a0a9e89fe81fa089d69ea9f689a8089e99e69e49d79de9569549529dc9da9d88d687084c8db9779a38729c48f697591e8099b18878338d79b391b9b18df8859ae88499198486283e96489289380d96496f87f87b96b8c595783a8c79648368268b895d95595395194281392f93a90e8d192889283181f82382789d8348c68c58fe87383584f9048a386d8e689d8e38e18718e08868368838278728d28978aa89489383784c8c38c08818b78b68a28808ad80a89f89889589388c88688588482087e87684f82185785285084e84981b83982081f8308268038067fd1af1fd7f138238034c7ee1af2b23b37e97e800771f7e60a31ac1114b75b95b30a07df7d83b417800951b7cf7d034e34c4c24b87ce03b24551c1773c90092c02534137ba2a66ba7c11277c97c877e3be1787c34ba09f0bb3c20e60aa08f08607127d4b434803b4864841074c25be4ba5bc62817b3be3b67ab0db7854874855bc4b809e3bd31906f3b132d1423817a27a10d07950a35562d834a7873b40a31ad1741ad7943e579214279035416c3532080f02b262800978d29d0f10cf3c83b43ab17216f0fb27f17b2493c23be62817814203c78778775300017478627c78506f7873be1b10a36287bb00078077f16570d14238127d1742587750052aa3097736ba04238377014575376d1782ce0505c54c009f32540233e31108f00436e20c09f26137f3643f401801375316c0012b80b01d038806b75e00075d75b0036fa10f71f0a57550091b73e623e11c0f02dc1431111070e60db3770b000032700010a01b26f00831674f26474d10f74c7112b803d13b2c130e3175ca4c70044034011782b82c21c21b61b41d701c01237e03c3182bd2b313a7353d173248e06a38b72c1761707292f57287272477263bd3b63b43b33b13ab6283c872338f38302f1cc1a832900a0974211c81a21a11ac31f2fb3042f50a871d0961783090940a136821d31209f35f0062121b944d13e1d43253243f41ac0a10051b104e30208c1b900609c31230a21d36814371f1ab00471423e32e1dd02a37a2333e92b31ab71227709833e0a110701401325c6e73141b01ac34b17317116f38f34f0c30c17034543bc3aa6fd6fa10902c02016f1d430e34d00233729c2492330f938837e37635b3c007000437c34a0860d937e3530e406d0066f31aa37a10f14c00800601c2672fb2ad1f23423433d278671e0180120112583146e90a808231e3032fa2f106b37e06e00529a6e71ad06b31d06a1cc2a43700051611601691640d90e437627d4276dc6e421235f0ee2080d50d41fd36f35535434b34c5b31e51e31e21e11e01b11e61a84553c53b93ac39f39a6c908108c0960942f930230900237c1732762721786e138735a3633750033bf3b51ae3883432491f233e2f500a0c542041f41e41d1756dd6dc0d14753623de3d975217707b07a0790782ee06d3d83d74276d940440713d18b1852dc2d400103d2436cf6cb0093d36c928b2530ce0a009f3b33a53dd13e3e10083e03cd10f11a00010b10728227b0003cc3cb14871e7ba1ad3463943c72292cd13e6bb2d32b20650496ba10d0030ee12510520a14145d03934a45c45b03714517116f44700103b3ff75234213f0410402a93481423e278620f69f
def certRightp7 : ℕ := 0xb771a5b63b55a889bba57b308e181e8e58e5b1bac79a2b17ad6b0cb07af5afaaf4af2aa39cfae4ae69a29a2ae1aa091e833ad6ad5831aa1ab7a99a88000aa2a868300008b988ea87859854a782b2a19a689e6a5d820a579549d89759dea58a56a508e58e19c09f6a23a41a11a3f9d6a256289fc8959908df9d69b69939c59c4a289b12b2a269d889d954a1a9eb8979d79d79a282084f9d79939649ea9a29d69ea2b2a0b8978c69a29d79519da9d89e99f18369d681f9e19c49929ee9e317b9e58339df9dd9559539519db9d98d787396489796c8f28e08039089bb00603887084c84e89a8d68e58e18878869af83789a8278618338c589589503683e97091e91d38383e9598c88c68338378308b995e9569549529438e493493281f8e56f389482082690e83191b91989383386f8e385981f9058118f48128138738e28708728df88588483087186c89a8c88968928867f68c48c18bb8b806c8b500648480b8a089989689488d88783783688387f87785885a82385306a84f1408444af8368358318278088077fe7c85b817811121d2120717df7c33b309e32c75d3cb1ac39f7c94c335535434c3430095bb3b327c09f16f13e1431110fb0f03633493d300917179471f17803d30e77f06d03734a13e3600a51ac0a47120001af3751ad3263c54b63213173150020001a80db3e13243124c03763753643633a575b7803b903d4b427a0a809f36435b35a78031b75b3a549217631207103d4ae03739a17855e4b575b78039427c17800047b71f1771ad0a51073174b75ba34c35a39f75d32003734d3427803c53a508c00634e75b3d93e17803c039a1ad17013e23f3d83e178017606d0001753d83d73c53943de3dd3c777f7537bb24714017838331509631417114055106b03735744d38b5873e13d120d6dc35445022936e1ab06b24149948517710a5c520e13e3165ca5be20f41a4193d224703803717327738b07000374c30f2b20a003d3cd3cc00335a24431871f38e4c74b935b6cb35635534b3492f548f6fd71e00410c10741d25c3192470071090044131aa34d72973545258858a23e38310824323f24545055634e27927527341d41838107031a55455313e45103b10d0b032400017617817414347a17944700954b3b93b33ac3a539f39a39400647b23e5ca42b35534959227c31827b27927527327759158558707148c1754851ab38148510a4ba5bf3834874b81745bd58905004235659248e10b2b31ab13c34b13b58748234c17216f4865883825be5233c71ac10620d5cb38f5971074c25c771f7ba27d1a541e31907100300410d10b41800871e3aa1ae0a107b07a0794cd4b417517149827c3bf3b020b36100410b1070b05934841b906c06b00939438a31a5d04c65c65bc3c209f10c1fd5b94804b42085bb4b609f00820f1ac5c64c352b20e17610941c06d3483774af5b31457ba75210b10910741931600517517148d48348147b00238807000000732c27d0a148d3095903425c514224123f24355131531737c2b307027c1793805bc4b937f1a51a337d4c15bb4b74b55b91f227b27927727527358659d5842b23c83be3b63b33b136116f17317517148148348406a37e00627827417a0714cc4b84ba4c209e0003b71b009f0a15d15b239537627a4982792772752730061af1793760714b91b127f78600617517317116f47a00217b06f17943023f24500524124345e55e0366ba00914344724624914300300930f3420033bd3b40a35217872107532133223263e900402c42642500210f0075280000000074ae3ab62838945914203903703945b44e13f00400031832c32120c00513f00134d13d13b0013d32452412a403c3d213d00034800513d13b44d34a1447bb000008534

def expandp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2038 then sym :: acc else
      let shift := 12 * (sym - 2038)
      let a := (certLeftp7 >>> shift) &&& 4095
      let b := (certRightp7 >>> shift) &&& 4095
      expandp7 steps a (expandp7 steps b acc)

def unpackp7 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp7 5 (w &&& 4095) (unpackp7 steps (w >>> 12) acc)

def certTokensp7 : List ℕ :=
  List.foldr (unpackp7 64) [] packedp7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp7 : ¬ FormulaSat formulap7 :=
  check_sound formulap7 ((List.range formulap7.length).map Nat.succ) certTokensp7 (by decide +kernel)

theorem lowerp7 : ∀ s, HasCircuitSize 4 fp7 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp7 rowsp7 rowBoundp7 unsatp7

def fp6 (x : Fin 5 → Bool) : Bool := (4294766080 : ℕ).testBit (tableIndex x)

def permp6 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp6 (x : Fin 5 → Bool) : Bool := fp6 (x ∘ permp6)

theorem depp6 : ∃ x : Fin 5 → Bool,
    permutedp6 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp6 x :=
  ⟨wordInput 8, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp6_false : (fun y : Fin 4 → Bool => permutedp6 (Fin.snoc y false)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp6 (s : ℕ) (h : HasCircuitSize 5 fp6 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp6 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp6 5 :=
    Rename.relabel_size permp6 fp6 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp6 (Fin.snoc y false) ≠ permutedp6 (Fin.snoc y' false) :=
    ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp6 false 4
    depp6 nonconstant rotated
  rw [eqp6_false] at reduced
  have := lowerp7 4 reduced
  omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446744009197486080 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 9, by decide +kernel⟩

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
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 9, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp6 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (65152 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 7, 8, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 4 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x18741ac0071af0e68732b270b1ab0e2ae58713f01a91441a71431a51421a314109f3ec86d5d05b287030e1b00a24cc70c00b86f2ad4b02a74ad2af4b12b14b22a94ae2ab4af86e1ae4be86d0a52b270b17c21086c17b20d17a20b17900021286b,
  0x188924823e037728291ae828cae751688688500f88410f01010b00e10900d10700c00088300188288188087f00035534887e87d2ed03c46744703eae646887b14146d87a8798783578778760e43432258758740005b23aa1ad0a57152253420e4,
  0x145430faea30b87b14347555919e03b89c89b88eaeb88d24772a47589889789624318e89589413b0451410648935552fc4512fb5512f344d2f2457316aea72887dae989087888f88e31c88d3557291a924088c19e88b2431aa88a55c31d000355,
  0x159d39427b07073219355619831a2a98a78a621115952029f31819055418c8a520d45a8a430f18354b17e2464f313a8a346d87a13d46887987b8a28a1aec20b45989e41801288389d31410923f72e00589513d04613b04514105d4512fb44d2f2,
  0x12774842754832734824980d88b586d3943863618b417573508a1788b34cec0e8ae00037634227a17a0717348b3088c0e8ae07073259c21a8aa8a886d39437632d89930e27b7338ad0d81730d78ac16f0d54993938abaed8a806d39517748a86d,
  0x138638034232d899af15d073821c27c00a27921827721727521627321500036127e27a59c73700a27d21c27921859d393af03558b68a927748127548027347f4980d78b786d3943803618b417373639359c21c8ab27c00a06d3708b68a9279485,
  0x148d0bb4860a048008e000c0f27a8c38c28c117173a0dc1788ad0d816f0d51770da1730d78ac00036132d17a8c08b30da1790dc8ac16f0d5499393af039559c73717373617573507173427b7338bf4cc70caf4af3af28b6aed87339528a86d5b2,
  0x1b03b02c12c11c0f8e38e28e18c117873b72923f46703d2ed44703eae657a8e027800a13f5851435c01415a227d1ef58d3664880a98df8de2771e12751ce2731cd8dd8dc8db8da8ab8d98d88d78d6affafe8d1afdafc8ccafbc10af88b68a9af7,
  0x100a2774842754832734828b6b058b48eb48c27400a27748d27948e27348b8b627d49086d8b48ea00188103d2ed03730b8e944703e55919e8e88e013d56813f5841435bf1415a127d1ef58d3668ab8d94880a848008d16e8e773a8d5b048cfafc,
  0x18ea8b67878e4c0f27a8c38c127c74048127600a27548027347f8b6b0527a27807017373fc168f7b1003c729876c578abb0bb0406d367b0aafc1415a38f0b094880aab08c1317273bb021774898eb8eab06c11c0f27c27a8c38c127973e485278,
  0x113b46723e72987d87b8fc89087888f88e31c03c355744268902389377901591200900b120a106b8fe8fd31603730a45606445505d00088f87e8fcc161430498fb8f7b100008773141448fa00a27548727348627748817673b17373f27973e8eb,
  0x17495bf89787b13f58413d56887827c17814013a16f74889232588190e8e990d34887e90c8e708e90b90a909908907906000386905b1390473407000227b1ec06d36806b74358c1ef90038437635435134231c2b39030a106e27d74500587987a,
  0x1210593207925924923b18b1791e3201feb1691b91ab1517748a8a827a7409199029018fc3557448fa9188d8917b14b049168d2915afdafcc17c13b02c1271f913b00384889af527c8c39120a100307074a32545b07191191090f90d34c87e13f,
  0x127d7453557448fab0bb04b0aafc31929f3152968ccc1352115951d1548ba9358a0b1b87bc189319308c68c792f92e38437635130e8c48c39120a100374b00192d88145f07787f13c92c5c217492b74813f74990cb199298f39288f2927926597,
  0x127b48a8b6b0507093e00192d88193d8e913a92c5c087db209298de9288dd93c8da8ab8d9affb1fb1e8c84930cd48d0bb48008e8ba93bc1ac19b1c9398e116e14093893717674d8b308817b08cc0e00030e1789368b3088c0e1794cf8ae07074a,
  0x1b2887827c1768e194973c9480714cfb05947c1cc578f0b0994617574fb15918b268d5916b258cfc58b23b1bb22945931936b2137631f94494316e9429411787501f694093f8b586d38631f27c07006b17574f48727400a273486279489277488,
  0x1945c1b9368ba947b1b8e6931b2137631f94494d94127c75600995295195024747589790c8768f4b048f38ceb29b0313d5688ba8f294993e94786e8f191d94f94594eae9b1d48f0c348c0ba4880a847b084b1c94d0a194c94b58416e8e7585947,
  0x1b2dafeb2cb29b24c10b1bc1d931b2138437635131faf19417592739265c63de5932094c3131956b120a106b95500188291095390f00035534c87e9543d59018dd35531c8da9118ee91017275395390f13e75017574f94bb15b2bb1493eb2aafd,
  0x188874b966b048d84bc3c3afc8d296538525309f3bf964b34b03885b33b32b31b30c1f86e93587baec95ac188c793093192e376c1e5c075a00995295195024747589795487d90c8768fe955af036858c1ef07173427b1f658f1f727c7568fc8d8,
  0x197897796d97697596c13e9749738a306b972971459324970b37b3600096d96c96b03d09f75c33f4640828bf96ab3539d4ae0e53422ed44704200087032d9690a496814375b0058fb14304213f06313d06213b0618f58f645631a03c75931e967,
  0x19858988918c603b2ec984b399818785b298052051c97f9053523429758b903c8861417605b793f8ab97e90497d97c97b93e9478aab3887838690524714107027c75f0058fb13d06213b0618f545631a8d48d88ce4bf97a97975c14375b8cb8ba,
  0x146813c98f46787b87987814098e98d8a346d87a13d46813b46787b23e72a14347500089b88eaeb03c98c98b369176746b3c36598917949027c75f9889875d073831529631929f8c0360339c2031f1a655b315b3a3165681c2464080456064aed,
  0x198099aaf194294188627c76a4ec2449994ea8949949118811069984f310b5089958918a18909308e900099123e21110e99799600989124747595095195287888d99519524200988b89455730388a99491188189189099387f87899299188d990,
  0x18e45b29a132d8b99a099f0a176d48f95a17874c9318ae27a73400037634230e27827627427217a07176cc1c9558fe00099e34899db3f93887e06b76bc1cc57b0994694f94b99bb1593e945936947b2baffb2ab1fc21b3eb1b995b22b3d98d878,
  0x149090990b17108e16f08d90690790806c9a676c2791f458f1f72751ce2731cd5851d32771d85891dc06b76b27c76a1439a59a47608d89189a3917b14b048858d29169a2915afdafcc1f52115951d154c23c229358baaec87bc12873b40c18787,
  0x13bab129b735377025e9b63863719b59b435274214000599590c87687d8f4b37c249acc23b43af23431cbc1957f34487837699d9b209f03c06d76f23237c34d9b19b09af000b429ad9ac00599699098c9ab9aa4890acc209a99a89a7176006179,
  0x199bb45b368abc25b43b2f06d76f8ba9359bd86ec1daecc18b3d8c79bc92e99a8b99a09bb99f1777733179ba8e655a1a68828a124650988089d35535231f14210b03c13d77200587d90c03b89c9b914499c98e9b825e9b638636f9b59b400048b,
  0x11a63261ba8988969cb2431b18939ca55e32a9bab498a189f92d93093d90e9cc35b35735223e91299f13b77488c1a68969cb2431b18939ca55e32a9ba92d93d90eae67729c9b489c69a89c5b479b09af9b81439a59a49c47709c3c269bfb19b37,
  0x138237c3532ae8e214213d9d031e7760049ceb179cd91eb3b31f1a63201ac3261ba8989cb8962431aa9ca89355c3219ba88245f07788013c98f77498d8fcc1d8a189f9309cc35b9b935196b91299f3527751b39244270319c99cf9ce9cdb3b31f,
  0x191a99b000927385b139d30061739d20cd16f0cc94f91a49238899baf037158e1f6aed8a886d92797f31f17607027b77792b08d94f1730a11710a09084883699d1b3c36558d1ec8a827a4bc2471a5c20aed95b94a9358a1aecc1889d55b52497f,
  0x10709da0068eb16f5681730a11710a027d76e9d1b4d8ea27b77731e7768d7b4c9188d59d79d69d59b69b1b4bb1eafb8c855a318b4a8ba9bac120373139afaf79b545706299389d9a13533492b39598e21429bb99f13d7790cc9d4b1694f492388,
  0x18e29a09bb99f17378076614277123f9a45a116e8e777d8d4b0fb50b4fb4eb088c837c34c8ba9dbb1b87b8c6b1c9399dc13e9ad03c17277e76689798d87bb278901415a28789b934827c17898e17177d08e17092b08d000b138e19db73c94886d,
  0x1b03885962c2a86fb30c1fc1a935b55aecc187539e29e15b252432dc1e13e7818923139104570619e0ae67798d6c293559d93527759b806b37692ab0f919966c289d596eb2fc17b539358ba8f01415a38a0c27b52930c18af78eeb519a18c4943,
  0x135378375327d1f890b90958f371907906b4d8aab3887892797f38035317813f0701767823c99b5b5d3527759e61435c28b517477e17378027d76fb4d177773c2d966b5b92a9d8b0f91996eb5a9be9d6b4fc2c76d3849e375a873973964b58c2b,
  0x123e1ad17797487e88606b7851a689889600031f24824224023e55a7840009869c09a79bf48b36f99baf03719b49bd176782b5fb5e9e99669189d88df91996e9b69d696fc2c3ca914c2eb30b068e645405c8c69b50009e89a12b393913f9e7886,
  0x1785b24c2f9f19bdb06b4903d31ab6095345706390f7878e49e89a13528b99ee9d08b37879de3569ec5881ddb5e8df96f9003b499d9ed06d87e09f7869793d00a174390135531cb3a31755a784c269bf99b0009804583bd38535299d248242240,
  0x1b4c06d7869d6c2c7889f59f49f33852b39038c213f974b6427d7897438abb65904917b14918915afd9160009f49f399d9038c213fb640a178800988b98c88a9ab9aa4890acc209a99119a89a7907910908906b63aff918b62b1f916b61786b3c,
  0x1c30935b30aec8e6b1b9534570639fa931c1871f913b009a19f99ed10e95717878c746918b68916b670009f89aeb1306d9f77578df8d68de8d0b613d18dd8da8cc8c98eeb3017275386e94fb1d99b87898099a30eb669ee93788606b78a7788ab,
  0x1873964963b6fc2ab6eaf2b288c792e32dc1e5b278d99801c10bb6d41f2aa41d2a1b4631c1ecb6c9aa31b1e493f9fdb6bb6a8d790b9d79fc907b4b917b4a9ec9ba9eb8829ea8df96fb69b3c78a27d78903d31a177787353783945936885c1fb1e,
  0x11c52731c427b1c827d1ca57e345b3c340936c2d8d3b744af39cb739fb3762260a139e5b278d88595d935c18b72b6fc2ab6eaf28b6aedaec94a71f913a0232dc1e52478e9793be0a139da014ae0e5b71342734a00948b7078c3849e375a13e781,
  0x18df96fb24b41b2386ea08891b1da07b609f19fab1cb759bb06d03c88613f792a0945f20b45e884a08a070072ad9fe10b01d10901c41d2a141f2aa00031a318a0620e005791000a050052a2a04a0300032131888620f7901c727800a2771c6275,
  0x188603c79445e10ca0d45b10945910745871f9e110e008a0c00410d45e10745820a008b1720d16b91e5282c3b7679131b1e4b6b20f7908d73201ac9d7898b4b896b4a89355c3219ba8829538d84bf3c9b5db6c9e693f8b5b6a90b9fc907b5fb5e,
  0x18d84bf3c9b5d9e68b597e91c48c37b1730c516f0c348e3848d4b79b50a0e9d5b69b78b24c32c31b4e87b8c637c34d87859259058597593ab758c29e788606d7957718fc8f4b37c248edb77af287b8908c613f79287835234893ab751429bb06d,
  0x12075841d2a21924a20a1f922a1e5911feb7f8bec59b7ec33b30b7b87bc12aecb7aa0ca16af771f44fae793a27b20ea159e7a142107979793bea13a019af3513123482f645405ca12a1097796d97634297596c974a110478f5a1003c7941435c2,
  0x1797a29210a2814110e9e7a1427c799a0d03b10903a1070394312df86b95c8a032d78e930a27a26b80a14a24a23364a229fda0197e98597c97d97b140c1c995954a118768dfb0b8d38d48f48deb0a8cd8ce8f3b613d1b0d926389377af0795593,
  0x19ac96fb69b3c79b00055c5514543c39f4a2f9aeb81974b6417679c7789d8a2d9199d6a2cc2c79a00055c551a2ba2a99d9038c297487e06b79b2f39ba8d403731d8ce8fe00055c5513bdb4206b87e0a179a00697c97d97b93e8aa8eb9daaf727b,
  0x148d0bea3117679c27c79955018aa20a1e55d1acb7fc5ab1ec34a178988bbb84984982983981b49c35b82af745505da29210a28a25937a14a302f39ac9ba9d903730a06b37696691996e9d500055148c45496db42b6409f79d89231d0392f38df,
  0x127b797b8b76e9b88f4b209b3b8ab3579f925a20923a1ea30b7f964b44c1bc5ac2a962b6eb899dab1bc37c36b86b8596ba25937a1406d7a034c8d5a318cf17678b0003ba9f3a32a2e06d0a179f31d8fe9118ab0392f38d98d48d58ce8cfb6179d,
  0x127b79794b27d76b8d48cea20965a1ea35a30b7fb8cb08b43c5ac2a96286fb308aba17c35c3706d7a0c36b86b8596ba25937a141767a27789d8a2d9199d6a2c9d59f596d2b3b1306ba3598f07613d06945e333458321aea32f55d1ac5631ba8e0,
  0x187032d9449740711777a47718d49558fe8ceb613e392893caf07a04930d09bd1767a2925923a30921b8cb088c8c38c2a962b6eb8986eb8db55c36b86b851429a0a36a140707a31268de35531d8dd9118da0392f38ee55d1ac55018a9468e08eb,
  0x127db93a39a141767aa0478f5a1097796d97634897596c0a49687a93998c0b74b739fb8bec310a17a586d9758b90a4a3874c17909cb928aeb91873b90a37b8faf286daf10710a17a587139e09f3ecb8e5d128937634739539947b0884980da000,
  0x10be1767aab98919a1f9d5b7f964b9ec32b9db9cb9bb56b9ab30b7bb06c37b87b95a0cb94b93a39a1427d7ab76698d1427a3a30b9903d7a99acb4d9dab98b4ca2da1f9d69d5a2c921964c39afab7eb7d962b97b32b6eb89b96aedc37c36b95b94,
  0x18bbb89b968a0b55b9fa0cb40b94a28b2e9797ad76698d1427a313f7929d9a41b8b7aba309dab98a1f921b8cb77c38b9bb56b9a628a40a3fa3ea3da3ca3ba3a29294ac36b95b94b93a39a1403c7ac76698d1427a3a30b9903d7a99acb3c37648d,
  0x1b80a147af0068ebb1627b1fe94b93e91a91b27d7439198ab902a43901a20b65ba2a1eb2db7fb2cc5ac1ba179dab848e60717a5c1a14104f930a16a0caf790fa12883a29210a28ba1a1413f7ae05ca10ba07aca21966a1f96e921b9eb43b7eb7d,
  0x1b34c3b93fc35995c1998d9fd87832631593a94d9389371757b132fb3a2f35631ba55018a00035b34832631587e2477b07a399598da3013f7aea118d38cdb617adb98a1f921c38a17b9fb72c3ab9bb56b9ab30b968a0b5520ba45913a44887a33,
  0x189d326ba5ba49420a493727c7b3771c57b099461757b194b8ab8d4a438cec58b23c3599587b8c698d878326a329439429370a17b200192d91093d9e08e89902477b092a9299289275972109664bc3c35c1a23364ba38ab8d49a28d0a438ce914,
  0x19b106d76e9fba139af9b0000a2ba2aa32b81ba73497b487c07713b04c45e32e4512fab3a2fc5541918e08d6c293558b717277e8eb27b1d2ba6b479af9b8b208f49d9b8a9b3a41b357b2964b44b77afa962b56b57b6eb23c3599594ab2298d8c7,
  0x1af2aed8e6ba99da8c64c713c878a322471ad1419e735a7b87719558fe8aba43b617b63497b427c7b3b8cc59b33b32b31b30995c3598db558c789d326ba5ba413e0a49371407b77718df8f496f9b300099e348b3f98e09f7b60929c5ba88d58ab,
  0x17b035a7b8bad9829839811407b7bac973964b58c3ab33b32b31b30c3cae9bab89d32d326ba530eba40a413e7b93649fda2d97e97d97c93ea221710cd27d212a01492388596389985ba28ab8d88d49d8a438d28ce5ca3e7b613e29148cbb53baa,
  0x1a468ccc34965b3009f7ba93ec3514104fb49a388c6b6090fa1287832dba5944b759ee88627c7bb7929e99d9966a4196ec3db23c358c645405cb1ca069ed07088609f7ba34d5841d29d98d593fa419b197e9fb97d97b97c93ea1327d7b49af348,
  0x13e392893c4930d01767bc000a2ba489f33262b3b8113f974b6406b7bd0fb9ea8d08fe965a359f59f4a2f9aeb8113fba706b87e1767bca23364a229fda0197e35130bb16bae91aa479192471919025552fa90191194b9f1b65910ba2b2d8abb2c,
  0x179fb3c7bdba23497b427c7bba1213e7b9bac964960961b579623272d9a4a31429892341c016a1e921885a1aa1ba1c51714d52f175a1721116352478e32c2e1ae87afb1ec34b6eaf2aed86b94a8e6aec8c7930a0c000c1ea497578d68fe8d0b61,
  0x1af07bf8d8b2dafeb2cb29b24c329da8ba0717a5b06c19b8652352130e99da15a4b99f0a17c00049fe10901c41d2a041f2a9b762a231b0a49a99d1907bb0baf17678b8cbc3b89fb1b71fa4c8e45235212b317810ea4b0a100806d7bf9797860a1,
  0x1b8e37676fb998ccb8faf28e6b2147a99da4d03c06d7c20c73232d0b1891fbb29c1a053200be48e37f91ab79a0eba89d5c17bb189fb1b71fa4c8e452a5282b317810ea4b09f00806b7c1a23365a22989a0198514000599587695487d90c8fe955,
  0x15354312b31aaa2e07100609f7c603c10ca0d03b10903a10703900010ea4f99803a1070394312dfb762e132d7394993990708b87c2936b5bb5a8be86bb84c1a00729293006b7c1c1152a52830e99da15a4ba3999f1787c31ca343a4e39c57e345,
  0x1a54000a2f9768b9a2e0a209e0711767c808c17a006c0e0008c2a54a0b2e00032dfa5332d7391760068ac8bf1750bd1730aa16f0a84993991ac00748d37ea52a009871a712d1a312b1a5121919a511a910da2db73b4f9d5bb3b78b778bc8baa50,
  0x1a55874bb4900a483b63b42b321220a1ad1770710060a57ca791a595272bd00031e31a31821220e0057c900690a909b1648535a48b37548c37d38023cbb73892695bc23bbb65c5266a58a57bb5a56a55874bb40a487139eb24b8e8ba376347978,
  0x19308c6a29a5e17810e0711ad7cba0916b2111635282c3524a5da0b7c920f7903200be48c37d38926931b0a44873639a948535a31c98b36b5c52669a748b37538224738023c385253bb75be2465bc23b5c1250bb6bb9a58a5ca57bb5a53bb8a5a,
  0x1088a531767c78ae8735b37cc1ad7cb09f7c6c3f86bb1baec8c6430a659e18c49580711787cd007c3e1af4deae587139e0003aa1b01ac1aa0a209e0715b37cc727a6030e7a5a490a0a5f7caa0ca531767c809f7c68ccb34c2286bb30aecb1ba4f,
  0x10071a712d1a312b1a51211a910dc24b357cfa520a57cec59c3fa502b31aa071a670f61a60071a50ea1a30e91a9118b2c8d20003ba9f31b01ae1ac1aa0a17cf4dea66c3e8750003aa1b01ac1aa0710a57cea0914d20f14e21114f516727a0c30e,
  0x12a94ae2ab4af86e1ae4be86d2aea687348d38738cda370a0a5f7d209f7d19481787cdbbda67c318c6a269580712b37d337548a0b8bb7bb6a57a558cb8ba9780a33a08740003aa8b91790710a57d20afa00966a2dbb30003b98b917907109f7d1,
  0x11ce2731cd8b68db9db17373f8aa9da86d38290527c2789dc07006b27a7d77c0a6bbc0a6aa498a48fa30f08931579f47b343b3c365b04873989afca379bd9da8cbc418babbec408c79bcae7385350ba4ba11777d600b86f2ad4b02a74ad2b14b2,
  0x10009b988e14499c03a03c7da7551415a116e7d88fa3151d28db8ab8d5b04a468cfafc8cbc109dbc1a87b9da8c6b1c27b1ad9dc8c11727d95a214074d93b8aa9499dab21b668e10a193716e7d81e18dc4860a093b90a4853545881d827600a275,
  0x1aecb118fb8f78c7a4f930b100008772aeb8003d7dcc168f7b1003c7da8f0c571415a348fa6ea6d7d927a7d794f27d1ee2791eb99ba6cbc31777d6a2d8d78d6b68b04a228d18d0b67afc9da8edc44c418bac43c42a5cbc1ba14bc7db75713e771,
  0x120b151930a04a0351d15300032189910e20f7df7da356a78a77a76a75a74a73a72a718b8355b09b5199e38088e2b3b3f0a1b64a7047589895095195289123f47187803ca6fa0b2e00032df32d75d885a608bec3aa49b300094d986e86b897b55,
  0x110d01410b4c1a7a41829c0087be20f7df3201ac31919155c31dbc531518a24699918e89488b5552fa99488a9119109e08e98e887d98d954a6fae98fc890b8688f88ebc4a363557e0a0d0131074bf1094c041829c008000a6b89fa050052a2a79,
  0x11c19dab78c1ba69b30c4332d2e5a6fb5530e293a4f03b2ec753a44887a7f342ba4a7e10aa3688c7e218a31429c41901410cbc6a7ba7abc589889424318e9945552fa8e988b88a891911a7d9108909e0a7c88e23e10e10a03c00913b7e1bc6a7b,
  0x1a6f98d87b8a171f9e199234c991a7e10a03c00913e7e42ca42402d3201fe93f97e91c91b91a91994b93e90227d7439013557e0a708d88d48ab9178d28cea43915b613eb4cd14736133831429c41901410cbc6a7ba7abc588ab3a2ea54a183569,
  0x1a04bc09fa90fa1200099234c3422ae20f8c3a7ea3613f7e77e210b022a7a000a7f34231d2ae2478c3a7ea360097e630bbae911a479109efbc790f13e7e42477e210b4c18910087be03d7dc8c703b89c99234c877959a80a2520e7e57e18e8990,
  0x12b320f1ad9a08c199f7e83775911fe8ab93fa46b6ab8b7c0a1d885a6a8a50097e6a709179199159020052ab96531b198bc509f3d08989dac5888ba69b303492ef55730388a901c43911a6b89fb659f19ef9f094aae9910a6f93003b2ec8c7a60,
  0x17e9198557303b3a304246763993a8190c8f48f38f29265932073232d0b1891f31a2abbb29c1a053201fe93f17474d94b91bbc3b8b7c098da708fc8d8ba3b268d29a28d0b25b08c308858baa6ba6a89f87bc129309daa6fa60c45bc0c11389351,
  0x12c097e94b93e91c27d74391a8aba4342302731429c41901310a9984c01074bf0087e820b15113f7e7a79a6b51d15320e7e59199029013557e0a708fc9664bc7dbbca7dc8d8918ba3b26afe9169a2b90afc9dab08afbc41bc9c3cb22b40bc1ba1,
  0x13863719b69b49b5352742140771b99bca7dc343a4e39cb8e3763439ac47a0898f4b37c249bd9fbc23c32bccbc9c460a17e9b8630f2aeb8006d1777ee0d9498391ba89f596d39532c2b3a2e9b77ed07c14487c07713b076000142942a8374f31e,
  0x17f187c05413b04c4533044512fbba34bb3b79df5be248a8738235e3803554860a1b513b63b48b9a869429ad0391737f05a317277e909906bce9b535274227d7c203d324b37b368ccb34a548bab83895b1d45806bbcd000a859f69bb06da8425e,
  0x19d9966a4196ec3db02b1bb52c11b6610e9bb00913e7f201410cbc641829c10b022a7ba7a31c1ec3151d29aa93f9fd17477eba61737f08d59ba9b192d9afa839b8a8492ab0f9d9a2dc28a41a2cb44b77c3ba6fb22b1bb52c11b669a09bb00903c,
  0x17e9a4f8c730e293b94b800097f40229c9a7b10d019109017a7a41c2a531c1ecb6c9aa93f9fdb6a90b9079fcb5fb5ebcf05c13e7f28df9d9966a2d96fa41bb3b1eb538ba8e6b1bb52af7a299f610e9bb00927c7f30059729711434d9ba07f1a84,
  0x1a898bec3a86b8bbb8487bb1b430a65913b0052a528523521944a15a4b0a49ad00827d7f62dfb762e00072e3000535431008a894d989713f05c972971ba07c227c7f3a84a541777eeb3c7ed9879669e596e9da9fbc39a69b30c4332d2e5b550a1,
  0x1a839b8bcaa8805bb4a9938fb87fb19966b450a53d896ec17b43a8b8baa08af8895a078c74c01278c645104d0005285233b63552b327b24824424023e1ad9ad03988613d7f805c13e00597197200014499ca8a05ca10ba07c3c2db5b966b5a96e,
  0x188506b7c1211159a60a6aa6bc45bc0a498f4a890097f4b20c28b357e99dac47c44c41b3086ba68b06aecbd1b22a4fb40a26b807f90049cf9ce9cdb762ab326a8c9991aa31b1e455c321a6aa6ba491ab0edb6bbd0b4b8803151d2ba6b479ca9af,
  0x148f382b3c340a5400038a384377a2e9f21767faa8c9991b192542b035a90bd22a0b762a255e32ab6c90e9fc381a8fa8ea8d2fb9e0ae67f88969cb8939ca8d84bf3c9b5d9e693f8b517477e1737f09ba92da8398da6f97313f7baa84b8b7f69d9,
  0x12a64232c100031f31b31910e0097fc0238849cf42a2db10b03110702f4262d24202b73270d13230c831d0ad0087f532d0da49338b48f38248936749939486b8a0430a659e139438e38a38417710e06d7fb0aa17292b0a81750c61710c4489367,
  0x124738023c3762265d12875cb27c5c7271bb65c12505be2465bc23b5b27159daa69aec93087435713236114835b13da57a5cbb9a584cd3f34c73eabd4a55a5abb80a47f9c478cbbc2b8fbc9c3c8c7a269581ad7fd028bd301c41f2af10b018bd2,
  0x19658cbc2f1afa924baa50a321ac09e0a480014dbd514e21114f21315020b14c000a91a0914d20f14e21114fa0c5167270097fc31809a31a0a331e0b530e08848435248635b48a36d47a340af07fb39528a38f27f1767fa38b274bb7385253382,
  0x100032131420a886a980eeb50a94c59b4ea5209e8008bcc48bd737c34c9bca31bd606d3158091211a4a9510d1a712d1a312bb369b3b357cf00099ea489f31b01ae1ac974a944b11ae4be2ae7d486e86da937fda8ba509581ad8050ee1aa7cf8ce,
  0x1a9920baae2e5aadaacaab96a4c0aaaaa9aa8aa7aa6aa5aa4aa3aa2aa1aa0a9fa9ea9da9ca9b314a9a06d09f80c4608a6884a799c7b17a989c6bb2a0c9c1c49a0521116d89d321314008a99298a1e9c1921a05b7da1ca19bd5153bd9a07211154,
  0x110dab3ab2ab1a0916bbe3a0cba68a4be2be1be0bdf30f0e38d2bdeb90bdd8cd8cbbc2c10bd8bd1b228a1c4aaafae731427da9a0a106d52980f763a8199687ba6f98d878992991211a7e99713e80e25e9b69e64be11a9c3c26bdb935aaf20d16b,
  0x1a59c4ba6aa6b5271678a789d1780a106d86c8111585212a08a6a7951d2978a58a241c016a1e000899212ab6886ab530bbae911a479109f1b6090f13e80e98c8fc8fa3431cb9ab9aabe558f37134f1e6b6bab49fc57f344be44890ac4bd10ec20,
  0x1004b7da1ca17ab520f811a0c8a421116d30f0e3ab052980f8cd8d0b6180c315809a94c23c32be7b309d99bd9daa93b06bd7c4a883bd606a0708128882a98a289e418012a90ab531b0a49a99a89d19079088d7b688d1b6717678b8cbc3bc4ca0c,
  0x1b309bda93c4606a8128a189fab79bca3100098051c42141dab99573158182f603c742ba900088f34803a14181705fba07dd00089b31d23e143816a427daa8a0009b935188e14414003a1428157a4a89885a538bebebc4d86bbe9c4abe8a96ab7,
  0x1be4b613be963c48bd7abe4bd10eabda9606b31c81947123e816142815141817ab4be5abc940bec9ec9b6abb48409b4be11a9c3be3a4a9c28db9c13562093542009ab8d59c059238091ba6c9b1aabb79a2daba96ea0e9d5a2ca94c5909e800be7,
  0x110f30f0e3ab031c8198cd8d08d21aa7cf9658ccc13beda52af3c4dc4b06a8129bcab7883bd609e81d16c8a6a99a79a07a98000899212ab688632181c1635242b19358a5a0c986bd9aabbe2abe20f16720d1660004be4bd1ab88652781a0ac99b,
  0x12e559238091ba6caadb79aaca2d96aa0e9d596fa2cc47c2ebeac46be9c4a4bc10f00031d27da9a9b73148207759549cc35b9b9352a7f14291203a00803c81f47123e81600089b31dbee2689028da4c112448d0be32181ca5952781aa0c8a44bc,
  0x1ae9a4f314820c4b890aab71fa9b4bd34827da9a1429b7527821bef4502ffba081f35a212596389ab4abc48409b9d89d6b5fabba4a41c018be59c9940b489c39189c69c29b69c1abf9c095cbdb935a79a98aafbeea0ca993562093542009ab009,
  0x1be534f1e68dc4860a43192a3356209940bd0ac2ac189e108a0d018bd28185923809c34202b552115951d154354200a0fa0ec2695c525ab186c16720d166bcea0cabf9ab0092e591ba6caad919a2d96a9d5a2ca51b78c448ba1ad0efbd8aba94a,
  0x1bf1a6ac4589d17810c9b786c827008aafa0c5282c7bd920d45a42502b89d3219350051098260319c99cf9ce4262cb9cd000bf031591200382546020ea0945f8a089dab6ac488c19088b5542f988ab3a3049f1b609fa13e77134c7dabcfac3817,
  0x1be8ab900882903492142a2d9a1a52f175bd5827109826ae8825ac4a59527821be38dbb47beeabaa319ab314820a6c06a81220baae2e5bf4bf3aacaadaaba2dc2896abb309e81da94b58c59a52af3bf29bda93bcbbe9c4aab7bd68287c1a9394a,
  0x17d01ab4dc008829c3ebd4875a55bb8a5a0a4828c47c4ebbc8babd8b38bf19bc0001771ac82a8b87fb06b34038f13f39514a38b1343851133760e6a660717d01ab0e2c3e4cd3f34c73eabd4a5a875c47963bbcbeab0647b088bf5bf1bdc0a4828,
  0x1b2d8d2b2c9569f49f3351b12a8606b03a0a182c0e38cdb613eb4cd14532d2e530e293ae74318701ab974ac57fc31a0a331809a31e0b548635b48435248a36daf07fb38f13f39514a38611d3821073800fc4c73ea4cd3f338b134385113a66071,
  0x182db3582c9664bc10f31c819a6fa118d3ac79da9bda89885ab7ac5bf7c25c321aa805bf6beac3cb2286ba4fc4b1ac82a9bcbe817706b82e0929c5ba8af034db479fb9b0a133480efaba9f596db421aba2eba731582d7dabcfac38178fe9558d8,
  0x1937bfa7c2b698cbc2fc4ca54bf927d939a3606d830004b7da17ab5ac421116d20f81152980fab03150eeb2cb617c2a119bda8947b0889da9d9ab786b8d3ac7885bf8ac61aa805a4fc4ab9ec32bf6beab06b558c71ac82a06b82ebe8ac8820315,
  0x1c497539e2acbacaab81ad1ab0a18331ec27a7d72791eb94fa6c99ba2dbb08ab8d5a22bafa468cf8cbc50bf2c4fbd7abe31d10fbfb27c1ab8c14bc832a23365a22989a0135182c965a358abc17c3406d8308bbbf2a93c3cb22a6f8c7bfb1ad0a4,
  0x195a0a1833abe931bfb3761ad1ab3148341fe91b93f97e91c91a388aceacd12432181c94ba70a598fc52781a9668ab4bc832904bfabfd7a5a6f8fabfc9188d8ab08d6b263150ee8d58d3ac5916b0ab258cf8cdbf7b08c13a8bb30c4fa4f94ab22,
  0x11ab27b8358e70a090b90a9d1907bb09d79ecac2abbac1a4a41e01d41c0189099c9906b489189c69b69c1abf9c09d995cbdba419359daa79aaf988a98a998c0987aacaad8bfaaba0c9e596f96a96eac59fbac6b58c44b8fa8bb30a4fa93b1bc49,
  0x1b30c4fc42bffbfe32eb3a7f0a839548d6c29355b513b63b435b3552b3b3f9ad87e17383634d5841d2b47aba31483437734557f1c89d9b5caadb5b885b5aa41ac59fbac6b58c3aa54a8bb308a8c4fa4f94abda8c70a183371f44f177acaab81ad,
  0x19099c9906b489189c69b69c1abf9c095cbdb935a79aafa99a98bf8aaca51aabb36b9ec4ebebc51c00c4babebff1789ad31483977e9498eb17383627d8309e9a8abeea849d9a41c2daadb7492ab37aabb739beb36b35833ac6a8b27b835c39b41,
  0x177c9099d1906908bd0ac2ac189e108a0d018bd22a1ab0c29746bce95cabf9c1ac59c0a51aab8d596e9b18bec4ec52c4cbe9bdaabaabe314839bdbbff1789ad21183a3554840969d41730a11710a09d1bb09d79ecac2abbac1a4a41e01d41c018,
  0x1bd7abebff09f17883f86c45d20d45c10a99882610783dae8825ac421183a314839bf8bf4bf3aaca51c28c02b44b77bebaf2c00c4bc011789ad83e17552e2d9bd517152a2d0923922000bf0212ab600510783d0189c99fe000912108acf0a1172,
  0x1a05c4520ea09841a0cc49c0389dbf032110c00821084283dae82cb922a0c921c49c03a1b89dbf032121010ca0984145d20ea0945ca0cbd989d935c030d71720068ac1750bd16f0ba49939948d37e0708b883e9879199e59d5a418beb1ebb1c4f,
  0x100035335034f34d14287ead084313f063456313b3a30d454ac3844b22a6f87835435335031d03c3498452efb3a31f45806bba900035434987e14184406213c98f061456313b3a30da8ab22a6f87835335034931d98e1408432d0b1891fbb29c1,
  0x1349845b463550c13520b748a374bcea2748d37eabf95b210842aabbf39b39199d5b71a00a2da2cbca4dbb7083fac5bf4aaca51b8ac02c25c50c53c46be9bdac0109f10c84706313e98f05313d04d4563134523014502f8b3a30d87ba7d14105d,
  0x1b8fc48ac7bf5c54bfead1abebe8ab61ab00884982221146110c847bf8a51c02963bebaf2c00bf1c01ad131faea2f845806b451befad034e0a5486362bd0ac2ac141e01d34c09cb92b5f9c99c7abba4aacf9c89c63150eeb50b4e37c350481093,
  0x1c5295bc4fc07ac7bd1b22a0c885c54bfec06abea91abdc05778b15945a54bfb92797f90537617a06e17884c7c543182b0a54dcaf4b30bcbbf1c01ad315d8a65232a98a58a220d45a89e41801231b104a90ab59a28a0c03ac4ab08d0bedc048ca,
  0x130e07184e8922f90392fd555190badb39451befad0b713520b734e0a534c09ca6fa0048a374486362b9203d4dbb7084cb4c5ca3e79024c713a4c11249253212c2b3b42b03542502b23f72ebe4bdfbe0be1c08be2bddb90bde8d2bedc04b1ec4e,
  0x13482f6ba9bfb90527d17aad406b03d14185019e55830fbadb39981aea30aac0a6fc1d87845488903c84f2fdaea2f9555190badb39981451befad0b713520b734c09c34e0a5a0048a374bca4db1787c78ae486362b92c1dbf997f382905376318,
  0x1be1c08bddb90bde8d2c04c2bc22acfb30b2fc4fac7c0794abfcc54c06c05c0aa91abd1738522ffab4abc8b745105017277c9c59b03482f644d049142ac385003c84f8aab55bf9905c0927dad406b45485104f4502ffab4abc8b717277c9c59b0,
  0x19f1b609fa90fb28890bf9382380351348aeb27d1788e194c13f85430bbae911910a4789189024772a878451351348aeb24224088d34c8530c548e37fa0f5c63de4c312f924b1892091eaac8de8dd8da8eebc3bfd84e8a5a2d0052a1a22bdfbe0,
  0x18dd93c8da4930cd48d0bbbc3bfd84e8a5a2d0052a1a22bdfbe0be1c08bddb90bde8d2c04c55c22acfb30b2fc4fac7c0794abfcc54c06c05c0aa91abd17185588c19024518f5542f9b3a30434f1e68dc4860a093b90a4853545881dd34c853891,
  0x19d494f9ab99b27c832a6cbc3bfd84e8a59180052a131d10fbe2ab0916bedacfbe4c08bb0bdf8d28d1b62bddc04ac7b2f885c0789fa0c8edb34c22c48c40bf1abebfec06c05173852171855177acaab8ad50349219209cd91ebf4aac9298de928,
  0x1a54c0ba7c88e94c1788590e6a66c3eae5871857c3fad5a509f909e1ac858808a52ad28cdc59c3fad5a502b31ac0a185702f9214262cb10b509bf3a819968f324772a8f2ab498d8f1abc13f85414305e14105d48f0c3484096bcf851be38db9db,
  0x1ad994c34c85b7348738d3a378cdb617d10a53b3963b8f4b90fab30a67a93b1b9489ffad586d34c06b17985a74d94b949a708fc8d88d29179158eb96527b44fad8bfa0a53b3ad70717c84b90faad61ac858a35c17c34bebc51b55931a7d94e890,
  0x1c5694c34885d7d1b707a1b353af9eb0a53aac3dc2fc4c4b50ef8c7bfb34d34806b1ad85c1eba6c2787d7a2d8d7b68a228d1b67a013518598ebbfa27b44f965ad70a53aaad64b50ef0717c81ac85894ea35a5417985ac3db41c52c4ca7d890c0b,
  0x13422ec6273f71ad45471e44903a4373763461af45675244a06e43d78677bad562b41062140b61f40061d3fa61b3f900007017985f7a1c3d09e858c5195a93194ea54ac8a9706b17885e85894ea35a54bfd7d01ad85c34c85bb1ebb1c4ca7d890,
  0x100006b3498617f7ad0141844bb5a57bb9a58a5c03d4ddbb4a55bb8a5aae0a139afad8a35ad7914b24c50ad68bbc51c421ac85ec5634906b178860007c3eae58088bc9780a33a03beadfaa7aa6adeaddadcadb3f46233f530e2926253f6006431,
  0x1ad686ec421abae14c04bf4bc4bb4b94b50a51ad864c168f68fb8f78d3ad88cdad7965ad60a54dd1ac85ea358f5179862c3dbebc51b55a7d89003c85d349861c5606b8634db07085f00003d1798621d48db27c4cf37d35107085f480094178860,
  0x18677c8a67070865c32c318c6c0ba2917809e8667fa38b134385113376858a661ad864bb4bd4a55bb84b43aac3ea5a875ae09f7c23c50c3f9d9c1a8c617985f06b863c0ba2909e070865846454ac3844bb5a5c03d4dda57bb93480efa58ad8ad7,
  0x106e43dad562b41062140b61f40061d3fa61b3f900078786877e9498eb17383627d8309e9a8aa849d9b5c32c2e327b44fad8006431ad7b22ad69668dfb7492a8c71ac808a52b739bea51b588ca8a9b36c598bcc318c609e86606b863c561782b3,
  0x17348738d3a37c0da5f7d209f7d1a6794807085fbbd1788670a3ae4aa4aa3a3dae38681abae186a007c3eae58088bc9780a33a0c583b8ae2adb3f46233f530e2926253f60064313422ec6273f71ad45471e44903a4373763461af45675244a
]

def certLeftp10 : ℕ := 0xc33c34c1bc14c0cb34bdabeab30b1bafaaedb41bcbb28bdabdcbdabd8b44b22bc8bc2aedbabbbfb55b30bbab77b38b3eb03b77b7db22b87aedafab7cb03b1bafab30b53b5cb59b34b56b54b4fb01b46b24b36b24b03b07b3bb2fb2eb22b27afaaedb1db1ab08b11b0eb0cb03aedb00af9af5aee0a0ac9ac8ac889981a849ad384dad28408beabda4fabd837acca0cac9831878ac58be8bb88513a12f9daa08323ac081e8009188bba938a1ab88bc8a01f8a221d411a8d79178738d1a379bca2789fa0886e8a1a9686c3e199841d8919d7a889b604f8bb94aa82a68a049f002119e958a468ca8c3a03a6986e8bd8bca63a61105a5625d25c1273d8a2c2c78ba91791519d984a388c78bb0487a19f234d3158c38d62f60a1a42a168cca1ba1995e86f786a2196186e8c7a269583599179158bd2278a0914a3496fa1794aa24a028c38a086e930a2ea25a1da1ca1aa1886b9da9198ed963a0ba0a8bf96a8be0af1789628bb9fe1db35f7539f78d58cf9f675787e8d68d09799ef9ec9ea25e8c09879e587191495e96087b9de8c99da9dd3a596f2329d39191063048e69c79b19c09b38ed8c88ff8c98c799c8ba8c698a9868fd98294a96696e87196396195f86f8ba95b9578d48ce9179158ed94a87d8d48ce8cb93e8e68788df8ce8cc8c693a8aa9328f492191f91c9048d58c28ff8f88f58df8de8dd8da8d68d08ee8cc8c98a98ec8d38bd87b86e8e48d48d28cf8cd8ca8c88ba86e8c68898c48bd8bb86e8b98b88b18af8a989f89989287b88888787c8726287873ab0000033bc3b53b13ab62817734844c43580585617484a3a184884683c5c44c107117751700082f0e24d582b8221411042aa7f781a4521ab3540f90ee17700081320a8101dd5265252100f916c00914512410e4bc3c83bc3bb3b86282b27bb78743075321310f00771f00017780b80a1ac0a41a98088071b17fe0045bd4b834c2464ab7f77f545423d1422b37ef7ea03d00514034c10e4373510202b81523544c24c05c75c538b38906a7de7dd48d17236546045d7d37d47d000771f0e10e00df0de14e0a51aa0021113bc3c61680fa11b3b33ce7c74da4b33c67ba7c54af09f78710a2a17be3b900978b71f41379f03c7a120c5347bb17b06f21300709f7a639e03c7a127d20e2b309279e3b41782523bf3bd3b02b31ad1632ae0a47983853c32df2970390112c345f45a45c16b15200828c10e0033a604779675d2733da10b7930051ad20d4354312102c316c15800011036c77b0160ab3560030552b33b478b1763c33ba3b006e46c46b46a0a413f3ae0fb7573125270703703ec09e5c071f00004c3ae38000017477c77b00227e3b73e33d100677817135e0080350342d45271b733300401201129834b3530b62bd0002b10ac3e274e44e07000135577106b3c911c1f83d913e3a51d40f02b306d76e1ee36909b0920b607123f1411063b838510e0083bd27d14036437624310903c7677662f105434e24676313b03c76276148806b1ee3992892bd74247046f46e46d5243850065a35a15a20a009f4433c93aa30e0a275d05b05a3123d03be3b914413e3eb1ad03d00411000300b40f4ac4a84aa4a94a714f46116843d1ad10e0083bf75875706a4724734740ab34014003c75544a75348f75174d3472b31ad13e03c36f73d74e07638800627c1780a103c74c0081621611603464322b152432e14316f13c3e727e3893802d42cb03402f00402c02b2c20bc0bb37737626825e23d3cb3b042975310c0012fb04e06f3577470980960b434c35537037c74617a3d51263bd1ad74303974204874103f03e0472ed2f61313de27337f5c10c50bc42227c73d73c04500517143a7870001ad1761724bc1263d526835d34b37634c11c2480fb2320f00e53ca3b93af3a73a639d41b41540a4043fe4544573842ae1aa17607073914742e3f84474464301ad06d0984420b40701770870860850843471750d600244144048f15d00800029314129844943643401c71e00035131c3140090051a404e18631703743c2f535134803c24719d30b31c00300000672700472631c2f206904603a71813d43b46a4717523427163a14d62270a40a13aa44844b78620f708
def certRightp10 : ℕ := 0xa1cb088edc151abb1e8a1bebb03beabc2bd8b34beabd8be6bd98a0b308bebcb52bb24bbeb55afaaedbbcbbb914b1bb41b77b58a1cb88a0cb83b34b7db53b30afbafab249da5c4b08b579df9be87b9c2b449b38edb41b0892f95d959891005b2486e87b934914005b0fb0db07b01753afaaf6aef8cdadaad5abe8894bd210ad110996510b96eabe94aac81ad17988517727dac8a0cac6a8b94a3263228ba8a132704f1433159178bd8baa4f517a528a1353a2d34931f918ab08d59168cf89f95ba088a0a9394aa9720c4c310c9fe94a8d703d918451a6986e1438ba1719f199831c9598ab963a268a78bda689638bda64a6234ea5b3865c23554c196e4249638d78d15598989da8e68c844d1769745853192ae9a303da25455a248bea1ca1a96295f13fa3895e86ba16883a284848d68d08c95b28a99641779be8ba8a0930753a338ba9daa0c8ff8c39218bda1ba19a1793ea0f8be8cc0022129879e59643519ff8bd86f01831958b1749fb91791593a3559f29179150a09f09179eb5c29888bf96a9e48be95f96194a5bc9638a94844b59b35b89d99d84ba34e8919c88d59c19be9149639ae8ca93096c8c893106c8a50369838a98df96f09e8cb96296095e8bb95c9588d68d09189168cd8aa90c9179158cc8ba87b8c692a8cf9148e687886e93392a92292091d8ab8d617a2b38f98f68f48f38f28f18d88d28ef8ed8cb86e0008d48c88ba8e68e58d58d38d08ce8cb8c98bd87b8c78c58998be8bc8ba30e06a8b28b08aa8a089a03889100441313a4ae44644140f8560a442240f4043fe3f885600014371e10e1ab1780090a509f45541c2683d577b45282f82f1774af0a500910d7f74ba31a1404be71f0005894b84b41ac7fe07121010734d46116816331920f79332c32031c3d03be42e41b41540f43080744b44a7c54494364354344521ab52851d0001770071aa2b24b351710823d3ae0fb1ba2af45432c3125bc14475214145f7dd13c1aa35114075300010742120d1311263de3d527326837f3761731430c50bc58c10d10b0712b21ac1ae7c51a91a71a51a35170032ae2b13514ba4bd21134c3524b84be47b0091af0a50004300e51ad43210c31820e3ba24406d79345406d31206b43000870844b4414404360a40715b30a409f74e2ae3154801413b917a3845c03c33b900020e52500010e2112525c032c31443041832110d10910b52951c20c30f1ad0080a144d03d13e38a5c600420b00021000810f71f2120035295204544bd48907010748958909e4523763ba0a11ad0003bd3b407024324123f13f1ad5bd4b834c03d7520a43865d03d12524544324504b923d09817648017906c38e5bf5ca5c416e06b0bc48707010910742a00024156210a10910741948174248a31e00400331c4c627c71f09f03835734809f5c34be58e4c21ad5b95844b43b009f34935058c31931531f00276676234f4bb52413e03c3bf2b314248838500900410c13b14355145235134813d00513e23f2470ac00258d07139400535124524324123f52738617417316f1713ca0037bb0003b032d0a403d13d13b4554c04bc3bd1ad1424cc30e0a22bd3500a02b23b82b12a92ad2ab2a751710d5267872ae1aa0a400035613f4592412432451753771ad06b16f78713f27b17917207130e27c1400a158f27a17745f38f1702b31ad13e07047b21020f20d20b06f71f31d00003700500635a4c65cb38f38b32732342b42710610b10942417317159048c3883873815c35bd3c243210e03603945045b00013b17316f17548148548b38006d1ad5c44c100027d35400114114103d13d13b13f44644c3564c25c738b14348f48d3be78617517944c13a00603b45445727a1aa1742463544c05c558b58538906d35338334d37d3493434bf5bf4b95b94b54af3bc3bb3b73b53b175378771e2b31ad1780a14983603c83ab1b10a36282b300248427f48a27a00617517317116f47a00617106a17b06f17952220e00200900500575321300741e0002f575231e31824614224513f24155b00124903b35234c23e00924555835100072600830f10c41303703945944c03c13d00514513f14300034823f4ae2b03773a10033c92b57bb000008534

def expandp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2155 then sym :: acc else
      let shift := 12 * (sym - 2155)
      let a := (certLeftp10 >>> shift) &&& 4095
      let b := (certRightp10 >>> shift) &&& 4095
      expandp10 steps a (expandp10 steps b acc)

def unpackp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp10 4 (w &&& 4095) (unpackp10 steps (w >>> 12) acc)

def certTokensp10 : List ℕ :=
  List.foldr (unpackp10 64) [] packedp10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp10 : ¬ FormulaSat formulap10 :=
  check_sound formulap10 ((List.range formulap10.length).map Nat.succ) certTokensp10 (by decide +kernel)

theorem lowerp10 : ∀ s, HasCircuitSize 4 fp10 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp10 rowsp10 rowBoundp10 unsatp10

def fp9 (x : Fin 5 → Bool) : Bool := (4294765056 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y false)) = fp10 := by
  funext y
  revert y
  decide +kernel

theorem lowerp9 (s : ℕ) (h : HasCircuitSize 5 fp9 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp9 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp9 5 :=
    Rename.relabel_size permp9 fp9 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp9 (Fin.snoc y false) ≠ permutedp9 (Fin.snoc y' false) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp9 false 4
    depp9 nonconstant rotated
  rw [eqp9_false] at reduced
  have := lowerp10 4 reduced
  omega

def fp11 (x : Fin 5 → Bool) : Bool := (4294769152 : ℕ).testBit (tableIndex x)

def permp11 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp11 (x : Fin 5 → Bool) : Bool := fp11 (x ∘ permp11)

theorem depp11 : ∃ x : Fin 5 → Bool,
    permutedp11 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp11 x :=
  ⟨wordInput 8, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp11_false : (fun y : Fin 4 → Bool => permutedp11 (Fin.snoc y false)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp11 (s : ℕ) (h : HasCircuitSize 5 fp11 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp11 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp11 5 :=
    Rename.relabel_size permp11 fp11 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp11 (Fin.snoc y false) ≠ permutedp11 (Fin.snoc y' false) :=
    ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp11 false 4
    depp11 nonconstant rotated
  rw [eqp11_false] at reduced
  have := lowerp7 4 reduced
  omega

def fp8 (x : Fin 6 → Bool) : Bool := (18446744009264857088 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 12, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_false : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y false)) = fp9 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_true : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y true)) = fp11 := by
  funext y
  revert y
  decide +kernel

theorem lowerp8 (s : ℕ) (h : HasCircuitSize 6 fp8 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp8 s :=
    Rename.relabel_size permp8 fp8 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp8 (Fin.snoc y b) ≠ permutedp8 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 9, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 9, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp11 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920938458759449503981161676800 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 18, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp8 := by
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
    · exact ⟨wordInput 19, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 18, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_109150__k10

theorem PEqualNP.Outside.V_meta_109150__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759449503981161676800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759449503981161676800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_109150__k10.upper, PEqualNP.Outside.V_meta_109150__k10.lowerp1⟩
