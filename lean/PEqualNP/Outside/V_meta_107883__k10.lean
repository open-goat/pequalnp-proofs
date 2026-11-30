import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107883__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (63680 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 9, 10, 11, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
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

def certLeftp4 : ℕ := 0xa84a63a759eca58a5ca5aa50a50a50a4da4aa2ba3fa349ed9eea04a109f7a019fe9f49ee9e79a49da9b182c9877ff82c86583b8ab8a89d29a78199829d08488509ae9a89988989a199699596684783f9b89b68a59b098c99899d9a19a39a298b98999699798a9888c098181685384281395788d8f68147ff96d96384484096e88193095184295684083b8898dc84483f95491b9568c994294085d8bf9118c58db85d8fc8cd91a81391783a8a78b97fb7fa90984c9058fd7ff80f8628dc8d68cf8558cc8158c38c08988658828b984e8198b187283983881482482188983a83883380c87787186886686585686085c85484183f83b83983783582f7fb82a8257ff81881180f8093c07eb38d0063880062134130087df58a59406a09e1453ab3213660fa1782467d70e40d91050032133bf3b60081b10aa7ac3597d23f510f7d15695ca01210f0ee1aa2b21af75310f00771f17b0a33b11d41cc17b78775375371f7c23ab7ca3c83c23bf7c941978700000016f3bd3b53ab7c50007c47c323f03d3d91aa0a33c23c03bd3b63b53b13ab62845424909e7be7bd34532d4643397b723e38d34200017103d1ad0a62b30087ac1423021723231ad03731d35f0062dc3e527d7a223e7a179f3290a113d13b44d09e35420b10c79137036735503c34307032537a1d41117946bb6b201208624700030f1dd1d075232e32530a06d17801608f78d77810820b71f27d1ad00578a2c30361c331417a0a106b75118701e26752c0021812ce2763e375324709f01802326127c0a609c31e0a809f03b7534130f027c2731c113c13b77d0040203203f73f403002c28200010f71f00014327431877a14c15013e28328c26877977800677717a7750a831e22936e05d00558537d5b94b43482b31aa1091d23290b038d16e10a2082d351b51a0650492a334f35b13e76e55d5b237619542041f41d0d034a0db1a83653530e61ad7651f20a13d607000200625375e0003951ad25375f3c775e10b04017017300223e23321237f37635b3a617b06f47a07075a2ed10736e22900a12711c1113873b808c2b309f05d2cd35634c14013f7570e63532083030fc0db36534a21e1fd2fa3ea27c17806d00606d27727a7530b00b80b732430932d38d75200371e00474d09f1bf07d08c0820811a21a13d73153163032fa09f0a437535a37e3c31c62fb30431f37c06b17672a17517803929d71a00402f02628b10511a0d90fa1a81fd36f36635434c34b1b900a23e3bf3b33ad3a039a32d3dc3dd3d808227a0013d032d7103df6f203735403c24506b06a0652dc2d42d33593d232103710d0053cc3cb3ca38f3c43943c621e6cf0410580552a92b22c414503b3480010091446c000314113f1420053d17526b13463e178620f69e
def certRightp4 : ℕ := 0xa36a6d9a5a639eca5da5b989a523ab5d08bd9eb957a35a10a209ef9fe7fb8269ff85e9ef81a9b09c19b29a19a79a182f9989828138c69ca9a582c99627a9b903683e9aa8189829878658159048498430a59b79b199f99b82c9a89a79a498e98c98a8bf98898b98998500898297f8438898428899488158350a18bd8dc9568817fa96c8ac95784183f95481388d8889568408f095784487606a8a88658ff8dc80885e90600a86d8ee91883b8399147ff8820089078fc9048148eb8648137fd8d006c8cd8372b309e83b7fb8bf41382b81a8118ae8988a78370058258a08988397fb8938780048698678333880a085d17a84284081683a8388147ff81403882681f81900581035434507146516e5d01703df7c317620b75230a32537f7c93a638d0a14c023e17a1414b84b44c209e7c93bf3b303c34d48e27c00010d20d3245c800023e4184c531a7ca7c24547c93df3cb3ca7c57c43a63583573d83d73d03d13df1aa3c40a53453c43b81af0123d67c47c50063b33ad3a071f7c37876286f271a7bb1ae3d93453bf3b83ad3a63a039a3942b239438817827b0a375e2ed06d17927a2334af3ea0066f227c48e78607017717858908c7a22470705934ba17435b71f52b00524635906d4901780050410400a13563f53f40365c75c55bd0705b309e38d5c85954c545f5ca14210931576500425335a27717659659458a0021aa10731903731401278a3ea2b323e00810b4592dc35559155c48c09f30f32410d41e28228332355f00771f27a27c1ad10b10d41d78617116f38a48e48c6b12a33ea34e42742532105d00510910810732221120b10910b4280023cc3cb3e321152932000520f20d21152c52e52200341900810732127717548f38b5c745a13c2fa2fb1fd34a0db3421ad00432459449100017010c38103717116f45d45003b3590001400371783431f224727b2792753435b94b45845c55bd4b827d14137700306f0a406a17630e00874d7862b300946471f32c00413b08200606c38e38c3825ca5c85be3b63e13d778609f44703d3574c35c627836035a3584cc3c048434317813d45b00035414200546434d4b95bc3803553494c14b55c45b837c7532b31ad09f17207000a27c17517317116f49048649238f06b00000010c41317527917717317116f27527317b48d5914854810031aa4c44ba4c600027558558959338000217849800617a00103723f10a10710942a32332631532134937d4c34c14b95b94b534e27c5cb3c23bf3bd3b53b138f0a31b127f4802b303603b00056875314300135923e00913d13b13f45e56045c35b24935403c00400021310f0074cd3c83ab62838903913d14113b44d4514593d23d134c03824623e03d0a000503c14413a14500023f4ae7bb000008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2040 then sym :: acc else
      let shift := 12 * (sym - 2040)
      let a := (certLeftp4 >>> shift) &&& 4095
      let b := (certRightp4 >>> shift) &&& 4095
      expandp4 steps a (expandp4 steps b acc)

def unpackp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp4 4 (w &&& 4095) (unpackp4 steps (w >>> 12) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp4 rowsp4 rowBoundp4 unsatp4

def fp3 (x : Fin 5 → Bool) : Bool := (4203266048 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 6, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp3_true : (fun y : Fin 4 → Bool => permutedp3 (Fin.snoc y true)) = fp4 := by
  funext y
  revert y
  decide +kernel

theorem lowerp3 (s : ℕ) (h : HasCircuitSize 5 fp3 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp3 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp3 5 :=
    Rename.relabel_size permp3 fp3 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp3 (Fin.snoc y true) ≠ permutedp3 (Fin.snoc y' true) :=
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 true 4
    depp3 nonconstant rotated
  rw [eqp3_true] at reduced
  have := lowerp4 4 reduced
  omega

def fp6 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 3 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
  0x1cc40e57b03540e002d62a2534a341d354918104830042060f88083d1fe0f07e83b000412f35e50783f41db544180daf2208206c7880b1b20ac8b30c1d21e0014d28dbc27264480d1a400c6880c19e02c6680a196024005e0,
  0x100e735925f3be57c48248a6a9230e4c8954631d4d8ac51821dceaa872aa341db5dbe17bef75edbd998c1caf6b5ac140006dbd4164800042061bdb1a2e1fe1b47e86c6d692482b24bd272c881c721c71486c1c41872644de8,
  0x1bdb2f95dcbb578968d993760601976d7a91f7aa5eabd982b4a5cace96eb165aac0966afc0006d51b242fe8de32e374ca8dc32636df51b20097f0d6a5a10a025ae13600ba2af85edbef996f55f6bea01d7866451a1b6bd48f,
  0x1c081b7035f45baaf89c06ac0a37ccd5fd1bc65c6e9951b864c6d800c097f46f1971ba6546e1931b6fa8d9603012d70019adbea01d7825a10b8089b005d157c2f55edbef9973428d921993002fd274016ffe8a0d6a52f85fe,
  0x1bcd82d51a9e536a594928c4d033c82496bcae207eb8739a4b707e0e8548b306e0cc178293460919e0d64a8391a000c6783819a0dc658366828180400000ebc0029b20066b52d0854f0359d22b2cd49933493600ba2afbdff,
  0x11cf885fa9c1c4187f0f61d53e61e322a58b29de2aa6ec391854966e5417bf36e6ccd798dce8c4bed7d5389ecc04ce41732c02a96cd6e00bc185f0b61519f25c026142061847e85ec27849b3a37c220daf2495bc7842fb601,
  0x1c3f87a2ca778aa9bb37285ce39c332e6172a2a436e2653ca6f37de14d12641fb5441c0e9925e9be57cce4b22be379f346174b44164c324bd3840e4b22be77caf8b5507e4124b6238b8a29ca8a94d2749fc8f2c4465585997,
  0x1bd99cf0a5ffc0584b392c85469b134a01c55824810fc0d40dc042929360b99c1ec19c00c69e295da01f141ad19a0c8658311a20819d1f5660747322734e29a4cd62700984f0a1030c23f42f611c24d9d1b836bc88b21592d,
  0x1cf39e33bdecce77ff016725aab21622a353c9a500e2ac1233b1d8379398e80ce39c718dd979cbc6d8d73b61d4ce2873ab914eae4d3f674cd49df1845a2eb160b662f5308954b21cc0ad802935e0978baf7e2dbda4000262c,
  0x148f83f0760dc19a064e630d019ff3f66cd179f739e7c4d126436e26c159bc6767b53d27c3c9060099e800104204401b6c9e0078fb1c637c7b8d73b63cceae3536674cd49ba2a16352526c818611fa179369356ce8de17a38,
  0x1732a433b64cceb88311a6815392f3a64a8b8a19ca285cd4a4a30187c61a033fe7ece3a2f3ee7320ac92d6e49c9189b12e47cf6a7e50003c7d8e31be3dc6b9d938142c698f32339e55d9172266e55519cd0aa549edb64f432,
  0x11c38f8cb8e7c438e728e50ce6fc4dd63d7ea70f1b25b365813325deaf5191362644c07f0fd1f83ec01650804c1f83b3d60dc18db127e8143ba0b27426240990e1bf41ce658031956139371c1931e98df1a9991eeff4ef646,
  0x194694340a4ac99199574352930c8a1e88934008000059438cdce2a54d12671e61dc8d9170e644cdca863299854727cfdb373face0fbb353f2cd94fca0cf39e343e86d0ba1332df5bc5a0f2966fcf633a51310c4434001995,
  0x11c38fb1ce5132e39f10bf13758f71b3f53878133226c4c8980cd0059480130760fcf583306b6c49fa050ec262419331061fc9792b27e6a4ed93b2a004bf925d9601519d28b3ce78d0f86b45e7dc2178af3689c2f9bc0429b,
  0x1c5b86b42e84ccb9cf3e689c2f8580445c94ec2326e5165a704c95fd1d065473673c16990cb0d019c00dfaca6394fd87632e03393728b2d382fd0738004cc990690d019c00ccbca500781c68b10af6bb728007c506cb11195,
  0x1c74c2468b0ecd2fc070e725884df2b61532b2a0070ca006ca4dc0cd612fc070994bfa3cb10bf594c65e528d1040fe0e93303a29a054b9451433e4b802000016522671438f30ee467269ff22e1cc898c32ae2f0cea1b3c66d,
  0x1beb9a7392d24c8658ca6471941a8018d09543ddfe9dcc4465e528d102264d83a67143919c9a7fc899b954e883eacec18b340458b6f6673bff8099400ece4b4132657cad85465ca93718f322e6e553a20fab3b062ca0070ca,
  0x11889c4f6b9214299a52c012003458799695632e54e69ce4b55692d059595f2b6154c92b2feb10326c34684aabeb80b15ad24c8653238ca0d5854cb4ab178e6d4d26e3cb9b954e883eaff87e33b064cd814622c42fd65364d,
  0x1ca596ce41c426e19ef083700a32e5785acb583f3d60cc1adb127de3cd0a3503de6000a9705104cb326b3aa681539d1ca285cd49d9c8658958656540cf92fa1d69adccdb8b70d670ccb7d73e689c2f85b0acad4ff9b95039d,
  0x1cff7bb16e8b72428731a663977daf332e0335ef24606be8b4962616c124007e06706e01466cb00084159190363e728039c722b8507e8428468530961e8aa9b1c608f4c06e59400ec278474166cbd993af5e62ca978996013,
  0x106e01466cb2621888cbb0f326c36fae0b32802068cb1418a3251c1d2237a4e492438a45211a14c3d1553638c11e980dc9cb63e0ed2b9c763adb03b102bca14614a2665003db0a25ca193311a992eb8bf25c5c50d16d3f605,
  0x1392474e291b84e8774164eca8cb0098cac752c969adcc5b81ef4659c9988325e4ad0f9b2f667dcf994b2de241a033af08050cf2ccbaa9844b16d3f3600a4e4850900960998e58fd6e4cb80ce02000b49652c4cb64df04867,
  0x1396c7c815e57103f5c39c923b84e13a1dc23a0b27654658054674b31a32c4ca8e1bd19671064cc9592f354b4c859fb3666bcc798741e52cb78933d8057e12d652646beb8771e602c39917220005a0b216213700a1a65a4af,
  0x1c419332564bcd52d301e100072b4e6ca3c4717253de620b263285f5d0fa1b38665c617db00e2faf7923035f470ca330b4b763e728039c923b96b09c2743b84731000b58730e31c42083f87e03a06ea5a5b31d38c01ce291b,
  0x1cb82a09a005266308988ca25e325ca285c638cb15ad559a4e89c1360cf2e1870d096665003639c438d9fa9c3c3ae453ac582d8a5a5b1c722a7148a6141fa10a11a14c2587a2aa6c71823d301ba33238ccb8e27e12d6f4659,
  0x18b29de2aa6e3fa60cfb9803fec13364615255e97fdac690804ad44f4cb7b501afebd97ff2a86b5299730065d26c199684bacbc2c49989526222c9788ac8987322e6e9704de5bdf7c0b9ff3f671d0b9ad00348bd778b44e5d,
  0x149cdb52b83a003964002a5c144181c0362093006d13a970e91590669757fb17687bdd2fa5dcbd57b9732e9369798a15e0065db2e95dd7a5ff6b1805de5d9305694b959d2dd62cb55812cd5f8009792fa5d9673f4020fc95d,
  0x1566e915964bc951714365fc5e1a532e0589c56b17687bdd7b70c2006919881caf697d2eef5df697aaf70165c26d2f30065d9849801d3246e41fef4df2be6725915f1bce002d62ab4f241660de50da3f4361030ec4043ab6b,
  0x8083eece8fcb3b3f6cf0feb3d3fecf900b3f406bfaefe6060a4e26106dc4d310039cd22272c881c921e71c871c521b0710603698179882cc15546a93c0d6c9988311c6c
]

def certLeftp6 : ℕ := 0xcd799b00653bdf86af6e18c0193f21e05c857faf1e02c838ff17e2ec5989f19e31c0f8af0d618c4986ef7619bd982301601bf57e2f5df4bcf78ef15ad0044d49c4b93980125726426e1a8011c24e6a6c099b44ea260019a1554a86bd86d19c2cd36a9106eb98040740e603cdc88f0103340a825044708ee8cd188aa5501b310cba966b3f5ae4debda5b934000e69042fa018729982d858c4c2760ceb2161afc5184dc0184309684d0e20e0dc1692322baf4a6c820695e2c8e49c92000c0d06c915f2b5ccc80310820c410815fabfd79000642c8191a685c0b455f2ec601234038015f12287f8355eebcc1c488
def certRightp6 : ℕ := 0xcef99f00b9fc857fb0ce2cc0587c1a62fc5d7bef5de207590318605bdb80f1a632beb802f7619c4a1a2ff61ac3019b03de2bf77e6f6323bd779ef1b000cc0140028c4024081a8983283383426419a000658098b2e40662a48cd19179b0326e9b5c6b99002b581c0ff1fa33594a610d400c678d1196cb59aa724e0e79ce0074b6b7165939000735789b300724500937534660c9aa252ea4d32b91004b256286b000804040ff202d6daf83b20240db5362000a8c830021a7245c3beb0095ec1c86dbbeb440300026a4cc9892f2776b4cdc8838e714e5b865a8b315fcbebbe4e4e603639ed540200120f6b41d323

def expandp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp6 >>> shift) &&& 2047
      let b := (certRightp6 >>> shift) &&& 2047
      expandp6 steps a (expandp6 steps b acc)

def unpackp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp6 3 (w &&& 2047) (unpackp6 steps (w >>> 11) acc)

def certTokensp6 : List ℕ :=
  List.foldr (unpackp6 64) [] packedp6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp6 : ¬ FormulaSat formulap6 :=
  check_sound formulap6 ((List.range formulap6.length).map Nat.succ) certTokensp6 (by decide +kernel)

theorem lowerp6 : ∀ s, HasCircuitSize 4 fp6 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp6 rowsp6 rowBoundp6 unsatp6

def fp7 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x1bcb9841c00053ea59460382031056a5e3202b46f15e02083f87e1c7880b68e500738ab5ce4ad938eb62f0de03984161f808406ad500af63febd4005de3f87e8fc1f60d84e61d8f1330018cb8f032a3bcc98ee00066a04434,
  0x1001779d23736a80e09cc4b07841af58392020e07e8361fe0dc00104bd4613311887d7116f40000100192dc461946680319919265c6419518e64c630007d7114068d2006344060cf016334050cb012002f4001bce0dcf4de6,
  0x1bf23089b5f81804cc5f93117c4bc5e8004f37defb1cd8110d3311ce681132fadf4af6a90039d1000022f98341a000c6783319a0c865831000349a044c0f6a34ea034be487dc322c076c51558c4be21b21ddf0bdf7baf6dec,
  0x132f988cc007336001fab2d0109922a2c7330018cbac632ab16fa800af46480460157c328018d158833d608cd57f800000d20117fc52398cc88e9c8089000b456406c0d57f851b98cc890dc9091bf798d580005a2b103606a,
  0x13dad68f20fd60a0eb04c5606e7a8e29248443fe131068684a40029bc109cd3726d4ca9873283839b15c020ff07c3f41eb5b3be40c2ab623f000211a9b5259941ac5600a4dc46606c0b813018005a4b2162265bef80834c55,
  0x138ac681d5f23c0d681e8fc8b03fe2ce660015eb041cc32f81c658348b47b5af8450757c8f035a07c003040380683fe2cad6076790e5007392b54e2ad36b6100e3c40bc7786f15e0524733038fc1fd160020ff08a40c2035e,
  0x14c063d4b94bc451651c803385885c808c4e42e31061fc3d8754d15c5485df0e61bc358662e24a8cc99737c554c9151ff8e666e09d9400ecdd9b73668fc1d99f3360cbe6fd06933b058cb009800af465c9c60701032e2db05,
  0x1c037fef9e007fa385fb0d7c4981c6900832f180d066234299c4ab9348788302e06c07810003f77eacbd692ca590b12fbe0201001834c5fc4619c7f85a206155b62136cc805b11f8069168e6c5752650a2aa3071820d379be,
  0x1c4c00136a69334658c90038c588c338ff0b440c2ab6c426d9900b623f000152a9f5379941ac6136b9d0e16214e42e31061fc3b8730de19cdf17d9d82d66a08d9701919800c65c5b19eb0dfa0d2cdd9b744673ce5a1f0560c,
  0x16d283618a0e06d82630a9a2b9171252a42ef1993283b412a84b7e1e8c69770d616d0d7c333e66c4ee68581010b63fc2d0004de8049b9041a4340338056cf194031991ce65472800334658c93fe8c6374cc00632a381fc1a8,
  0x18c588714620cdcaa8c061fc3d8770c46c4dd8730de1ac337db3668fc1d8373abfe8c782afae0cc037fef9e0032f183126071a402033c663d2a5ca5c59472e4046264330cb0098ca00633594b5e08833d9f1cd2443f2f5863,
  0x1426db433e16c299c3056270008049b9041a43406606906a00c7ec680c640b1183d6d2835ad9e01ff167148005418233283a0700d2338616d28371483b448dc8378febd61707e859bced9e32aa12df18d2eb9a1609b8dee74,
  0x16aa0deff8093158a9469394b61ea2da4489e8a5c3a28c299cef8df0ced82afae27bd0001009371a43406606906a00c7fc692caa7d014604af0bc8d39914c9b4d81cc67ccd4120ce00632c1633a3849c85c39e4d319cbbaa5,
  0x1c5c19e331978c17e73ce78c2ba26f8e10cd183b06e75c0382afae0cc017aaf9dffc4981c040d28d4428e400738eb3ce2ace39a44ce59128547e54d15c8b8939ca89d4d3188cb8e1c4d88716e2cc56d9c2d4293e2d80265e6,
  0x14ca4e09b5de8d680a1791ac3d1812bb9914c9b63162872893a2e95c5367e1b1855399160816238d03fe348348ce33414337376a4ca166237aa84b7c634bea5ca5c59477155193fe8c78bf105e6c0b81946939c0781227a29,
  0x100181c9cc6d4f12f13b28c3b52fd3c838554af915dac56e1a9585de8d6990cdcbb4ee968c48065484dd5d57a55034a355f3982a365ca8996ea025aa7b9669e8006070104e236005c3b87f0ce1ccdf1573766dcd9a3c00279,
  0x10d81ab190b425c0170ee1cc320016bacdbee4db010678de3009a0052662fc988be25e2f49bb1374a9d70be635601ad1580057d7dc0486d8dd7ac388ff0de3f4375e26e712dd2a750d90ef0bdedbdd7bef6663c638c15e5ea,
  0x18db7a260a8d972a265ba8096a9ee59a7a00040082472182e9136a793a79bd14340898e183d5f4cf64c71a6338dd85f3d689be2968c5610cd17a312009bbd1c402e05c0d80f0262e0cf1bf096635600016bad259ab12fbe02,
  0x1074aad123720e696e23278c6ec481d2db3990ff0be70ccc01f1b2b80018d53766f4537c63698089c4e70c678d0f83af02aa51a9e49c4734f12f13b28c3b52fd3cabe4572ed3b8385541a95825a3156b15bdde8e202236139,
  0x1c823dce60073963da0e1d9c527256903b448aaa398353a896e23692d17a3ce3ad138ab433b60bcfcdc83835ed158fe1ddedbdd7bef606dc7d12f0be70c179f9b90706bda2b1c43bc317b6f75efbd8e92259388e6a30edb55,
  0x14bb188b7aa041d90dc8a398b052f14a9688379f0f621c5186b0de19d057fefadf4d2583b40e7ad13a1f05e7ebcad7b4543185419e3c02819800c6781566e6f06581365a66300dffbe9a4340e7ad13a1f3f6422019f137264,
  0x18ba5731629b3f38af2265ec820dcf962fc5590f01c5b489813170678f10c09042b225a08c9e5dcb996f1b65acb39632be3ecad8df2ae54ca794b28e50c9f93b26e4cc9792b24dfac63a4ce5c791c3898cb462c8990717b9b,
  0x18f65714d9f98b893a1591372a27534c62c8990717e03c8781310e2dc598ac1a5f23e58aa2da4439801ce5c79392b4b415ffbeb7d34960ec71a2339e12d0a71d689c55a19d81ce9332c1a63d0e132d18b13628c42e512762d,
  0x119e06866819c86cbcd0b914739d2314582978a14b441c3299c4ab93485168aa2983e58a6f3e1ec43869cc6648f5a0868e5fcbb9732de36cb59672c657c7d95b1be55ca994f29651ca193f2764dc9992f25649bf58c749996,
  0x1be47cb1545b8f8ff470bf61ae65a3d9cc00e72e3c9c95a5a0b4960ed17a3ce3ad138ab433b039d271f84ab93484998d16743629b330664488ff470bf61ae65a3de92c71a2339e72d0f9fb21100cf916e3e01319400d96998,
  0x8a6c5a9b4d8e2ec8819d298053458b13390dc570a4f8834
]

def certLeftp7 : ℕ := 0xd23a434568cd0ba0f4067fcd99f33966bce19ab34647c8b8ff0bdf9c818f31de39c658570c617c2778705e25bf784707e0dbf97fafb616c2984b085f0bc582b03dfcbf57a6f2398326004cd8d300e4d8999310da9e1001395b8b5969ad0598b2d64ac52761ae5f1076ced81af00011811a3bc718ece915584a200414004750135ee3a1330db1c01cdad1600092b9654025500089d5746c4019381fa000530051685944e2644a494d24a75542a754c292518a0d3f2b4566bfd5baa755aad81aa9220021c5723a4bc4c229aa58a51403306951177e2793527113954aa889a0dd3caa35e6bc978af420711c02c4440276c2db55008ab957dac
def certRightp7 : ℕ := 0xc618334768dd0da133de6dc719f73be6cce39af34e48c8d79b1c5febe78f6f263ac4f85aff5f6c29836f1004c2784b085f00cd7e70c617c2b84f08e0fc1b82c835fd97c009af0a68a60d2292a9550aea3845089f13a38aff8eaa854ea98524a31442834fcad159aab09416c268024cad780280951a9d6d690788f1ca3a13989aa9c82c4f8a04d95baad4de1a1cc46153ea641b268af6ff0000000080113613625ea789ab9e731181ca06d5b8b5969ad0598b256293b0d6802ef8070736b400a962084bc9ab917364c868d7b3264cd29002596a8c98805274e90cd8d34f00055fcbe3f67e4fb9fd008d540032306a0edb384620441ce7800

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
    else expandp7 5 (w &&& 2047) (unpackp7 steps (w >>> 11) acc)

def certTokensp7 : List ℕ :=
  List.foldr (unpackp7 64) [] packedp7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp7 : ¬ FormulaSat formulap7 :=
  check_sound formulap7 ((List.range formulap7.length).map Nat.succ) certTokensp7 (by decide +kernel)

theorem lowerp7 : ∀ s, HasCircuitSize 4 fp7 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp7 rowsp7 rowBoundp7 unsatp7

def fp5 (x : Fin 5 → Bool) : Bool := (4291346432 : ℕ).testBit (tableIndex x)

def permp5 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp5 (x : Fin 5 → Bool) : Bool := fp5 (x ∘ permp5)

theorem depp5 : ∃ x : Fin 5 → Bool,
    permutedp5 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp5 x :=
  ⟨wordInput 9, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp5_false : (fun y : Fin 4 → Bool => permutedp5 (Fin.snoc y false)) = fp6 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp5_true : (fun y : Fin 4 → Bool => permutedp5 (Fin.snoc y true)) = fp7 := by
  funext y
  revert y
  decide +kernel

theorem lowerp5 (s : ℕ) (h : HasCircuitSize 5 fp5 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp5 s :=
    Rename.relabel_size permp5 fp5 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp5 (Fin.snoc y b) ≠ permutedp5 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp5 s depp5 nonconstant rotated
  cases b
  · rw [eqp5_false] at reduced
    have := lowerp6 k reduced
    omega
  · rw [eqp5_true] at reduced
    have := lowerp7 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18441924643393634304 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 22, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_false : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y false)) = fp3 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_true : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y true)) = fp5 := by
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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (65260 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 1, 2, 4, 5, 8, 9, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 4 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x109e4cd6a91f084e2b046c84d1af0d184c84bab784884784683f8452ad2440a138c09f3878405d05b284430e1b00a24cc6a200b8438422af4472ab4452ad4462a74432a94448411ae4548400a583f15721000820f15620d15520b15400021283e,
  0x11a746984784683f0a486538c4cd6a92ad24409f352857864abdab82ab2172a72152a920084f7865d05bc5b65b232c2ae1ac6aa00b2b3449842862861860abc85dabb85a859858857c0a843852ab81ab12584f5bc5b632c2ae2ac2aa2a82a61ac,
  0x1872abf14340854e16800086f569abe03c2416b447f86d86c10d4b486b10948986a24121114213b2466b386903a13b45a4462a400034223e86814013e03d6b116d24800923f16724516a2431690008678660071af0d18481a34671a54681ab46b,
  0x187e03710b02787d43129c10745542228041726687c87a87b3120e332c12587f00052751a4cd4be4b3abe10e0061ab6ce87e03710b02787d43129c10745542228041726687c87b87a87931216b32c1952466b355b17d87851b877008876875c0b,
  0x1192875abf14340888788f23eabe88e0c717888c0c31730c21710c116f0c000036117a1764986dc41207188d07816e88c41817341517141388b17942117741c84037688a50f88988888727c277247ac317417213d6d3076885c0c00032d144880,
  0x132d1268990094728981af0f289783f1ad6e88968578501a34671a54681a74698954b63618478405ba3b22ac2aa2a82a61b00a56e90f08942b046c0005ba4b70a51ad6e800589314104a13f04913b04789289100035b3478688906b403d6b1568,
  0x1342abe10e03c0060022476ef4052428a740624140423f4031408a64b413d4b513f4b6ac600086fabe14210d03c2466ee0058a48a3ac58a089289f89eac414340b88789c34d24703803c6eb87e03710b03610903510703443129689b89a83ec0b,
  0x110702500010c8b42bcaca2d455d18555217000035534a8b28b14068b0ac913d064ac8ac72ce14340a55a17f244009ac68ae88789c3528ad8ac03c2426f88ab00e10d00f10900d10745541225387c87b8aa8798a98a80386eb88752789c35234d,
  0x110703400010e8c045c13e8a645a24317723f17500086814013c03d55470142627c8bf4242754222734212774238be27b4258400708bd8bc07cc0d47a2eeacb3165881c38b688738037735334d30e2b01ac17a8b51786ff02910e8ab027109026,
  0x18c7312ace8c512e8c321112f21313020d12d20b12c0008c43f020c00887420b3ef86a2108c31097141f15b21f08c284e1af0d12b046c8468403aa3761ad0a570e0a948a31b176006c0d47a2ee00038737731e8c106b70903710c8ab036109035,
  0x18d78d68d58d48d36e92a92002ab2172a72152ad2235c32245bb20e5b72038c5856c0e1af4471ad441ad2ad15bd219840ad01aa2af71b03d1428d003f14103c13f03b13d03a13b0398cf8ce3754c110d8cd1a60078508618ccacf8954b88c98c8,
  0x13263182ae8ea8d927a71e2fb8e98e88e78e68e5071464ad88e28e127b71c3442ad4490418e08df8dead78dcad646407286a5b244638137832d3182ae2728da1ac8d913d71d1e559d1e68b6179425ad536032d2b01ac27b71c007861860abc4b8,
  0x1ae5ae488ac1185e848c1085a8f5adfadec0eabdab8add311256adcc0f89badb00929200526251a1375191328f38f28f155316f86a4468f08ef2aeada1ac8d98ed1ae71f1dd8ec8e78e88e4ad9ad78e68d80714648eb8e28db8e186a38f38135a,
  0x1ab8903902901841876900adcc0f8f28f1ae7ada90a8ed13c7224492b200b2af4472ab4452ad4462a74432a944484384284f0a49093109084830991789071a85811a527a71e2b11fb90634b2bd90590490390244f04e90187690013d71d8ffae6,
  0x1c13911846855abdc12ae81ad4738d88dc45705d91088730e2411aa0a513d72486536f90fae990eae83472b78dc45705d44a04813c7221ac71f856864909851ad1ad686a4468f08ef2aeada8d98ed72386534b09f37e90d90c9069058f4853904,
  0x19187266dc1770c5af1af07098bd386108aef9140714748621ad0cf3602e83432a290490390013a869724c138464be3738960a47232af71baeeabdc12880adcc0faed8f154b15aaecad09168ee9151aa7256ff34c2c88bd914913071474842862,
  0x120b1318db91b00725b8f28f155316f41701691a5191321ad72286a5b444638f376310ada1428ed13c7274631748bc46427b1a52791a41734622771a31714612751a216f46007091732e06d2fbaea9198e98d88b688738f37835a3453102b0272,
  0x1005262aed91f91e52914b51a137aec31eaf691620d915241729471af503daf43108979084830998f71787268592b11fb8f88c534b2bd9059068c2855af390490390244f04e901909852ab831325e90087688a84189b009455adcac4af2005258,
  0x117146116f460929070917301afa2b744a04892727719a2751999268b61ad0f12b12118deaf434a2bf8dc44f04f13c72788a9258ff84892485caf98fd8f58c285990985809f3759234cc1269224c110f1aa725c15c14ab8921841aea89b8d8920,
  0x19318ce841afc92c03d07172d47493084f07192f0071a34671a74691a54681ab46b8478458c592e855afb2af1ed2ad1ec2ab1eb2a91ea2a71e9ab892d1b14508418c284037792c1ac1ae72b00617b08017707cc0d8cf17892b8bc07c17592a462,
  0x1ad686a36034332d3208ef91691893b0a473093a0f8861b0185dabb855c16939add9388d88e28db8e186a3182ae27a2461ae9379361aa72f934387933aff4cd127afe0008443603430a203d93593434193392daffafeafd1ac72b8638de92f850,
  0x172d841aea880b058de8db92b8ce000948c1891694603d7310069459441770b29431710af9429419409258fe93f9248fc93e9234b90f94c110f1aa72f2af246b0439533793d27b19c92759d1e69268b68e05b31f1b0393c8c58c2c17909852c12,
  0x1108913b09aef94a4be373b08b07b0dabaafb93007172c62895195094f94e3ec00053543131e178006b0c88c0b117309e16f09c17108b1770c5b0b48531547f303af18e894db0ab09aef862c131ab12694ab08b070a4730935b06b02c198df071,
  0x14468b295915f2488a715c24315b24115a23f1590002469588af2e895795684e84d84cc138ceb0795584430e9548b29536fe10d02342228041c27787c89a9523190a1b0e17688c0b117309e16f09c17108bb0b48531547f303af1af070994c386,
  0x196e96d17742027a736b1796ab16b15c1ab139258f8b129248f6adec0eb1185090e8bdb10960b05866ae795f8ef2b38ea95e1aa95d95c06d73700a27d1b08e58be95b8d895a8db8e186a37b3463122ae2782768ea8d906d27a7362a2b0f00054a,
  0x18938a3892975b21978b1a96db1988927a45227d1b017708e17508db20582301942acb737b1fb1eb1dafbb1185090ec1b960b05866ae795f8ef2b38ea95e1aa97695c738b1b8a1b1ab1989289f27d1c397597497385d972939971381317970b18,
  0x100014213c985b2e18598455c2d85542c698397498298109e86573b932b02863ad1b2823f3feb2d8878ad95e0a4b2713d73c8a717fb2c8a897fb2bb2ab29ad1b288878ad8ac1adb270a173b1b1583304b26b2535297ab24b230a40a206db22005,
  0x141447b07988988b17741d84037617817417216e27574340314099040013d3fe13b3fd87588798f98e00598db3298ab31c1c85aabbb1e90e3472b498513d73cb2fc14ad1904b058ae8668878ad95e97603c03673e04d14498604a13f04913b047,
  0x1924c20b1e90e96003673e9329593c29a099fc1f99a731850c1bb358668ce95890baecc1899986790a998746006997171b34589744c1e96ac1d965000b3399534c3182728c19941c427e00a2751bd99399299100034c3182762725897442f5070,
  0x17523e006e3d33aa345b400a23d97ba3dd1b093a0f81ab0f986161d3a762b3a162139c61f39b61b3950003188c61a61a29a5731af47879a49a3948c18916142b3f88cb3e1770bbb3d9a29429a1b3c34d0fcb3bb3a9224b90f91aa73888a925c21,
  0x1b20942b1f923b45997b44992b438fe2af219b42b01abbc0eb41b10ad686a8ef2468c694693674c21b2b04539939a7b3caeaad55bdb339953182721ac9a634c74b39162239030e2526253920063c73422a362739371e3df03a3cd3762f4629394,
  0x127d74d2757438feb4bb1696a8fcb4ab149659a58e8c1196206b74cc10961859b49b48c4693cb001ad73e8c2c2295990498eb35aed92b95886ab468679ac97603c03674e009b2c24517f97f8a88a59ab9aa9a900058e5868ad8acb2727d74d006,
  0x1959b35866b3f9588ce90baecc189998679760371ad750b3488996e1774209ae2757438feb4d969b4b8fcb4c964b4a9a58e8c1196206b74cc10961859b49c46b48852b4193cc22ad692b86a346b4627c2469ac9761ac74fb3488996e1774209ae,
  0x1c27c26880b0cb28c2598e8dbb50b3f91f86692b00094895fc248671421787529b210c8cc9b197b9b097a38932937b30548d0b295a0005905823bd3af320312c231a81a61a29af17775107e17872a9290707468488f5b1e932864b4e90e841960,
  0x154b9b994895fc2420d91524675323338932993e9b84c110f889b451777512af219c1ec1daf074c9925881c39b79b627c74f3552d455d1859b59849b434c74bc29b138608f8abc961b53b5285a859b488c593c1ad75096003674e953932b0dc28,
  0x103a0717550569be9bd44a2b4aca2b097497c9819bb9ba92e932b55b4e03d72d84192d47b2f6840b5492c9bc97607103a3777540e59bb9609ba03673e92e1ac72b92d9538c293192f47b07e908178752866241729959b3fb06864c2a880c0faed,
  0x1b1397db5997e5c39c39c29c19c08d58d4934756b5855cb543bdb573b23af3ac3182b32721ad8c11449760a28b50397570569be9bd44a2b497497c4b88c98c8b548c790a03909f75673534207eb5617872a9293777548ce840b5454a92c9bc976,
  0x123f175997b44993992991b43b3c380b609cc2c2b5f89e8509cbb47ac6c2b9caaf290bb12b5d00055c5544463bdb579c83aa3182b32721ad8c18b503a0380a1758006888943997b44993940b43b3cb5cb5b9c79c6b5a9c5b2d9c4b3298db3198a,
  0x12b09d697c9d54b2b63758039757b06c2ec2dc1bb359d39d288755c54e4654463189d190a99827275900924740b24118b1426e45622dd97c97597b97397a9729d097847f08a5971d816e00627400a9432771d09409cfc2c3552d4245186243177,
  0x131e0061af75d46c9302b19dc75b7bb9dbb6655c465b462471421ad75c7339da0a475ab65c2fb3588755c465b4624790a1ae75b8b72f394d3766d857f19827275992b8bd0717558ddb359d98ce54b15d9d288755c4658ef9999d897675ab64037,
  0x1b1f9231aa9b2760b6eb6dc29b6cb6babbaf8c28b6ab41b10ad53468ef1ae9189367610069a29439a1940c479de3bd2b3ac31741709361a576007e959929b56af554a44637603a17975f15d2467348cf9dd72c9088411787327873ec000535431,
  0x198c9889893451fb8942b09077629659e2af07613472b4985ac59bdaca2c234c74bc29b138608f8b72b53b52c0ab718c2b70ac491b14340b9d99d2b6f8ef1ae9180a19e1247763005b32b319ab9e000058658086814013c03927d762006b20942,
  0x18b68e05b31f13442ad93c07172d4490448c5935b06c4692b852b41af4841aea8deae834a2bf8d88ce8df03c40b45706044f052887465c242471ae14376500924140824340924540a23f4071427538a57539a394895fc2420d10724676400598b,
  0x19dd8ce8d8c258b4b789e3c32b7651f13c8f341701691e86a20d10700376770114145d13d45b00055424424086803d766006997b6dc29c1e48b31d48330b47d2f9962c31b74af9b738584cc6a2b0439533759d1e693d9278e992658e1cc5861ba,
  0x11ab11ac348959e79819bb9de8c73269549e67682f507076392b17975f8488f5b7b03d7668c51ad75c24116824517f55b180143765b7a9d29d924676431125631325e92152914b9e55211415191323172688c21af75d31f279b06c33b798419e4,
  0x19f29f19f09ef9ee9c09ed9ec934768b7faf8c28c27c35b7db7c9e892b8ce86a9ea30e1ae9461ac76b8bc0bb9a2943b449a194094100038f3893813268c106b76a3e0b408db7ba3dd9e91b000791f84cc138cf8c69e83754c110d8cd1a6007850,
  0x1b591ab0d9848b12b52b84b29af7b11ad1b7eb35ae79ea9bc88695d03c06d76c8b32dd0392aa9f89f72464522af1f99cb9e0b839f68e78ecb82889b17b8117708696827b1a6b15c1a9e29f4af076ab69ae6b5bb67ae49adb80c361ab0d91a39f3,
  0x19388ae98e90b970b8600088f9fa20d90a8ed0a19f917176ec37ac5892b85ac72aa14340bac49f788789c34d34431103c24776d23e9718fd91990c35b2dd89e8e70392aab829f89f7889246452b1796ab1627b1a69adb15c1a9e247b2f188ab13,
  0x19ea9bc88617095d9f924677017f2440092413ff9c498cb2c98d98bac698eb89b88988887352b8724698f03976f2a99019048760372c2abf8728f12406f88b124776d97598397e974b309739b185a85dabbc48ad19729b0939b0538f32d389324,
  0x1b8e76eacb76c98785baf8b55b8dc398aeb5888f3269fa9fc9468ed0a19e117677209217a88c08db200008861709fb88cb3e942b1f90e3476e4975b2196897847d2f996d5801a627a4521ab0d9b11ac776fb2bb5985ab8cb8bc38ad1b8aac4ae7,
  0x19cb8aec0b00929291e8f3003767b7652714690b9ca8c486a47a4463269fa20d9fe91509e4ae7742aa9f7aca2dd9f800035b3449ea8b224777376ab5cb5b9c79c63552d334d2c18ffb2d8fd9be90c89135b2ddac72aa9f79f824677097cb8f9d0,
  0x1863ad1b35ae754a47a4463269fa20d9fe91509e775b9437b30190eafa6e4ac776f24777335aa04a03a0232d93d8e706d2faa018eb8e4ad9a00176772b48b2bb59b93b8cb92b03953857adec14880b00b0c31f27eb91b90841ad7b519ff8b4b05,
  0x127c94613c13a17177830847e08f0708b72faa0000037b37831331106e06a17777793437e0a134b90c90d9059069029019328768f4af7abfb96850a05841959904b05b9595886a44620d90a8ed03c03624677647303c73584584e9334ae774932,
  0x190da0a34476d9f824677606b76a038b648909d6a09975b699838fe97492597c0a53599d5b979e7a085c4376982a07981a064b29d47751ac76bc15b55b8dc35b7db7c9dd8ce9d392b86a46532631331130e20d9ac107142779005875b19b1a887,
  0x1c27c2631f27eb289ff8b4aed91f00925d91a003767b7652714692b86a46532631931331130e20d1ae10717877a88c41917341627400a2731a12791ad2771ac95bb8e77827d1a827b1a69689e29638e807133e4986dc1777778f85b534a8938a3,
  0x158e1cc5861ba9269b78b69ad962b6cb988e03779f29f19f09efa0b9ed9ec9347683552db458068ae845706034a2bf44f05231726c32028542402a41b01b51f13c9eb9e89358df8de03c40b24600924140824340924540a23f407142779c3ac28,
  0x18809dd8ce310258b91b90004a0c76791e8f341c02091a86d8b4b7610b3f252f150527146932b99b02c19b70c25c3210971451a1378c486a2108c320d77b8bc0bbb3d9a29a18ff8fd9221aa9b210c9b19699b096b48330b38932548b31d93d927,
  0x16289519db9a43e6b249bc17907109f77d3f410c8ab3f11073ee20a00820d77b109714b5086a2108c377c9cc0a384d48531a1ab11aa0d8fec349e7982a079819bb9ba92e92d95337675fb5690817877a8c21af75d31827331f27e312262327290,
  0x10a209e009a10125898a0d9828cd850c348959819d54b28c83c98c732cacea0f2f647a07f37670e84e4aea0e86577e09f77d932afb8c285092f841af51791ad77f88d07e8489ca8f59c90003aa9bc1790710a177e31a4840a38fe974a07981855,
  0x12782762742728c100907178831a4840a3af538134d17978703310e00410903010702f00010c10aa1403f14498603c13f03b13d03a13b039000142a13408240b2e40924540a23f40724740b8a588703ca12007c131ab47284684592e000a118c6,
  0x1904b358488fa9578e08875b2a1830f2b31ac1a50a1a17343789005c0c4652e8b0fa13a12ac49569da84e90bb071ac7820a493437692e9b092d38932c93148c0b147b07b174a16462afdb0d86392f1b1a159519db3d416f460171461177470000,
  0x19d11a50a19e106d78c8b731e8e648a0a848509f000b338b5a19006b16b14af07609de3bd9952b31a5ac31700a18b517478a76017707db4447b2f094193d07178892727719a2751999919265881c38b6179787b9a8f4b0285034c2c5b1088a91b,
  0x1acb78ca19b699628feb5eb689618fcaf9c48b718bdb47b8a91b8fbb9bb6f3119d11a50a103c07078d76d9e0c3b27ca1d1a68eca1ca1bb82b86a1ab9c177086967a19b4c9e2b699628feb5eb689618fcaf9c48b718bdb47b8a91b8fbb9bb6f311,
  0x186578ea10932c2aad5a18a212471ac09ea171ae78f00617907ec0d92917747007078d3437898f9b6cb9fb2ab9eb29af7848852b41b10ad55b2a18a212478c6a170a178e76d9e0c3b5812f98e7a00a0117678a9a89912771d02751d8b439cfa20,
  0x1a183191ac03c1af7931c334c2c5589314b0f34219e57e2efacb315000a1838037727d8b58b248579208b170a1609e16f09c47f3034853158e894da2300038037a3778c11748b517679108017a0068baacc8bb000886a23007c131ab4724aea0e,
  0x1b458d8b5127b19dc329f486a48b37630f2b32ae246a2509e06d79578fa0f1af793857b55b00b7055417a88744632c319a211aca172477943278e848c0b194d174791a23a24485792b0ab098b6ba1ba08bdc1784293007172cc1289d7873ec887,
  0x10091757973428594ae0ce0a5472b4527b1e459c337a095d06aa97a9399d0938acb7952af1ee848a10a0fb06c33b41ba5ba48c0ba386a48b48448247e47c31f30f2461ac17693b0091ae796000952ba2126896009472845933b06b4e4ae0ce841,
  0x1842862c13ba7911ba08f4855c19c1b10b0228d841d2781ab4728873423191ac174070ba67988b732794d94c91494a8469301ae79648509f48309647d0849fb17707d47b07b8cdb4eb1cb7d1710af8db48c0b148a0a800088f31f30f2461ac93b,
  0x19a758730b5812f98e793d8e3a01a298e48e58be95906d2f198eb3591b958a13baba00baaa2888738f389b3399537631f317a212461429e117779919e57e2efacb3304920bc326292a1410d02842328131e732b51b50ba91767918b6b09ba8913,
  0x1799b69ae6b5bb67ae4baec31badb74af9b9e2af1ee8488598c2a10a0f9090a5798175797932959857c49958b00247794c1bba4baca13ba386a31f319317a21937a1707079a1769b42406f889e8b103976fa1e9ab9e09f69aaa1f58f31da209cf,
  0x12ae8c688698f0a179c79092917975f848a108c28c517747092f07079a95824779431626e31025c41b01c415012932b55c2aba4baca2a318277313266ba3a1341300d41d02141601786a31f937a1710979b8b730d8e65861b896f27a452a1a177,
  0x100038137631830f06e00917779e472898c13846000a118c6ba679d8b32c20392a19d254a15e246452b838e7b9c27b19d34c745baf9f48e88e69f596fa1aa19b9aae4baec31badb74af9b9ec48abdb71c3589daf29ad8db91ba2386a37631830f,
  0x18c18b51767a03354920be35a2e0b0f56218f34207e24673492954a75f90817879c17779e2af1ee8ffae6ae5ae4b6cb9f848b2ab9ebb1a0f9320a579d857adec0eabdb41ba5ba4bacba3a1386a32731830f937a171ae79f8b72f18e6a288e2bb0,
  0x14b034f47d085acb3304920bc1767a0b0ab09ba8ba1ba0ba78bd93007172c1ae79f31125da2a31927891e41c02091a86d10979b8f4b02c2dc3932629231e280ba3a148b486a93710c10a00903c7a10b1174791b0b8e894da2300038838037a377,
  0x110d00f10f01010900d10700c000a2c2d23521cb45605f8b098c44f2c058e31c89313ba2b2e334a1b938610835b1de59732f58630a4be373acb330ba837e0f24b6361ba71ae79d0004933c33ba9c83aa27d1b01ac8688b503dba67a20dc3792f7,
  0x12466eea34a33a32a3120f3f621045810c7a110b02241d278c3ba30a209cf9a7941b69ae6b5bb67ae4b6cb9fb2ab9ec48bb58e7b00a138c2a018e3bb48e4b47a2db058dba2a8aebb071fbb33429ac1779360091ac7a646fbb2887009a2d8ab00e,
  0x12471955682e689e9d60397a74cc38cc1cb0485aabb395336857c384990c4850416017a26841a378c031e28098ea2db2889d86c8b490b71fa369bc17710a106936a1710c7a8181a358a8887352b8731f98f0397a7c37ac5892b85ac72a154a15e,
  0x1a29841bb6a12bb0b589bca249f90370091077aa8af2a10372e654a15e5691952466eea34a33a3251b8774589cba13a26a2d8c0ba38aea2a20f3f6a2c86a36135234200910d7a93ff2400099be24516a24316989154e2b097cb8f9d095a313266,
  0x17a69cbb8357f2f04cc38c84885cb924bf8d4934388b043953364990c4b06b29c2da26a13add8c0a2db3586ca28bb7a2aa2ca399ac177a380097abb9437b30190eafa2af9858a189f97485d9399388e231927841c020b558e7850a018e48e58e3,
  0x1a3a86806b03709f7b616a244b2e1692413ff9be98e8a554e2b089188724698f0373477ad301b1fb1e90e9b6b24b230a40a206b3467acb9437b30190eafa2af98513d49f10a7a82471951077aa5682e6ac77a731e2808b410d7a99d6b3097e1ac,
  0x185eb01a3c4bf9f08d68947b7c38c2fad6ba98610008c6a24a3b4b97b8a0c27187b3180f987f898b6cb6babb861bba0004b93ba9c8ace0a1bb92117b7005bb8b85b9d9cf9a7b5c5c4376a078938a3b028928509f6841a208d88ff9a9a089de3af,
  0x17b6932b5fb4eadd89e98ec0f9a9a39a439769f90080387bac37ac8bbba209cfc471a4a420faac589fa1ea309a7941380b607b8b6cb6babbc48c2f89ec0fa129a9a3923e1aea249f90380081ac7b9b949d092395aa41002a4026ba3f898a3ea3d,
  0x15c4376a07a068cdb55c3dba3ba9a4d177a3ba4c021a4ba37bbea48bbdac0a32a31a4786a3193130082117bf28b89ba1400526b873bbca3e86a327316008a4423e8fd97890c9199deb2393635a7bc23e8fd97890c91935b6e43467ac1ac7b9b25,
  0x1a4432618e5622e1bc39109c487998d98ba5298cb8898897f989a350387baa129cb9cac1c35a7bc9c9b2ab73b1dc0abc2850add873b05a27b58446c3ebc0004a4910902ba48424287bbdbbca4fa3dbbf7bf3200b2a3031208e940941942b5c925,
  0x18f7b03854bc2850addb05baa9a900035534d344317c3e1427c4986a57a56a557c2b2c98e03d2bf98c24717398ba54b8998800034db873178680397c317b24800998424117600024624223e5557c23689c69399c59389d28e29e589b87b878bc4,
  0x1a1ea309cf9409a7941b5cb5bb9bbc78f81ab0ef860b6b8f6abbb038cdc0abc2c2fbc08d886c8cebb7bc6b90413bc552f52851f27da4310c10a0a4a3b0057c504f13c99005744e2bf14106613b0634512c94592db03c7ba0397c39ab58730b897,
  0x103d7c79b21178cc97397b97297a38f32d9d0bc08eb95a8ceb78bca002a407c552e15185fb6c85bb2a859b1dc38bc2c2fa148d8bbc873bb7bc9a3dbc8c3e20f7c62c945005abb21427c49e05812f9a0031025891a86d10902b424287a1f3200b2,
  0x1417261b90004a0c2713137bfa30a1eb43b9abcbb01a5c961b2ab73a4ca34a33a47bba51b877a5b7c6bc0932c48abdb41b70ac4ac0753a5aa2fbc5c3e4467c805a14299005e13d05d14106613b0634512c94562d14592db00035535234d319144,
  0x1a2c8c4887006a5fa0c24cbcc30e71a4467c88730097aba27a2c8c4a399aca50a5e00410748086b13a8690644582d855d18598d98a0387b913f4022426f82476ef88e95998ea1203d7c7a1f9cf9aa58f31d9f6a20c471a4a42105bab87d9dda5d,
  0x1a5fb0583ec32a6071f3e2000bd2a622f2bd18f5a5e8599eb8c59e8935932bd0afb8df926bcfb798dea018bdbcead9c3f9e4a5fb0583ebcdb5091fa27a4100051a30e1aea6103d0037cc877a5b13886a008a607a5008a0c24cbcc30e71a142785,
  0x106d00800520f7d0a0c24cbcc413bc5bb9a6714c528287a3c42502b2117bfa373180f932010f10dc40898a48a0dc343127184c0bd4b63a65a642f2bd39eb9e89358df880932b91857c179ff9268e7b000037cc8de30f03ea018bdbcead9c3fbb2,
  0x1ac0a60a6271fa36313bd20024ae7d100587187213b489a0598c247173b899048909cb97597c9ca97d1aca4210fa0dc344b735c4c6a69bd4b6335eb7faf8ad4c19bd5add37e30cc0fbaa8db321287bc6a13a2742502bbc90004ae4221aea68109,
  0x10024af7d218124673e8a888e90498e8909cb97597c9ca97e84da0d8611ab6ceacf4bf36e9d54c6a69bd4b63370a6a38631ebaba5d878210a5b7d08b4bd3b7f20b3ef857c3cafba378e7b0010dc408e58e3bcea018bdc3fa48c0f9ffa33a138db,
  0x19e79ba9320a1370ade863a6a85038631e841babb05a5d9cb8aebd68780003473422b320c1ad17797606d0050022117d33874cd1279ba8dfaff03c73584e84d84a880b919ff8529dd920a6b93384caeb849bc853544684430e1ae1440a203a006,
  0x1b8990489097d9754b735c9e709e86535ebd537e30cbaabc6a3ebbf7d33461b095bb229ebb1daf3b4ea339ff841a608739cbb05bd7a279cab584ae47ea3aa6810806d0080021ad7d406a876a0a870b96a0524718198db8890489097e9754bf36e,
  0x171fbb38c6177a630397d60aaa5d878210a5b13d51f26b317098bdbb13b12adf1ad7d487d41726195a3137d1bd30a5a6d7d2932aeead4afbbcfbdaa01bd9bb4c3fb05bd89ffa67b77873a13a27a62000bd2a6c06a876a0a871b96a0598c247173,
  0x19af0372477d7a4211a1a5117973be09199059f88ebbdfa3cbc3a6f9c4a6e98da52b32bde98a97fb31a359aa9ab9e0baf9e2962b6cb98b39bddb2abdcb38a5eb7bb49b99c46bcfb798bda01bd9bb4c3f9e48d8c2503d7ccbca8dbb50a60a6ca62,
  0x18c6a68a7203700800320f7d81dd35b2dd8ec9f88ebb78a14bbca3ca6fa6ea6c8ffbde8bd9208fd9ad30f07d8fb47b2f18f98608488ccacf85c8f597b8f4854afb97a9cbb0037b305a71add9b6be196087395a9a99d9a70bc832031227d8c6177,
  0x1a27a62bc8bd21ac7d918b5622dd2406f89f68ec8eb8b1a1fa1cc478f98ccb8f37b305afa7ad2477d7b78a14a459aa9abbafc41b6bb74bdcb7b8c5c4c880b009e4add8c048d0b283ea7195ac0fa4686c92121313fa1398ebcabb7bc9a3da2ca39,
  0x197603c0082467da00410748086b10948913a9904029b5984ac59b4450a747458fe24776388e8fc9e5a34a5ca47c427d8ac77d6c2bbd1c20a5eb7b8c5b06c46bcfb79a018c2bd9bb48bdc229599e498e9dda33b28c2503d7ccbcaa60c32a13a6c,
  0x1c35b7dc25a67a60753a79a78be4a36bd27dc0b248c329be3b253759328cd863ad19b79c78d8b5a9a9b7a000458a3a9d8a50a753207db93437e0a134b90c90d905906902901876abfb1daf7b96850a059048419590377adc0fbd695886a3471ad,
  0x1a2a8db0087dc71fbb3a4309e0700a47dd7458fec2b8fc961af9b253639c69c59d29e5c4214c5282833207dbb2d9be44a2b4aca2b09d92467da3461b095bb22bd395a95303d7cc880a419e4a6ca621ac7d9932aeec0ebe5b00a018e5a29ad88bd,
  0x103ea26a2a0087dc8e7a01bb4ad8c15c33bdac3fb05baca5f753a7cbe4bb3a7ba7a8af2e895795684e9da8968461ac79d95544684495403aba67df005c0c0008684647de1f28f53762f18598e893206b7abbe5850a018e5a29ad88bdc3fa288d8,
  0x19749d59e7982981b99b02ad1b35958a139d390b9552461ad97603609f7e1b1bbb8a0a4582d89bdb9655d1848f1a0524715e8a99ca4af3415b2a642f1af07ab038b648909d697598397497c1ac7819d54c6a69a66be67dd0a57df4647dea28143,
  0x190a03635b7e42ed9d69d59ba933b06b4eb70afe90baff8de9554461ada7e76f9049cb9cac1c9c94bf9f08d6a7d9347e1b2fab9b4eb70b95a139551ad9760362467e218455c2d845906513e0058a29bd8f18a3a0ab96a05959038b649d6975983,
  0x1c218fc5c39c39eea809ec9343639c69c59d29e589b87b878bc4a4432618e5622e1bc39108c29329c4858b0c920aeead4af7b324cc12898d879a528aa850b313602e898a8a897f8a9b51a7fc22904b50be89cb8aea70bd69d3be7352b87342247,
  0x198db328aab88b318a988a8ff97e96297d8979878f89ca8488fdbecc10bebc43af7beac22be832718f90ca7090b5632e0bbabc835a9d18aca82868a81b272117e500a2774172754161720068889a8993992991941be9a19a7a9ad92b99488a8fe,
  0x127741a2754191740069a29a18ff88a8fd3772ee8f4beebedb7e9431710af8d890c94088738935a3262b3a8213da8106b7e63135891bfa83277417172006b3d27b1db2751d88889a1a2027d7bcb3ca19b9a9c69c59d29e589b91087b9c4920879,
  0x1bbf7e52413ff32718f9809c4b325632e0b318ff8fd92090c98da528aa35b7e498a97f8a988a97e96297d8979878f89cab93b74bdcb5db84b62ab9b4e90498ea7fc22a7eb35873bd69d3a70be72b39d8a25a840a17e741b278a1d1dba2027d7bc,
  0x18979255bb35ca06af38888504b60f1bedb7e34a2bc8d8552173887a86bf0a8213d09f070a753177ea510a838bd9f58bead5a85276bf013d0701717e9a1d1db27d1d48eca1c9f5bef88996ab16b17c1ab15af07e6c2cb5ab7a921002a4026bbc9,
  0x1a6d0d19301ae7e017688c4191734161714148639ad8503772f3b1057f199afc17816e06da8919c8aa8a99ca4af341bf292d00047a3aa2b327b247a88a753777ed198bf23766d8afc06da871ada8395b2754199fb1740061717e927b1b8b81bf1,
  0x107006d2767f100089a952b0e49933e0707e01769fdb34bf35891bf5831ada8327719aa098fe925920b97a07a068aa857b559098a9850b51a7f9eb9caa6bb50be84af341932a7090b27b7edbf292dbc847a3aa2b327e27c274bf0a88a753777f0,
  0x1a898883177ea9759749259e7981a06a87adeb55bf4beab47be8a70bc3910a2c887a86247a8209f070a7513d7f36d317541a17341788b9ad8d8a23b6f27c24788613d2777f27e9a8abf35831ada83a87a89888a238bd8bead537ba8524717613d,
  0x1ae9a6a3522ce38631f55a18158e1caa5d8789ffa53873a700003ba3422b327b24720aa88a7500800220e7f436eae9a6a3522ce38631f55a18158e1caa5d004a0c271878bc4a44920a8b27a7f12777f232618e5622e13181795542c69f43777f0,
  0x107006d8b20391717fa1d0a1c9b8a8abf35831ac00038937b88606d2777f935cbd54b60f137e30d34a2bc5861b8552173bc6bf57f420b3ef95910887ec40a48bbda609dd920ac0a8b71f3e5bc857e4463ba3b23132b39d8a8c8b203927b7f536e,
  0x1a2509f9e103906d7fc1d88ec4930b716e7ef274a1d7f547b2f18ffa088f4b29850b479f4840446313a86278276bf09fea8c8b20393767fb1bf278a1d7f59f43777f0a1b8fea072751d88ec8ffa08c43b4eb47a87bf6afc446313a86276247a88,
  0x1a8c34b7ff36eae9a6a38631f58e1cc0003bab23a8c3537fe0b8a8a9a194200038f37b88606b7fd199274a1d7edbf23767fb2791ad95bb8e7fa31216b2777f954e2b4a87388a8d37698513d7f392597ca069bb8cdafbbeebedbb6bd7887a869d8,
  0x19263427e43458003537fe34b7ff27c7fcaf07fd8ffa08925a069759e709e8657e72467e2b1db29c2d904a7fba5a7eb35bd69552b3176976a841ad80134a90d5b41fd3782fb8e90003acb23a8c34580035c4b60f1bd537e30d5861ba0003b2b23,
  0x18c614495da8406d80426ba3ebbf14852727d86a31e316008a8f28742502ba4fbbf7bf10887ec403180f9a48bbda6000929c8c0ac032010f899898acfa0d98298131271832c7811a51179e78f48508954b28c83c9bf7acea8e341afe5b2a642f2,
  0x11a510c9b19b03893299b7b5a98013c762b7a921a4fa3ca6fa6ebdea41bf9a609208aa87998da52873a70a359e08a9b8897f9e29b89048899cb96b9aa9abb16b83966bafb149f4baec11b93b74bdcb388cdb29af7c44b10b35a7aa139a9a2ca39,
  0x1a2c86a4be4b686e8c61a210c0024b980721d38178b8fc17478aae48ccb8f9d0b8e0af940388a8da90805a7a921a4100052851a3c3bf7386995c231a81a61a28c10a18b506b00380610f8981b1115a0d1a510c0003208c61a81a24c1805a4210f,
  0x1a3f30f0ce1aa9b278ab6d175a93b60807a46007a763c921313f00380620b14aa3ea33a3db6ca7aa4fbc84be4b64ae3c3bf7386995c231a28c10a18b506b20f8088039ff009a920ce9c9859a3f87f09fa91361932898b0dad4c19b70b6cadb861,
  0x1c39a7aa540008c6868a81a943009fb9259a89249414b36ce8fe4cc1268fca349e4a5cbbaa3389ba53a60a8f20f80892087fb13a3fae230f0ce85ab12abbb5d8f4c4aabdbdac26b518d8c0ba54a7a899bc88c6868a8106b1ab809000a8f92087f,
  0x13431f09ae2b0907804970889a8996bbfdb4d966bfcb4c9f488a8e8c36bfb962a94b2aaf9b92961bfa1ad801932b99c4abf4c44c22b35a549d3a7aa13be71ae0a4a8414280b09da1a941175a93b60a95a4280985eb13860ae2becb53ae0c48c44,
  0x1ae1b52beba33859a60a8e9201ad7e38de30f03ea5fac0bb271f3e214280bc4cc44c39a54a7a9d3be71aea840a480ca4211a1a5117973be096dbdfa3ca6fa6ebdea35a418943532273451fb89ba60904a8f9208739cb31f1ca3171b8a8b71f3e5,
  0x19561ac80d896949857864c2ab35a540a480c9d3a96a8446580e0cda67873899898aeb84900979d1a50e08460004b23aa9540a51ac80d6ce4cc126878b8f8989d01a578a9fbb6da19b9aa34a5cc4280893d9279268b68e032c075962c36bfbbfe,
  0x1af291bb5cc212b200b2ab22db5b2a94302a742f9dfae42ad223b6cb72b2aaf9b92bfac4c843850895a23a7a0002b02aea85954a979a60a481100092089a95230f03eb51a5f213a78be43e232d6d1885875c0c90bbc84641ae1ad80f8af2e89da,
  0x11440052af3e91ab3e827b3e51433e26233911ad80fc0c71e3ca30e25261d3a762b3a162139c61f39b61b395000464a7b0078143594b280d0a4811864b4e8950002b02aea851aea979a61b081200aa8996cb4d967b4caf03249b8a1a88ab7ea19,
  0x19d39e9a98a7a0087cf00027c8c6a9930f816000952ba26d1009a9203e885a5f87583ebcdb509e9007814c0cbc8a7ba982f406e3d33773936263906293943aa345b400a23d97ba3dd1b08126253923422a32b13eb27d3e71793e603a3cd7523d1,
  0x1bfcb4c8f9b80c36bfbbddb2aaf9b92a94b7b009a92816a8ec02b99c4abb5c01c00bf8c22be1b7cbff9e9a98a7aa2ca96a97a9927c81700aa8996cb4d27b19d967b4c88a9f4c2bbd1c20a940a08d37dfa8eb06c4abf4b0014303e8bdc3fbe1b7c,
  0x1a1ca1b970b868ffb5c8898fdb5bc1e8fbb9bc1d8f9bcbc31bfeae1b52c3cc168e88bdc26a948d8bff9a9a98a7a000a51a9793b0a181877ca6fa44a6e89b3261db3181c0a8f8eca1b31f1ca3171b8bf6b3b9ae889a89b3a96bbfdb4d8fb8fa966,
  0x11aba7203700320f81c23e9718fd96d922bdfbbf81abf9a3f87f85c85a71f3e50004924843c3b579c8c231ab9afbb927b81b3178fe96e8fc9e5a5ca32000484b579c82b327bace9afbb900321181a80d949b24a118c6a9bc37ac5892b85c3b8ec,
  0x1852c008bdc26be1ba39d39e9a9aa7aa98bc88c6a9927d81d6f88b124718e24118ba1fa1c388a8da908055622dd9219f68ec8ff8fd9229ab9aaa4f967bdf965baea3fb98becae1b73c03c4cc2f9208d88ae98ea129e3bc886f49248c34227d8c6,
  0x18dba9aa7aa989e9a2ca96a991ac81e00410948910748086b13a9904029b598488ea34247179ac59b489fa1ea1bb9aa5ca339e5a47c4281ca60bf987fa3f98e8a5befb18c1e920c1d30f0ce8e8c2b1aa818a94becae1b5d859c03c02857c4abb5,
  0x1be096db1ab199aeb9cbaf88ab13848b12b84b29b4eb47b059708873262b32749fe1711429af03727c82181b1aa817920a8b9ae27d81d970b18a8996bbfdb4d966bfcb4c88a9f48e8c21a94961af9bb1c03c02b99c4abb5c01c00bf8c22be19d3,
  0x103700606d8263299b7c2c3552d345906513e0058a28a38929f613da56a748245968228f4b026289519dbb6649248c4849bc8689af03727d8251c2a1bb9a9c60004843b5b239af34c8241dec04be00004923c3b239af59682206b9c48a3892c04,
  0x117924649e9b413a7788a189f97485d93938131796e9e510a786a47bc442a28ba44bf99203171b8a8b31f1ca3268219ae27d825befb1896996b9649f4966a8996cb4d967b4c88ac21c20a12c0abb5c00841b7ebe1a2390b9e9a2ca4d9fea9c0a1,
  0x1006a199438fe9408fcc2c9c63552d334d2c1b2d9be89197cb8f9a237b7fdb3d9a1000bf73869bcac395d8b506b03738f8287788a313d0648a09839b19b03893249b8a8a942892b1f8cd864c3d90e90b3476e4000a861ad88686893603735b827,
  0x127d82b6e49759e7346aa0b63829a7a0a5a6d0cf1ac81ec02b5fbb5c00addbe1bff8dba989e9a96a9982a7ac27c8273476e435aa04a03a02828acb8269629619329eba12c3cafb4af0cf9cbc00179a9f95094fa9ea9db669bca9c95c0060a1829,
  0x190c38f82835b8279629618f4b62b55628aa2a9f95094f94eb66a861ada9c95d95c06b82d00ab9cbaf00038637e27ea8527427206d82c825970b86a8abf3b229b6af07acb1eb7f864b4e4af0cfa7fba5a718d890e447aa19bf3462b3a8286895c,
  0x1a71bff27b3e5a131433e2a981ab3e81773e42473e371e3ca00682a0000701ae82f08116e7ef96327482caf082d88a897962b398f7961b38b1e27d82b90e9ebb2fc14beeb1cad74af0cf8d8a71447aa19bf3462b327a17686895c1ad82e383972,
  0x142328193031e7328bd1ae82fbb087c95289ab0eaf18cdc3d534aacaaba79a78be4a3639438e37a17706d83108116e7ef96327482cb5eb808e8a9427d818af9c07bb1c031ad82e3477ad8be9cbc06c4baa7aa6a15aa2aa5aa4aa394e9a43cd8ae,
  0x131e7328b687506d831b51a5f8dbb50ba91767a0ba894cc0837e0f21ad46caef914ba794ab084b63618f48428968469308bd8dd3c8c4baafa15951950aae3ec1ae82f000aad0b3b0b32028942502c10a78642a2923270bc49333094c10d02894a,
  0x1b5149933ea09b979ba953b5092e92da7e9329318c246480f3c8ab1aa707c92fb00a67841873b35a2700947090ba13c09a681ad8340bc3262924937a2a1403c7a110b01d41b26f10d02831609742328114303e4823090087cf30e07c47a2ee93d,
  0x16dca099d6b979d59ba88b92e92d931a23a7fafdb6592fc3d90bab2c090a41ad837834a12a7e46480f1ac8350a1a65a6488d07ca67a5fafd857c1792f852ad1ad6ba9009470c09ab28029baa9b0003c9bf73aa9540a20a01ac83529689b89ab0e,
  0x18351ad3ea931a231793e671e3df92f843852a6bc06c4bab3839ab2c0975383a39062339162539230e2523422a36273930063c703a3cd931a231793e671e3df7523e0b407ba3c6ab2aad61d3a762b3a162139c61f39b61b39500062883933e498,
  0x154a75fb0fa13a12b5634207e178790929b6cbfbb2ab924afab48358c2787ab6ab583a92f852a6bc06c4bab3839ab2aad413bc51ac83b00b2ad2232ab22d2a94302a742f9612af3e993e9df1a4a423e82b13eb85eb012b31f29ebb2ab924afab4,
  0x10019570392e8a13956a1284e8969da84646480f0a48371ac83b03bab583a92fa6bc06ab1ab3839c0983d28942502c32118810a7a155d2d710d0233550b541c27748d32c31917a93f55578993e87c9df8738f9a70bcc00324ca2224673430e75e
]

def certLeftp10 : ℕ := 0xc49c1fc0ec14c0ac30c14c05bf8ad4be2ae3bbead7bc1b70abab9daf8b7dad3ac9b5eb7eacfabdac0b75b67addad4b4eb61b5ead1b42af3b00aeab51b4faceaeab39b38b36b16b14b30aeab14b00af6afbb00af8af7ab7aeaae2ae0ac4ad3accac1ac0ab9ab094b961aaa99f973a9ba12852a719d385a969964848a8ea8f8c28c796f20ea233052f39642479b88508419618f5a7f93d8d89559d48e7a7693ea5b8d89717bd76396185b9648bd8e483ea1390b2138c9a5ea638e8855852a298db25185e9e3a3ea2e85e26ba58a5306ba4ca3b7c1a4ea4987aa45a1fa320068a2a278d89cb8e5a2e78485947096596285a8c00aa098a2711f3860a58dd8d886c32d911846a229c9a1e96a8fa8fc8f485f3888f290b92485a8f529825197a9fd8508f68f48d897f98a34496f89f8f419f97096996293288b8d88db95318788028b8743f585f85c85996188a8d837694494186085a85293f93e9df9bf8632ed8658569c79cd8648f89c98fe8fc2d89879bf3b572886454e85c85b8c086c9b385096896396c96793288a8be92c4529a89a79a58c23e17499770b89948fe8fc8488f599d99b89d31738198b98898785624391017097d85c8548a503697b9343af97973a97294592490f8f48418a353851b88996b9689669638978f744188b9570c58cd73232791391494989685787524993285585f8504730d08c247a8639288f68cd86391c8407288643d333991712a8568ce8f084b8dd1072d186a8fd8fb8f98978f88f78f68c58568418718738ee8e58e38dd8db8878548538518418d18ca8c68ba8b88b78b38a48a08af8758a189d88688388187387086e85285e85b85585385084903b7530a06288363ab0001b17878324307533c83bc3bb47b1b12b27bb06f1797534b27bb44778714481980e0068151aa1ae1a480a38030f0a54c18038025c406d19d7717ef09f7ec27c27a03600a1760705b377f7e30a010f0707e021310f00771f03934c21003c29d3e31432714af7d53d92294c01427cf4b85b23760087cd0707cb7ca7c927d7b720f71f51700013d4505553ce77c1731ae0a414c2112b37c02750180162633f73f63f37bd1771ab25f0050ef13d13877c00827d27d06b00400076f1401371431390a04130007a57a345e25341c07d3e429c1420a17900ce30f32e1d41c227b32931778a78b4460091736287867857841b07827810a410d0034b12e124937f36435273e4c65cb38f4200860001781711ad7712b303c18e1651dd4142f23775c34bf4b75bb5b55b30a03463113c776937e09f27129624c2fb03c1a810c3c375e1ae78747316b1ad03d12738709e0771792473003255bc4b934d2a40d03423ac1110fb2c60055bb4b75b54b100073d2c61ad3510030000af1d41b00092c230e1a537a23306d00a2f51781ba1cc3e709d31307074a7530000b732d3bb3b43b33ae3ad3ab03d2b30700a04843787451c21c01bf13f03c73f05f0500402cd2bb2a90db14173d1781113753630642bc1070f10e53562071ad32e08c0a411c0fb38323e3320b809d1c01db1c80a81b509508131f31e30d30c2fa2293702b03201ad0a103730508e73573429d1284651ae7332967bb17b06f7872ee1140e837d35932d31e14208a09f0b030031232423337a00272b0701a921d31214206b72e09f3423452f572072c3431f230e72a1732f53472f219f2073560e311a28325325200c3163102f40111dd17806b2461070d10fe0cc36b0563510e50db11c3ea14272070027d2a92e100147906a04070123e21d3833681170f60071fd35e34c3433bf02f18b17632631220d0a43320bb2461a800200a31241d41f41e0a04521f02ed2a43d63ff3df2411423e04b74b14bf0a00a531831214530e71a3b80e30e20df4b20003af1ac7187170084541787072793d870017707b07a07907806d45306e6fe03703a6f90050392a324623e10b15e2a12ce24513b3d206506a0580562d32c10013d03550002983e800721338f3da21106b2dc2af6e43426e047b1753d76d80064fe7521760050740730720716d110510d01700027d25f1811482100053d13cc3ca3ff40440171e20a0043cb49e71e13d1422406ad0a13a03940070f60ec0d410336835d34b36f00338f3c43b23ac3a63993dd3dc3c67ba0cf0070cd0cb0ca0c91f246a3460033aa3de4483e17866a169e
def certRightp10 : ℕ := 0xb06c45b62c3caf8b69abaaa9b00ade521bae019adda51850af89f6b06b10b29005b6cadd861b55b77ae3b68b00b62ad393f962abd8feabaaf7addac48d22b3b47b13b12b3796b96697eb1c965afb947b02ab9857af3aebad1ae3ae18d8ad4acdac2874aba0709138480a3aa8975a8e932a23850a9a96196c96785f85989b8bd3bd970a3e86347e57e965272970a23a7f85a9c98509a7873a2c8c9863a7793fa73a5f9723273188e88f79668508e389d89da135baa668e8a438488578e78e48c0005962a41a4f4138f9316a59a3245f863a501ad20ea4a9ffa469f68780088a49a98be863a29a2f03c8f507196785ea2289d48a48287338f4c7009841a268db89a94a94985f85ba1f96c9df8fe8578975d087289d20784885b32c30f97b47f85385c85b88b9898a834a9b88a08f53439f596a88a9eb8be8dd89d85955d8503278db10d8f896185b85f8508418879979a885e85f8538ff8fd8fb9a48579d79d48cd93e9ce8f48978f693f93e3558f87533ba03d8555548f78f683e8748d186396a96596b9668c59ad8413181aa9449418fc85078603d08d17193d8ff8fd8f88f699e99c8d899638698c98997d93200998024397e85a8568d803997c0a00002b337a9739779258599328bd00514113f96f96c9699679649629612af84190432d8571af48d94c94b9118469328d85d18598cd8608520a54ae9328408645838f78f485391d90817985478749906c3958578db86a91288b4be35290b8fe8fc8fa86085f85c85b8598f48c28708db2468e38e48be8d88d88558648528508d28cb1b08bb8b906a0388a38920368a58a287517a88488286c87120e86385f85c85685485184a3e03d03423941773c48323943d707069e7073453c43b83947907004543e13c67850e57003d67ca1760a50360704641ac0000f606b78b25380237a00509f23309f30f1702751ad2732b327c0702781ad0a134c17903d34b3df1ae1773df3cc3cb3ca06d2c114306d34371f2115203460027bb5c237e17730f3753431f207014317751b44706b31e4b977c3e77a37170580562c675321031727d17752977c00009f41c10b10741610d10d10b20f1ae00731300031751e51b20e06b2b30000a41083e424620b20d52151b3183e47a314341306a30e27347a71f32d17617747b1ab31159635434c00a59058817017555503c0063dd42b4471433aa5b309f3461a700035e45e3945ca5bc5b624011c38323e27b47c0041ad77120d47f31106b56354c35a27557f0d41f237036f35d35e34b3430a532671f4af4c61ac31932c30f5810703454c100054b4483e103d54f2470013604cc3511455552b337b59021d3680fb03d3434af3b24c14b934d13c37035e35d34c3ea13c4502b34b209e73448d5915832425543100074c05c50a127a0711ae34b3537531715881784b93e03df16f4923bf3b23ac3a63a039939430e0a417709d37e06d27d27b27900514223f14113f13b45744f44934500544b2453544c04b845955335334b3464b25b727d38f17314235a34c4c65cb38f49348558959727917527717316f58f48b58748347d3875c334732624014207058247f34354b0373610001b00a50033c63e13d73d606b38937b4c14b371e32017816f17517347e48448c3885c406a3771420075bd3811ac0a11ad0030a10a33760a41af0a15b231247b07b47a1b006d57e37a5b64b34c732100900741331831206f4145971ac00230e1423763811a94b945109f4b34b04c77531ad1af07045334435b03803745f44803d38e3805ca5bc4c74b91a43795bb5b55b33c242b56355532d31824110759649327258006c27c06b2752792774851762b136134206f03c7532461aa78736835d34b36f00331e3160050004473bc1ab1a91a33633513b51ae09f51720e2b217a43000a27f17900617517317116f00227c07042300103c24314000103b34224000430f54b55b00900524913f13b14113d45845003603b35b00200571f1aa37f4cd7bb34b13d45e44a03771e2412f500617b27317016f00017814214113f13d13b46431f00410900800500331f52613913a14521300713d14113f75220c10610f10b00000514424654f0033ae3ab1ae1a51a71a31a94b84b74b14bf0a00a53c83bb3b43b33ad1b10a36280003421ac1ab1a71a51a33771a94ae0a43c92b52b17bb0002b2534

def expandp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2110 then sym :: acc else
      let shift := 12 * (sym - 2110)
      let a := (certLeftp10 >>> shift) &&& 4095
      let b := (certRightp10 >>> shift) &&& 4095
      expandp10 steps a (expandp10 steps b acc)

def unpackp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp10 5 (w &&& 4095) (unpackp10 steps (w >>> 12) acc)

def certTokensp10 : List ℕ :=
  List.foldr (unpackp10 64) [] packedp10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp10 : ¬ FormulaSat formulap10 :=
  check_sound formulap10 ((List.range formulap10.length).map Nat.succ) certTokensp10 (by decide +kernel)

theorem lowerp10 : ∀ s, HasCircuitSize 4 fp10 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp10 rowsp10 rowBoundp10 unsatp10

def fp9 (x : Fin 5 → Bool) : Bool := (4276879360 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 2, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y true)) = fp10 := by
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
      permutedp9 (Fin.snoc y true) ≠ permutedp9 (Fin.snoc y' true) :=
    ⟨wordInput 2, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp9 true 4
    depp9 nonconstant rotated
  rw [eqp9_true] at reduced
  have := lowerp10 4 reduced
  omega

def fp12 (x : Fin 4 → Bool) : Bool := (59584 : ℕ).testBit (tableIndex x)

def rowsp12 : List ℕ := [0, 3, 5, 6, 9, 10, 11, 12, 13, 15]

theorem rowBoundp12 : ∀ r ∈ rowsp12, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp12] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap12 : List (List ℕ) := enc2 4 4 (rowFun 4 fp12) rowsp12

def packedp12 : List ℕ := [
  0x147483683503c8343ba8334bb1050a57140005be5b23b73aa34e0a209e1ad7230e43432258322b04d58313aa1ad0a571400b8302b54472a74ac2a94ad2ab4ae2ad4af2af4b082f1ae4bd82e0a52b270a17c21082d17b20d17a20b17900021282c,
  0x134834230f14203973346c14083f46913d46713b46683e83483503c83d2eba3500054a44603c03a34372b18424883a18124318024117f23f17e00024654b72a04414483904113f04013d03f13b03e00014283847023e837471243472245473247,
  0x10b285084f84e06d368a3917948d1774885921f45901eb82e38e84c27907074747b07184b08416e84a48117147c84917948a17748517347e82e37684818354b2eaa3846f24146d83d84784684513f04e844843a378388428415552fc835a3634c,
  0x100286886714630e0e24cd3f3832866a3da3c82ca3ba3a0094db85e0005c44c10a51ab76248927a85d48785c82e27c2782742720701777560bf85b85a8598588578561724907500424462ed85583534230e14374d206597381854853852851171,
  0x107006e16f76b35c58b1e384e87506d35585c84d87487387282e38338031a27c87107017376a2518702b04d51ac86f1121ab7624c03c586e2b270a86da40a3f865a3e82e5c43bc2ac2aa2a82a61b00a576386900f10b00e10900d10700c41228c,
  0x130e17847b77987f28c005291a4151600800687d00f87c10f01010b00e10900d10700c00087b20159537a27c75685b87a2751ce1790c185a85984987987849137982e38c38838087787116e07006d76c87635b06d34c48709f48008d00038337c,
  0x1ae888b00057e37627827627427285607178108a88b07048f78788a88937634227d17978014d20c82d14e21114f21315020b14c0008880e61ae8877145b322686da40a3f0003aa2b31b01aa0a588644978644086217a006885ae8177088880000,
  0x189b89a8998988978960368957331458942ec834835a3634c34834230f03c78772309f3b5893ae989082f38335c88e58b1e54bb105a441ad88c34e7854283c53e786488f82f39138988e5992124c913ca441ad88c35c7844cd27b1c985b30e779,
  0x189ea4f74d30f78835c78434e7858b2a4e8af8ae3430e5a4da4ca4ba4aaeaa3e83ea478a17538a04c588d88c1ad78a00589c89b89a899898897896000a3689f89e77885f89d71f44b1427294462ed03c787888835a3634c34834230f78800589c,
  0x110701b8bf8be88041e2a78bd8bc30f28ca418bb21220c00378e87f2a700529841f01b41801100031b8b70068ba87f2970052984180118b9a3a10d45e10b45b10945951c1528b831b8b78b683f0718b514106413d06245f3288b445b31683c846,
  0x110a8ca8c929130e2928c871e43410e00410902610b0318c51070204272bc42b2ce4252b3888a413268c72128c600410901210b0318c541929842b2ce4252b300487f78e8baaeb8b60008c48c38b731b78f15e5222a88c28c18c086088510d01e,
  0x1aeb8d98d88d78d685e8d58d41aa88778a8d3a558ada54a4baeca48a52a511a712287b8cf8ce88c4c57932b242402010686945d10945820a82d16220d161a508b832021010a0038cd2bb8cc1088cb0204252b286010d46052a1685281638b88c7,
  0x18e40388e383f0718b514106413d06245f3288b445b31600035a35635489f8e2006a58000a571708df29741801110686945e51c15286010945910b45b8b83148ca8de0118b941929710945910d45e51c1528dd8dc8cd8c98be8bf8bc8bda568da,
  0x124146a45d06a8358e424403c03913f79c05c4583118ef8ee13d0698ed8ec00035935489f03d79b05e4583118558353543208eb4f28ea89c8998e8898a5a8b835d8e41448e910903779846f24483746da598e68e583d03d3248368a245c06b835,
  0x12c58fd85ea5e8fc42802ba418e488d1ab1788e088c10979e00685116f08d84f48134b8fb8fa8f98f88f78f6a5d79c8b58f58b48f483c84903d79b037798aed8f38b838a37c8f23543248f18e017014210906b14079d321561a5b83683d24346b,
  0x18e906b0391717a00b290d84f8508498fb90c8638f935430d8f345a06445805d00084c8f18e006b03914179f30d03879745805d14079d8eb90b90a8dfa62a61aee13a3292d48db8da9038d786e9028d89018ab9008ff8a88fea538a3a3da5f005,
  0x134b8fb8fa8f98f88f78f6a5d79c8b58f503d79b8b48f490b90a8df1717a014179f17b91591491388984c37c8e48f18e014206b0397a131755e1a424479c8ef03d31a84591245b3168429113491d483e91058534b8f390f90e00038a37c8e427d,
  0x18cd8b921191850710d51d13a9177a283e8e8899a508de8f38e68968b88e48c731831488d1ac8e91080a409e06b8ca0377a31589165212a08dc41c0168cd8b98c9a5010d51e10b5088b88c731824620c1421088ca13d7a208d16e00685184f481,
  0x1a4da67a4c8ffa4baf1af0a52aefa4188d0a406b0a17a5069a5d06345a31a91191090f90d85090c8ed35479b8ec03c9197a38e30397a1849a5ca638b884c37c8e48c731831488d1ac1788e01080a409e06b8ca1427a41589165212a08dc41c016,
  0x114306da6ca6b8ec45330900084032514492331a45b06591191090f90d85090c35479a8551427a410979e1770be325125a568daa6a8d68d78d58d88d985e3190f91aa88712792292107137e920a6991d91c09f3d04c5793a688d31a70f6902a55,
  0x10087a88b88c331b00292f01da6d92c41f2af92b0008bb10e10892a00892920d45b10a8cb0208c54252b321116320b9282b4927aeb8b83201080020087a886901e10701b41e2a786088588030f28c1090358be42c2d48bca413298bb212926005,
  0x18fa00048188d1ad9303497ad83f04e91284184234d1dd3491d483c58935458534b89e48409b48009283485b923922a62a75b1ea69a72a718d493a939902a70a6f9349338fea6ea65864a5caef93293100031931588d14013c9301ab7ac7a9860,
  0x17ac48409b3182a25201589162111635292b448009295020d45992783c94f89e8c194e94d83492f926923a6a94caf6a7ca62a75b1ea69a7294893baf5945a70a79af4a52a5caefaf314013c9303207ae3fe3b03a586494282f37c34b88e4b40f0,
  0x1a86a85a7b938a84a78a83afaaefaf314093013c7b095110f1ad111af936648c0ad85ba81920a80a7f91e93c94893baf5945a70a79af8af788e90c000321a769303557af23d9343803544b80fb5881dd34c2fb45004e8ef9128423497ad1ac951,
  0x1920a80a7f91ea85948af5938a8aafba89af788e8fa000349a769303157b24fe21082d4fa20d45992794fa6a8c194e8b831b24624314213d0021097b146b24283746a8ef8b524719f8f58b48f43557af3207aea8883da8794aa7ca62a75b1e91f,
  0x18b91097b110d51e3157b210b50824200924719f8f5926aeb8f48f894caf683c955a8c85b03732e03d309922a62920b1ea86a85a7b938a84a78a83a5f8368a29544520548f6a633557afaf313d9303217b334ba8b9321aa8877ad48009285ba81,
  0x1a907a5a78a8dafca5fa5ca63a8e95a95111a1ad11c4c39599589570b695692794f8cc94e92f3217b38fb926a6a8f994caf683c85b03732e03d309922a62920b1ea86a85948af5938a8aafba8daf78a2a639548f7452054af393013d7b478d92a,
  0x10e2832865a52a5195aa8e30e7b695111a1ad11c4c39599589570b695692794f8cc94e92f3217af8fb8f945a06435430d45805d1407b092694ca88a8794113d7b4a6aaf6a7ca75940a73a62a6993c93da6191d1a7122a7a93a93b948a93a92a91,
  0x1a6c965964a3583883435912703d4dc34f1061ac86f0f137d3494b43aa48109131529d17696395e348ae83421ca95d9628861ab4db00877885f96110f015a96a95a94832a6ea48af7a5ca6395a30e7b6888a8e4197b795e34817877995d8861ab,
  0x138135248509a3192a696792e8c54252b83200ac48c3643882525c476310701186094917696395e3482ad2212ab2202a921f2a721e4b83b31090124197b7ae83421caa96a9595d962966a9483288691bafeaf7a5c1ab4dba6395aa8e0097b8afd,
  0x13aa0a296a006ae895d17995e4dd1ae8874dc03c72b54b72aa4f44b3421ca9628861ab45117744d24744c71e43300677830e7b686da40a3f95a0097b8865af78a2a6351796988d968afda6c965964a3583883435912703d4dc34f1061ac86f0fc,
  0x1965a6c96400035834e89f974afda6c965964a353591273422242b04d5a4f9734dc5b271434f106a943c097297197096f96e91489496d8a00a596c4db00877830e0e285f85e5179694af0a596b122936a903af4b80f60a53a14af0e00003c13b4,
  0x13ea85a8598584913799789682b200b9222a74ac2a94ad2ab4ae2ad4af2af4b083038d1290714dd977b00a9483296a8668feaff2b5447a99a3ea39a9896c97697501e10c8cb01b41e2ae10903542c2db8be4282c900032832431a10e0097c3afd,
  0x14ad2ab4ae2ad4af2af4b02b54478301ae4bd82f82e9811371a4007a7a9459440003c53b71b01ae1ac1aa9807c8b1f00297a7c33290d131b0a40058670da49939449538b82ca509498fd85b32575097948735e39514a39113f3831084cd3f34c9,
  0x10be14374d90b1769870c59863431cb98598459337149338298357f34406c98284b779968981a9ea5c06f3468f38b839138e38d84c37c37632832430e27d1091787cc2cd52e1728c286192920b45a42a0310008c420c8ca10b7cb00b2a74ac2a9,
  0x152098e98d92898c9187cb8dea568da98b8d58d6a688d73190f99028d998a8d8989a4da67a4c8ffaa18a88feaf1a65a3daa0a9f8a2aeb8f385e87b9760a11ab7cd21235d7988e303689598820a59838d9115973834950d092184659437b838491,
  0x190298a8a19009928ff89399191baea990864858aa049137982e2781ad0a107006d38c7ce00924718224518124318024117f54a72b838a8c34278098f07048f1787ccaee13a3292d491d8fc91c8c04c51241070163252c341d2a010d45f52d16c,
  0x198347b34306c9827812771d82751ce5891dc57f1ca1797805851d32791eb5911eeaa78af3430e58ae8b01ac9517cd84898ba688d3939902a5598a989a4da67a4c9928ffaa18a896ab03aeaaa4a99b02aa2a5c8f397587b97699376c84886e939,
  0x1aee13c35d7988e392159437b4910be3292d48fc1088cb01641d2a03252c310d45f52d16c52098e98d92898c9187cb8dea563270c83230b68da30f089aeb94938c7ce8e58468e28388eb3210ad31509231909b17679587a986493382994984879,
  0x18c18d59a39a29a18541729a009295000497a2a5a6aa5898641d01794d8b848c4803c23182b31ab85699f0021097d13565881dd38199e99d0fb34c2fb45004e8ef845aad8428b4b20aaaaa9af4891b04a5c0a19989978a035434827daa87d07cc,
  0x17d08633491d4986861a588f3aae8789838b848c3548f19a89a737c7d303210c8cb01642b2ce8d59a39a29a185485341d2a19a69279a592a1097d1a3a986a588b848c4803c28bb2b31ab85610a99f0029a417221082d15852f2cf5212a220d459,
  0x10004c54bb4b448c3be3b4319ab110e10a99f0060021ab7d582d45f20b45d87c2111681090128b686152b2bd4192989619278ba00032231b31410e10a0060020087d49a009b87a8799399349319a4926b069a9aaaaa9aafa66a77a64a99b021ad,
  0x14807d23197d59269aa8d9ab6ab57d68e19b194237c7d3b09ab3b03b08afcb0785290baeb8f3aae9849858b88f19a89a73887d77d08ae0004b435427daa87d601c41f2af9b0008ab29af9ae9ad48e9ac9a009b87a8799399349ab8d98d4a58931,
  0x1a6fab8b0cb0baf0b0a922981a5faa2aaea3ba3a8b89b69b503c7da1d487837d9b49b30f03487d09998a3891b049938b00a59978a04c027daa87d902b9b092bab60004c54bb10e0091ab7d802b9b092b008ab29af9ae9ad48e9ac9a009117308f,
  0x195088e42802b8cc41d01794d8b83c23be3b43b03832b31ab17a9bd07006e06d0050029bc3ae9319bb9a49ba48d0aa87285385117709298699416f76b9839039029b99339b89329569508cc94d9271087a89268d7aba9b79abab57d9af97d7ab9,
  0x139cabc34457e1cb3422ed03c7daa7baaaa84ab8b0cb0baf0b0a922b0dabbaae8387539c29c19c09bf9b69b571e7dc3ae9319bb9a49ba48d0aa4849be9a009216f76b8519869ab9949839449039028929b99338649b893282f3242c595610b018,
  0x190c86e8705c59c87d9923aab9c73242c81ab4518c871e7dc936b10a78afeaa4b0fabfabbb0e9b51427ddab28d99af9b19ae9429ad37c34c90f90e1709879c637b59520035979b9a690b98498586e9c59c49a59bc927926aba9b79abab50e54af,
  0x19af9b19ae9429ad37c34c90f90e1709879c637b5952008e445c06d9a698486e9c59c49a59bc927926b06ab50e54af39cabc34457e1cb34274d87daeb9c989d2464c78551427dda7baaaa84ab8b0cb0baf0b0a922b0da98aae8889769b57de368,
  0x1480350a8b9323147df8e586e974a8c9c534f0a698f3590c19c41787509a5927979926ac2abaa7b9ab9b7aaaa84ac1ac0a89b02aebb1185e83510a10809f0711ab7e045f20e98d45d8b621146087c8baaeb8b831b10a1080080053147dfab28d9,
  0x185b32575085a8589799cc1790a6ac249939999aa7b3942899c7937a925d03ecab38668feaffafcb07b0e0711aa7e11ad56131e24683719b45c06813a91705b55c30b45830a3540ae24318713f04748c36b2451881410485502f044c2ef348093,
  0x145a3133560b748e3749039b99b89564803508cca8b93295094d1087e09279b78e5974a8c34f0a698f3590c1926aeb1787509aaab685e9791aa7e1ac20707dea7bb12ac38feaa5a89891b02b11b0e9ceb1f8db9cd82ca508850094d932d0da8fd,
  0x1ab64c61309ca1aa7e19cb07048fa7bb12ac3b03a7720d45b20b45aa6aa45961aa010f01a109017aed9678f310a9d09989cf32732131927d1797e3198557303a3818895545205413c8390482431a35502f044c2ef55e31434809313f06313b061,
  0x117275078743d9cb00039138d3258569d104f14091707013f06313b0614502f845e32545a3138e597435a0c93560b734f0a63590c149238648e37483498f34c09c9039b99b83222bd52a1684843598c293992992798b93492a9265cb3db9319aa,
  0x186e5c59c87d99998a5891b04b0eaa87e636886e90c9c58704c07d9a87aabac80f9ac79ba97894093a936a92ab3a78afe9d387291ab0a172750b0dabb8f3aae85731930e8f14907e5007b001af4dd83296c9d8b1396aaffac48d0a459d39d2aa0,
  0x145a3182a192787d9a5929a6a96110f01a42a031a71938ac9aa9aafaa5afe968afcb0d0032c2109017abb42902c9678f39ceaae88885727d0087e80b29db9a6852851994984a689b99c59b89c40003be3bc323321ab117299f1ab7e71ef870985,
  0x1abb8628858fd3257e90a19989cf9b67ea7e6a8797899a8a10717e1ac813aaaaaa9aafaff96891ab0fabfabb8f33292dc0087e842c0369ce993abd3257e97e6a8799a8a1ac87e71739c67e53222bd9789d11797e352a1683262ce8c220d45b20b,
  0x1863aca8889dd1437ec87f2df00586708289d46533f8551427ea360147ac81249364cc3ebab3866af4a64a99b0482ca3b8858fd3257e943003b10a9d09989cf9dc005a6ca6b8ec45330903c7e606c9827e1968aabac8124ab4ab3af4a64b0fabf,
  0x123f17e83686288588000030e54b7ee06b8478eda6b8ec453309aab4c49e29e195c39d4ae0e53422eda4f7eca6eacba3eabbaca9dd9e0b1f00286886708246533f3601474cc3eba9039d4ae0e534274d82c87daeb9c92464c789d866acba3e855,
  0x19e475627948827548627348517684a0c649338298b5cb3db4c613235a32817158417909d07135916f09645e07187a87938199e99d0fb34c2fb03891931c8a1936a668a4864b078a2acc45d06a45004e9dc9dd99f9e3182a3818124318024117f,
  0x1a89942b158349efaed37c34c9e3acc90eacf9ed99f9ec37038b9eb9ea11c35679683c8b289e8b09a399baab9e99a2b099e89a1aa6b0b3883674920c648e0b48648df9e7981a5fb14acc9dd9e69e599f1707f1756279488275486273485acd070,
  0x1ad1ad0ac0a83b0d83413d567aed9799ccacc4900ba48709facf2729ed13e09f9f137b5951fe87587494085c9f09d3acd38d38332427827427206d1737f41fe59437b27a4cd9cb0707f082e38d32406d1777f3005845912842b208aeb099b1a78,
  0x11f459337138b9eb9ea11c8f98f79f38448418afac79ba9f28734849be7f11777f3a88ad291d99a93aaaaad1ad0aa5a77b15b149f1acc9e39ecacf3249ed99f2727f6005aad8b48b0af93678df83c9e497889e07137e06b35bad291d99a93aaaa,
  0x11c89549f38448418afac79ba9f24849be7f19e483c9d189e93b99b91daab938b12af43247f69f19ec864b16b14a3a2731c49e3acc9c957e3459dc51796947a27b2471ad99f3777f948a27200a27548b27748c27948d27b48e85cacd9f47f4279,
  0x19e49d19f13247f6b1993b8a191d99a945938936ad1b03b189ecb17ad4b21acc9e39dc87b9f79f606d09f7fb16020a0088cd8c98bf8be8de8bd8bca562139f59bf8c43253228b73207fa3335651ba3292dc42c036a6d10902b92c92b00877830e,
  0x135430e5901ed55c19f3207fa3151d28da30f1c987857f344a8b3777f93231f659337138b9eb9ea11c8f94b40f08f83271b4a381b29558f78f69f38448415633298435552fc8b28af9a39d99f99a29bb8759a19ba9f287387485487247b9f87f1,
  0x1a459e49f4b0db149799cc9e0aca48709fad61ad09e07016f7ff00a85c277483275482acd27a8711757fd08e98390d9e407184b34390287a98487986e93998a9009928ff8930a09fb7fb8a5a65acbad5b07aca9f79f69fa3c09e84c0111388368,
  0x113a88c3288021755302d58dd8dc8cd8c98bf8be8bd8bca569fc2139c19c09bf8c43258c7329801036a6d10902b92c92b42d2dc0009fd10e9fc5838ef89b89a89734e72389038335b8e584e8e206d367aa786e8b0a4dad7833aeca468df13d567,
  0x1171584b1ab079f99dc83584c35a9fd27b2441769e506b03c03713f80304e4512fa55418e2428371b78ef2471ba89c56432f89899ba0488f391389599210ad88b2a4e8afa4da4c8fea4aa49b1523fa03a02a01a008949ff9fe8a027b2441ad140,
  0x1897556302ad88b2ad9a4e86e8ad989901a54900aa6a53864b16b14acc9f985727ba079e588c34f80486f4b1b00a0683296c0a495c3dd5caa053815962083268019d73231f68903211ed91038335b90a4920c648e0b44870a28df9e796a8a7aff,
  0x15be72334f8048e5adcadb8b28af8acada8ad8aa833aa6a53b08a45b16b21aeb9e0aca9f9ad6325a079e509e06b27b8051f63228019103211ed90a3272085973814920c648e0b48df9e7909907aee13c35d32e954a5d80332880289b24519689a,
  0x13298c320c0033228072c242902c0027a81090179678b88c300810b80629894d9271087a8003a0f1e393d9fca0e3281ba32119f8f08f5843a0da0c5552faa0ba0a45004ca098ea89c56432f89899ba0488f3913889efa084950cd9db93f93c93a,
  0x18b28acada8ad8338feaf18a3a4584eb1ca39b21b1b16f7ffad63252789f68e009e07080946010c8cb02521098d1654262b952a2ba3228078bf8de8bd10b8060027a89fca508b83298c33141088081608cd20a0082119188069fc8bfa508bd8b8,
  0x1000376871a5707180a2d40028682988fc94d1088089fca3a9c93281ba56432fa0e32119f8f08f5a0da0ca0b8e7a0aa098e68ea8a189c99189899099b38d377a045951fc88f27600a3913889efa0827547d4950cd17084a7fd27b8058e5adcadb,
  0x1af1ae99e7b1cae0acea37adfacaad6324871a079e506b17080f09f16e00690993f907a8593a9389350003c53b72b3a5706b09f80e45c916a6d10902b92c21116d20d16b20b16a4292c552d2c6a509278858fd00000800232480c006884a4288b,
  0x198280ab03b18acbb17ad4a8c249a00894a1143cb1b06f346acf3762789f68e08101a424400955f3159558f79f389a89734e72389038335b899a598e3a5a8a199199038d3775951fe27a85d4832754824870a2ad8a4e8b2a544c7a109fb80e8fe,
  0x13563541448e913e037a121fe27a85d1fc91f91d91c4c512635931d561a5b8435552fa45004c8f5a0da0ca0ba0aa098ea89c89899ba0488f3913889ef4950cd8afa0827547d17080f8aa32580916f7ff8e5adcadb8b2a54aa14c7a109fb80e06a,
  0x18998e7a0ba5a8e53191db03930d5893548a18b1adb93998b9918acada9929890a09fb3d18609909f9af1b0838d3768759f2a4584e873874b1c84db218549f0872b1ba0aa09ad62789f617307013b8131a455f3158f79f38b545930c55c19d000,
  0x1810af1b08a45b1ca8c249a00894a1143cb1b06f346acf871a073768157d410b01841d2a19279fc9260009fd32231831421210e00631b8140179b041c2a500878f32720831a76a93a5be72334f30159738132119fa0c453053a0e324a5ba12a0d,
  0x172334f30289038376a55719731b8143231a63191db55f315a0e5893548f7a0b8f68ae328802939992324a5b95513ca14813a129f28e78998e6896ad88a1a4e8b2991a54aa18ad833aeb09f3d19f999087538d37687484ea138739f087247b9f8,
  0x128991d5d03ec9379999d6abc8153c8a25a24972971a23a17a22a21a15a20a1fa1ea1d9978a0871a07817007b001af4dd83296c9d8b13ac49d39d28538591a7a1c972a1ba1aa19a18a17a16a1596e43d85a8589cb00039538d87117a9e6071816,
  0x19ccac293a91d9359370003c13b72b3a5707109f819b1f32d0da49939939428900280c5d03ec325750979ac2a7b937ac39d6abc84b08882c86687daeb9f927a4cd0094d991bae9b160707f088882e0a41778180bc91e17280e06a9828169fa394,
  0x1978b0906b80ea9081baf8a459e49f4b0d07181ab149dfacc9dc9dd17281c81727974784898ba6898a989a67893aeca3d9e4aa007181a863aca9dd1720a181b006884a4288b98a8930a09fb81917781891bae9b1682e1720a407181a0bd9e7858,
  0x181d000a2711c9af3567968b25c69583719a38b05921f49a29a1b208548349e0af93685901eb2788179789e406b376940a7ba8aa6fac1af1a8327347eaa0aa2a5c9f09d39de17281c000a2681d56716e7f19f3aad8b48b0af93678df9ec9e3b20,
  0x17faa06afa8da8628d58d68d98d88d785ea2891a8d3a550a53a18ad989ae28ab9008ffa4b89396a8a7aa5aeab1aa51ae1a414904852b30700a181f747278817ad99e4a1386e98a989a67893833aec865a4527347e981a3c9de9df47b9f881c09f,
  0x1a2ca2ba2aa2995c81f87487327347e96a91ba97b1aade84d88e9f08729d2ae18cf09e0701738200458ea44d2f113d468550186240009a12a598998e68968e583d8e384635826683891c8e28eb4c512434322535b27235725c349230355251325,
  0x11c727885d1c62751c52731c496284e06d3794907503242c827b44e38d1298c871e4487524bc83096088697796bae3a3f96a91ba97b1aadea3988eae18cf1720700a582134506c87634157f1c727800a27b44e71e4487524bc8308861ae951a2d,
  0x1a5a8e335826691c4c51243257faad88da83d84635725c8d635b2728d88d53492308388eb3432258d99018ac9898a88ad3552519008ffa06afa8628d785ea288d3a55893ada91a8330a582117382096a8a7aa5aeab1aa51ae187b8cf07009e822,
  0x19a59239bc54b7ee34e24535826635c27c06c87680e87da06afa8a69389e485c9279fc926a3ba3ab0685e9a991a93a0a53bd945a93a79aafa66b18ae5a45ae4a3909e82288eae18888cf0701728232f1a0955018613a917468240009a12899a59,
  0x191d0a53bdb129f048d0aa87248108f8a79f4a3909e822172823aafaffa99a3eae60000702b382400995524356f9f327600aa0827547d24719f8f5aad27b1ed2791eb90d8488f48b498598498a5b322435525186e83c34372b9c589e8389c4a8c,
  0x13422ec6273f771e44803a4363763461af45575244906e43ca2762b40b62140661f40061d3fa61b3f9000a2e10d1a8007a55adaa270003bc3b01b01ae1aa1a60a182501810a7d241d2a13190f9ac79279ba9fc926978aebb0606b37685e9a991a,
  0x181a0a54dda46070824b1dae70001af828a33a2ca2ba2aa299fb7c80a182596aa78b18ae5a45ae7a270001aa1ae827a33a2ca2ba2aa299fb7c80a18258d07bb44296a0a33a03c4a24a32a31a1ba30a2f9703f46233f530e2926253f61ab4518c8,
  0x1003b13ac4486a349f881a0a5829a46070824b1dae700082b7bf8321aa8271af828a3dae70000a5829003b13ac4486a349f8
]

def certLeftp12 : ℕ := 0xb11b05b01af2aa3adeacaad5aaca65aa0a5faa0a5cac5ab4a5cab3aa3abda39aa6a7ea45ab4a48a9eab0aaba3caa5a5fa9ba95a97a97a6ba45a78a5ca82a7ea5fa7da7aa77a76a61a53a64a5ea60a5ca53a3aa48a45a42a2ea278d082f86b9019dc83d9e085c9e08b18ae8a99038e28ab8319f48499818a19448fe9ee86382e9de8919de9379da9bb9d69669d49999ca8fe8a584d9939769c383e8d49459788d09ab9b294496a8d68569aa8fe9758b599b99a9369999958b18a78a696898186389382f83686397f97d97b86d8918f386586c86a95f93693594595c8d095b8928349339378a389e92393d93b93586495290993f90789294992293a94694491b8a494392094093e93c91d93793589292d8ed92485f91e86e90091b8a391a8f390890690484988e83f8a28f08e68e78528e08c68d18ab8a586488e8608b38b08ac8aa8a88a68a486588e86586488d88388187e86b83282f86486386185f84d83a83e84083b47b1a93bd3b63b13ab8261a91a51a34ae0a400781e09f3c43c00a31792b217b06f7870a53c03b53ab1b10a36282b27bb13b3478127870a031a18a18630c2f105a0455841764bc38e3e714378724914503d75332580009f7fc44e1722781ad0077f80055a27f50bc5a10001787f25c74c23c025300617616e7f07ef4ba09e7ed7c04531ad7eb0061ab3ae0033b639e3633470a10867e40a10007e22e10a037e36344c4c07c84903c010f37621310f00700017209f7db23d3553c911a7d81420705b94b41ad3a57a93c925e37017010313a7c810a03c0ad7a87d23db27438217706d5bd4b805d13c1050030a575306d1ad3707cf3b03d52684da20e20b2112742273dd35b17308e36836734c0717ca09f03c03b03a0392df0090a100200727d7c47c103d3b63ab6287bb7877537c07bf7bd0007b901822730431f1793414313d83bd0713400a106b7b55c638a48e2bc4680775c43881ab2982af01c0120a30d00be44d1371020ff3e23b51a62321e53630a209f35c35b27e24723d3e33d13d03b63ae3a50ee0f906b7ab00402d02a2ca7a945c5290007a70550547a648f2000bc3773762683d541c4b203710b13d0087871457530451f836f0b208e7951ef1ef3660cd2123883895cc4c925e2323cb3c23a74282c80351f81d43162f206204619d30e45035917800900506b06832479a0051401ac1aa31d0013247977960ab1727957940081600002930ee0e310f11a13012410d0ea0e94462b31ae79202610700379143032079002332632000845800416c02c2c32c231b78d00471e00878c05a30d14313211c1110fb0f03dc3ca3c13af3a639d4234174114043fe4391260001427894d807705605306a32e30131c03903b39e40a44524727e45627d06b34775300077f1ad77a43008708608508429200300077800477609835534d35906b00a48047f0982721101af2530e10e00df0de10d00532d42d3f842f4494484354344334512774410060bd0bb0ba3251787280c50060a80b436636f00243f38847b1754407460052ed04604c18e2f22fb34f13f43a7320012e624514172924143b7527280033a15b24b144a78620f707
def certRightp12 : ℕ := 0xa8c83ca9da74891ad3adda9983ca7ead5ad3864aceac6a8aa9fab8a99abeaa0ab3aa5ab7945a77aa09abaacaa3aa6aa3a9ca9aa6ea7e005a8fa798364c1a78a5294ba7ba78000a73a66a65a5f3908638a7861a49a46a4382f88e8659f486d8aca278498a282f9fa8e28b08ab98b8e59009dc86485c9f499b93793527d8349dc9e08659df9361ac9d99d78909d59359cb94491b82f8f39755b28639aa93a9449688d41aa9369997d42b38d496a99399c89e8a19459449968b28fe91b91a86484d8a998186384900497e97c96b8d08638a486d86b96093794493809e91a8cf8a683d90294589283c83491e93c93789295392294093e8a594a85b91d9479358fe89288d92194193f93d93b93893691b92e8ee92586191f9039018a78a486588e90990790582f8f313c83e1ac8968e88e18568db8d28ac8a68d082f8614478b18ad8ab8a98a78a58a38a289289100088488241386c86a86486582f86286084924683635d83c0a100741c4114043fe7877bf0e10df0de3a11aa1ad1ad42d4283f842f7f844a44043f4497bd40a4043f844644542f7ca0050712454393dc7a731524155d55145844c13f1ad2b02744c873272844943b4397ed32900900306d71f08600027243517913c14116f4911417eb1ad17125e3c94c15c417417817217713f3d03b503d0a575300027d1707c84b90a409f0a138337648647b0717e27c410a00517149148771f3c01ac0bc5c54c02274484354344330981781095bc3805c74c200927d10a2323a57c84b51084c35c638a0b231a3281aa14206d1773203184c75ca38e00609f23d3ae14135c34e09e7cf7c014203c48f0a15bd4c45c903d15800879238f3775cb79679517159148d4810022b21a610d10b10910743100017306c1ae0000a503972841c40a3f842f44a4391ad1ab1a777f06b41c5b245345d00657e71f4c54bb48f47a00327d0a43c925e36f3222414613c025300731400941e41831a32832471f1a51a91a34c84ba1ae5b834e07117516f58a4863903823815cc5c84c45be5bd5b94b44b809f10810a10d10742900920f16000400313f13d03d17935817359449038c5c83c01af00179100520e44044943a13b35759348e48017059035559117135c49459827e3e738b37d5c75c55b93c400742d59258435634845a44c24555d75335d27d24613e14113b45d14313a14224724356003635914103917517648c20d20c20b00200931530f3213233273241a91a51a31b100027d52942600400821100632200510d71e32521020b10820f10b52c42832510710600031420d13b45972935b35735534d3494c74c34c14b94b54af3c33bf3bd3b53b103b35845314403700913d14113b13f46045245c00143a5b33b60a35bf5cd7872b30a147a44945051700737671f17517317116f00700077630f10c41317348558537c00227a2772754842783540073891a91a71a51a30040002e13c83ab62878775321310f00771f00a27f17617517116f00017a03c49217216f17548d48f06a06f38a34700617b27314003d13d13b24344d45135900514523f0380370090054470092490001430a04ae0002b17bb000008534

def expandp12 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2092 then sym :: acc else
      let shift := 12 * (sym - 2092)
      let a := (certLeftp12 >>> shift) &&& 4095
      let b := (certRightp12 >>> shift) &&& 4095
      expandp12 steps a (expandp12 steps b acc)

def unpackp12 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp12 4 (w &&& 4095) (unpackp12 steps (w >>> 12) acc)

def certTokensp12 : List ℕ :=
  List.foldr (unpackp12 64) [] packedp12

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp12 : ¬ FormulaSat formulap12 :=
  check_sound formulap12 ((List.range formulap12.length).map Nat.succ) certTokensp12 (by decide +kernel)

theorem lowerp12 : ∀ s, HasCircuitSize 4 fp12 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp12 rowsp12 rowBoundp12 unsatp12

def fp11 (x : Fin 5 → Bool) : Bool := (4276940800 : ℕ).testBit (tableIndex x)

def permp11 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp11 (x : Fin 5 → Bool) : Bool := fp11 (x ∘ permp11)

theorem depp11 : ∃ x : Fin 5 → Bool,
    permutedp11 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp11 x :=
  ⟨wordInput 8, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp11_false : (fun y : Fin 4 → Bool => permutedp11 (Fin.snoc y false)) = fp12 := by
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
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp11 false 4
    depp11 nonconstant rotated
  rw [eqp11_false] at reduced
  have := lowerp12 4 reduced
  omega

def fp8 (x : Fin 6 → Bool) : Bool := (18441940088096030720 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]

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
    · exact ⟨wordInput 18, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 12, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp11 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282305834991460801789827223885185024 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 28, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 28, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [12, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107883__k10

theorem PEqualNP.Outside.V_meta_107883__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305834991460801789827223885185024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282305834991460801789827223885185024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107883__k10.upper, PEqualNP.Outside.V_meta_107883__k10.lowerp1⟩
