import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108056__k10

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

def fp3 (x : Fin 5 → Bool) : Bool := (4034969600 : ℕ).testBit (tableIndex x)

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

def fp6 (x : Fin 4 → Bool) : Bool := (63648 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 3, 5, 6, 9, 10, 11, 12, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 3 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
  0x1736955c3a28bdf7b9ff0e2bdb8bf1762d33001b165e4bc778af057a8c87f0fd1f83ec658ca1920cc1b21ede101833c058cd01432c04b223140012d1963286486900987802101ab53febd500af6bc07f0fd1f83ec1b09cc3b,
  0x108d8c4ea3550700014b28dbee4062100d1a5784060cf016334050cb012002fb5f505232c0e8cd046ce0dcb35352cdcd90d158e00800009878014d5a6d13c9bc53a7015f7d2f99398764d44e1331244c43f92f0fce7130643,
  0x1bfa1c47f86f1fa1b9b9a1fc6310c80c425563114b88e74a9d5c8a3f076c514607bc0780b00de7c697f319dad57800036dfe00e7356d9cb5b47256c9c75b07156b904bfa0e47f8371fa0d9aa1d4c657e946df906b10cf4b5e,
  0x1332324cb8c832a31cc98c67d462305de4bc400cc18096278292d079be791301de7c597fb00323c0aa3436dac88cb5ce200738eb60e4ad9396b68e6adbbf96b55b57b5700001d60400e7356d9cb5b47256c9c75b07156b904,
  0x1627792f10033078292d079be791301dfebcf79b1a5ad5540e4ed28d88ec8f02e0d00b79b225df56180ef72bfc189da5da774b46249baba00ca92bd2b6b5911aff4bd4f12dd434c15092e5404b54f72cd3d0000daa3623806,
  0x10f29e060ba44da19b08228bc782af9e44bcd77d583eb89583591e055baaf89c06ac1e328cd006332324cb8c832a31cc98c6000fae252d3c1c3fd670fd59b812fddfabf271624806332324cb8c832a31cc98c67d462305809,
  0x18aa8ca3243d0d18492ddee73a2be19921bd98b4e633f32eb0ccaac2326b05389b93fabbcfdaee3eebb0fcaedbcb81305339052d681f637c223fefb808beb1301a0d0bea0cc668321960c5a09d30100000298800660ef125a,
  0x141f09c828fd07ad6cf06314170cc90e04000a8d4ba924e0990830febee7362780632e398cc8d332a3a8c98e98006e9fa19680470ef227015e99045a72171829ce25b7208ddcf264c2eb556493700785b0a9e006a82f0a613,
  0x15da9b44f2992a8a84b3614be516d224634ad155195ef1a2b1ef6e16bdc6600363ac73916f25e3bcb81305637402650c913720d7df0d1968a2171b4a0420586426b613e40015029820c4107f0fc06f140f5b5f08f83b0c36a,
  0x14277e952aa34e00e81ac52bfa11f0c35e3ccda905034c2b1407eb3e39b13d4b14a8b08f07fc4c72222d389b96720a46700319a08d9b9b24ca65b09c6487a9bc53b9b4aa32c0eb35352ff8713f51a67f5779fb5dc7dd761f9,
  0x10015e86700832715d6b1ca00e7256a9c75a871624e0ec098cafd1cc1fc3f01d1008aa0f47e4501fe0f9ad9e0000a814c29220c4101bc532430c9059cc00e72d6b1c95aa71d6a1c589383b0c0ff0d03f433e32c08da90536c,
  0x1c2c9c62c63ec5f7a71ee3cbc780319e0ac098371d83ac35164c732801c32af0ac519ab01f80cc329144c9c5719e0a4cb8e66706e6001bac3b7c2f7e16c8d80716de3bcb82b1be1120d7df0d2718b0b130e0cd57e32d5f5e3,
  0x14c063d9400fc098370bad55a4b2964ac4c22418355f700b879630d0beab0ccb45119a0b46582c32a3a8c98e967470a011c34e42e1cf2698ce5dd52c52c2719130034c2b14d4c9548b6911509668c695b0a455464e7457def,
  0x1592804831042000d433c5b009860818471fe1a07e8676d4829af1e66d884c1a6158a6a84b34634a8e6853a6e366cd811a992a916d2139212a998d0b2e03385309a96294a90bbc554611912e45847119932866c208c5c6083,
  0x1c758e7229395ed796f2600c6600e2ce3fc760e8041018bd784100cf03432c07335354cbcd0b2931f78d3689e4ce2570ee0ac86001682ca5884dc66005c3e11f070ff0d03f433b5e3ccdb109a96294a90bbc5847119932e17,
  0x1bed8eefc80533317c039cb22589712623c45885361abbda660031938ae33c0d1971ae6546b32f342fdcd126712ae4d2145a2a8a60f963141584e3225cbf8725691c75a27156836b0c4d8026e20c3f87b058073137d307e40,
  0x1c698cf02621c764007f0670749b63033f19c00c6580e65263f0eb8d461150a12923c0d681f0fe8aa3f4296256ce7ef12623c45885361ab1a2b1ef6e318b6024c5620be987f07e1ec818eb1ce45272bdaf2de3c018cf0263f,
  0x1c43899361aa06b16d9a462c4187f0f5ebbc77ff02646c5d8f71e641c7f8eefc80519d18c1061c196074000d219c3319a46200d790cbac332ab080057a330648040cf8c21487e4556ce7ef12e24c4789b110358b786ef5601,
  0x11fa0d9aa1db0751900498abf77d2fb5fa70ca3308c658c264d609998be33a31e0b20317801c5900e626fa60fc8179c9caf6c698ff1d8080751900732931e32801e1d1a2d55c6a30c4b150a162452478311b5a07d8887f460,
  0x15ea8057b6372731a71389c2662489887f25e1fb21868c2519c9bc65c1f9031d5eac8b79b1a2005ff909461388d02289a0052662b4988b525e2d1c823773896dcf264c2eb556493a2704d833c67074412fe8392020e07f837,
  0x10011b0021050e640c389010e03fc378fd0dcdcd1203a8c8024c52aa3009e060df48d89b9d226d26d19c336104531389ce0f400bfd46468c044e634e46c038f2f3641c1b7dafd46a01080d5a9f75e27e5791fb5e67f57a1ff,
  0x71389c2662489887f25e1fb21868c2519ef35df56191968e2bc558a71460c4ed2ed3ba5a3132f53c1375740195228c3b44e55e57a56c0e1555ac8d58365ba86982a125ca8096a9ee59a7a
]

def certLeftp6 : ℕ := 0x18eb16e35c617eafde02c1b86ef45e5c237b2f5601bc182303600bff7eefc5f0bd77a6f3de5596b2162abf26a0048a1fc2ba92c4f0028b91684180353a00c808625af1381b9422dc19c9b869896012244be000ae83c0770ec1d400445458a8541ab755b11081aaf55d6b01d0350710fc6787a00a93121a310048ac6ea97526a3944a7e4f2ad151aa9550a9c68dde
def certRightp6 : ℕ := 0x17bb1c636be5837005eec157bb00de7bf586ef5de9c1b82703de5bf77f01b5f1bd97aaf45e651ca2541a7e00a0d8e6c2f53f185cc0660d2335308d05ac0200210100019c00a935440090080270e40836a790095ec9a9332624be1f90570cb71645df0724e4021cf20e00080001074c8c01a5b26ce65c9b8d0d01adfe2d45a6b4565ac557e4ee5f19b1a601c01800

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

def fp7 (x : Fin 4 → Bool) : Bool := (64160 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x119e02c6680a196024005e751c710039c751e725485e5bc8730e51057f6a36f31c951871d459c55157941d9a86aa0d2f228c39978c042034d87fd5620155b788fe1fa3f07d8365e11ae660031971ac6546a9931a8000cd5e0,
  0x12621a897869c977c2f7dad4c240c210ff080001afb54592af89d1360701b60183720d7b81a1010663fc190fd062000825ed2bd7b001959c94fa8045ea8029f8cc00632e9f4caa7c3269eef4800af4022f400d1a400c6880c,
  0x10d32dd20cc147f2e51dcb546d2cd1a8002704d9c3c055567f1f91fb5547e5549f7551788365f90c840002105524730038fd0c472c6e1c91b671c6d1c51b2dccf1c1c34d7e1558afbef7dafadf4be64e002df226a1b09986b,
  0x12704d89a1320cf0204cb9b433934fdb910fc001692c90d81aafe88fbf993103b9210c00168aca0d81aafd2329748c52d15f97a8cef528c34f2fd1a57a4da0e130abe3df6b13706a4cf7793593a00a4d4361330d64c43512f,
  0x1c12cbcbbe080009b9332603340160581e19800c6582719e07d9d18f6685f4002734da348680038140149887325e1cb03e4d8117e6fd5fd0db00f03605cea4ed35e4e6bed501c1368122809800525e27dcf21f000b5d6493a,
  0x1112e4d03a72146e791246729aa94ebe1306e6b5499218aa7d81d9a84de26d3087751a461cda19c0f13cf6e72c0194f290d1c2384307e0ec1b831b635b6a8807058080d3030b4808800340018d3c1496c0397a19e0686680f,
  0x14417f30f64c818dc83161dbf38589b4096aa0c70365aca993f2ce58bd19cf0cb6d0b6d781fb5a071860046170da96cace1400a6713c8adbdf7db254095baaf89b80800d8587cc2e38d8563021273224536c0ac2801605a67,
  0x17181df2d86706e98608abd1fd7b95f90157c000e51c838c418820fc07704079c2938188e2da067242253317765c06b110cd01f827045ec007029390a373c87d3087771a7d22a1215246b41b6213ae0ecf42a429b8830fc66,
  0x132a2dc808481fe11db09bfc4716d0339211265d3d6174cc5dc049733269e19701a658057110cd01efc4b3609c1098608e1fc4f87b13661c059813c19ccbf97b2ee19cb63403380506f048d74221caa4c90c553e98032ce5c,
  0x100a1a60a0426bc6cc8162e09e3fc2736638b84c1bc12077040e58ea84c3b30ae27c5b8b31362bc079832fe62c32003151c838d8a47e0d000a19e099e86e419c1d2922097b82bb693a38a231a1873426d3718a7fc334cc006,
  0x1c4d7e7186160d305331e75cb3782f4657c3585ebde0cc5e0200293782a018cba7a3269e31119919a654658cd046ffcc53373129bc4db9b4337a0049604b61b9c39ecca7826f8e08c3986d30877c4b81f252d2594b10cd137,
  0x16bf0271893782b99729e5fcc585f0cb55c658bc040058300149887325e1cb0393b4d79360b5f9bf57f703675c9c4db18c08bf37eafe86d42b7f303672cc84ed35e4e26c19e0b4133923de170fa38e3a2130ecc4189f0edfc,
  0x114796c348354e506c75a65101098da62d8b080300e59cb996c348357210680083734d7defa5f5c684de06def00107204b545baaf81c00800d8db1a863206141b99e36ce722fc5f75562befa5f553e2531a633732856f7df6,
  0x17f85f804960caf8812d959c4b7f3252d75a24dc690d000619e0ea7a32c018c9a78c4432c13b3a31e9ca0d99917c6545e0cd028fd0b632c2d789dc841abd197712e5b06a0200186983841e1a1d854853633224c0b9672e39f,
  0x123118d0d45b41113cf6e1dc7978433c1dc778eb1ce3826d05f1b41d1ba96cace17c280160c663ce594f2fe58bd19cf0cdedc958bc0441e4ea648036373322f8ca8bc19a051fa16c6585af13e26cc033c0f99718f7c59a17d,
  0x1c32d571962f8400b5a09a019800c6882019e054658134f02b19a98565a5cdd2228c417f313e26c987b1c306e0dab292d160c94b7568ac957c3483500926f07c2b902c5c1207f8476d2745b09bf06d8860e03b3518a311a8d,
  0x1c7a0ec82c2316a6680319916865c5999516464c588007d708965e34bdf7ff18e4e0764da109c86cc140816350c6dccf1a9f128aac57b9942b7db198fd07ed7e04df8bef7d2fae34bdf8c49bc1f01107b31e66ca797f3161b,
  0x189c461461a8cd185af690584799f32e64c778eb1ce38be597ef0673c4b8f7200674f0671b99e8bd987c01c1dc3d930f6c4e230a30d435506a96e00e68bd185b33e5ac079931de3ac738e32cc08c7d84307e0ec1a9bdf5c22,
  0x1464e1e02a5a2bf2f5199374e37a9461a72729cebd26d070986d626639c01ce58dc39236ce38da38a3665ba419828fe5ca3b96a8da59a35000733208636e67a07f5ee0a187db39cdc663f41fb5f37787b0ae2dc598af261ed,
  0x138aa1f25e58ce7907348003984dc338372030a0e536709d0bc7b9c800e72c751c71d1098dc1c550a3f8026331fa0fef2df0c897914fa972084081bb5e84e69afc5f7001071aa03a07190e0bddf4ce1b4f860657f90918cbb,
  0x1852308cb0063269d71b8cf034fdcbc32f2ee3341199919a65465a67112cdcc4bff314e4d0326f13716899a9837ee6d0c360091188a2e1dbd978401c1dc6c34586ded54074b339055230c07fdf3ce5992f3676392a24e3a88,
  0x1c977c32c673c839a4e6e46c658a7229f47181de2a1214c0595491ad650039ad038c6e33d7a8cd5c03f31a8406bd09c80c28bd800e0ee15c5b87736de8c598ff15e06cb599b27de3ced90f2fe58c839cf366690018a41b867,
  0x10d30b07fde63923c2189d08526f8e3a8638aa15b40556c011ef2de4540a60e603a06a3fe15a841f98b9439c400e71c7e9c91e10a4e00ff0aada4e89cb1ff0c4e9628c4718d0d45b41193614e1dcdb99f30e54cc978f3b643,
  0x1c979632be1ac839a7366450018a48042d1469ccc7b9e448cec13c6729aa94ebe3719ebd466ae06da16c7e6358578a311de8bc77c231a1a8b68230ee6dc298fc02c14c0d96b3ae76c2790ef8e58c839cf36645cd200314900,
  0x1c3434d920d161a725449c751071543b6709f84f03653ca59708042dc8b907201cdc8d8cb14c2e2070d0ec1c400e7247baa429b0b8e31c71d119910615c59814e58ea84c6d316e2bc3b8c336e3fc361a616606ccb9933b613,
  0x1396a46d6e484de41217000c8e9d4c9006c6e65c638cf03e6645f1951783340a3fc2fccd0bebf42d8cb0b5e20c2989dcc21200b051c8200c9a7f23093b8b24a7342973698da138eac7f782f329f38b9872a670cdf9baf2de9,
  0x197a8cdc3c05bd4a30d39394e75e9368384c36b218e4796e90660a3f9728ee5aa369668d40043384d7d41dc21c697bf29e31ca59073610586191ef24317f6735491cb5220ee10ddfc9392137e4700041618424074a48e63fb,
  0xc17bbe99c369f0c0caff212319768c92d15f
]

def certLeftp7 : ℕ := 0x19d338e6acad95327e00c778e71b5edc717cb205e1c0d80701dffbe7873025f2be18730de25c17816f8de0bd386b02602be584b01e01bff78aff5fbbcb7aed6d7b85ed561542084d2fa12c2483f6b49b80254aa9151aa60070647fc050820020b80220840494a0e3f8734821450fe7ed38a0126600c1a8912ac8a55b26d4be979381cd81d0349d800002992d699b1a601ebd80026f5ec071653ea7bd2a24f4929111f23946819e03a0d0d301a020013428c037acb4b0969372653e040e0100000096d304007fe01d335ac7f1779f93eb
def certRightp7 : ℕ := 0x18eb28e6bcaf95728601c758e2f0e44c778e712e1dc7f80ef9e01c0d84af9e01be3782f4e1cc497cef9612c3986f02e03bff7c702602c017c834066be2c8d3726d26f0801b9cd51a8d20e83b012fac000683f67e4fb9fd1941b4021382030083606639a0114b4608b08049baa14c8e42bd80053233800a6c5551b1005ad1a601ebd8001fa1b54f0020680e60026d4c097d2f27139a97c65b2971a1ad6b2d35a0b2d642c557e0089ab980044cc9c83606ae954603b5b92faef90770c011aa8047fe018cd8d1646728e78002060009cc08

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

def fp5 (x : Fin 5 → Bool) : Bool := (4291349504 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp5 s depp5 nonconstant rotated
  cases b
  · rw [eqp5_false] at reduced
    have := lowerp6 k reduced
    omega
  · rw [eqp5_true] at reduced
    have := lowerp7 k reduced
    omega

def fp2 (x : Fin 6 → Bool) : Bool := (18442460929598685184 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 10, by decide +kernel⟩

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
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (64744 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 2, 3, 4, 5, 6, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 4 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x144703e13a86c46e86814347213f46b13d46986634286b03f86a4462ed13b4c503c86930b55519b0392f3ae714347314146f13f46c54e18686634d3468658640e43432258632b04d70005b23aa1ad0a571717cae617b20d17a20b179000212861,
  0x172d291aeb28caea51687787f00f87e10f01010b00e10900d10700c000aea87c87b87a8790008784c04b58771ab72833987603b33d87500056946503c87408014087307f13d07e13b07d00086e872c514462ed13b4c500086586e86d2ed03c468,
  0x117a17006e17673747d07188f08416e88e48788517948c17548317348017147e88d37688c0dc178c5288988800036117a1768875c016e8865c21755c3aec1715c186627c88388221a27a88121827721727521627321527d21c00036132d27e59c,
  0x139317073788717773889159c72d39528a88c8b0af7af64cc3f0af58a9af48a68a5af38a2af2af1af088d89889c0a489b89239389a8914980da89900059d39437689806e177738006897aefaee07089239389188700059d394376361890342272,
  0x173e2488d18d08cf8ce0003b22b38cd8cc8cb4768ca8c98c88c74470428c68c586634230e2408c4005af98c1af88be8bd8bc86d8b38bb34f34d34a34934686514403a14273b0058ba8b91410648b88b78b68b500034f8b486e8b33478b28b106b,
  0x1093b088f7aff8f68f5b07b068f3b058f0b04c558eeaf28ed8ecaf1c54b018e98e8b008e65223763618e52748e41718e38e206d73f8e137a8e08df4c08de73b8c48648ddaffafe8cb8d88a4c53afb86b868afa8d38d200057e34630e89c8cc27d,
  0x19160397401069159149139128d13162aa5861e191127600a91027b1ff90f90e3202c641e2be90d90c90b0032ba90a90931a1a58e08c99089072451a49069055563189049039029019008ff8c08fe8bdc568728fc8fb1435c127d73e8fa8f9179,
  0x192b92ab0d3bfb0cafdc58926925af292492389f9228ebc5786630e89c92106b74323c37d35392091f4b50fa00091e8cd91d348742005b0a91a0369197408fc8fb1790938688ea91886635b35434d34617191727c7410058c2af88bd8bb34686e,
  0x11c657e3458ac4af39cb1173f8fa8f98f78b08f4937b058ee8a58d6b0b8edaf29369358ecc5a06b743934b009338ebb0f8e65223958e58e48e38e217174425d38336e9329314bb93073b34874227c74186d8c486486b92f8dcc5992e92d4c192c,
  0x114494806a03a09f74a00293406d37a88790a8b08e04cc9479463d38df9070003c93bcb1317a1760a40a206e06a944006b1294194093f88593693e06f37c88d93d27d93c06a0707470058c1af98c08be8bf8bd8bb93b86e93a1ca93927b1c8277,
  0x195406b0a174e2523813659535891ee9520003b52b38cd91d34c74d006897aefaee07074788cb1caf6b1b5b3c5f74aaf38a2af2b1a88db1393c14494803a06a74b23294dc5e9498cbb188bc8878fdb17c5d944afec5cc558a1c5b87288db1393c,
  0x117996095f39106a74b8a4b20af2b1aae7b1fb1393c0a414275095e0b195d17309848636d95c95b95a9599580003b791e95793c06b09f74f25d38336e9329314bb93073a34c74d348742876c608aeb0e8aab1dafdc58afb8688d4918866354955,
  0x1afdb25af19699348e9b004983910005225209688e59548e396700806b75474f8d7b25b1a96617748b88d2b317009f07006b27b75308246533f8b0b24965b23af296496389f8c934273cb228c78c68c59628668981ad0a49618de74e8abb2174f,
  0x1934c5a97a4980dac6100097632d89c86e09f06a0399758e137a8e08df9079742b38cd8cc97300497290f97141c2b541e2be4182a3b2731a0b53180ac97096f9392731f12751e927b75396e96d58a36e48636d96c96b95c96a95b8f795a959b26,
  0x198406d98313d75946a98286a2431958c1b2b9818be866b2a97b13a97f34a7580058b98ba45030f44c2fd55519e55119097e97d97c87b3211ad00055c52952051c8b414497b13a03987724775723294dc5e9499738cb9398a4b2927b48b9368a0,
  0x1b2fb14c5399f8a099e87289fb2eb2b8d4b2d99a9998e703b99887899727c99693c98409f99535475a50024299446a1089939922beb2731a1f599199098f4870b498e98d98c966885b2210b50ab2c10d46298998898738337d986b2a211176985,
  0x1b16b31961b37afeb3687f8a5c6410d46251714f98999f8a099eb2eae7af1af0999b2d71f9aa9a99a8878c6309f75b9a446d24146c13e9a375994193f37f9a29a19a075827a4bd2477572451ab23f1a8af955d3208bf8bcc6295b8dcb31b30959,
  0x189c86e91d03717575eb39aee00037627217a88398507175d006b1294194093f00093d17a8839b375c00087c87b9913211ff9b296e98fb389af4819ae9ad0c1b1290b94090a8e04c08de75ab1827d7508871717449758bc06b754b098729ac8b0,
  0x125d90038336d9bf13f5851415a29be16e9bd75e06a9bc75d87606d75c93a88cb1e90ab3eb3daf6950b3cb3bb3a8a4afdc58c5bae7b1f9bb9ba93c9b99b873a8ddaff4ba3cc92d9b75bf25d9259b638336d9239b54870b44850ab98e0009b43b1,
  0x1b273141909098c98ff54f2f19ceb478bab46b459c9b44b43b42b418769c593a06d35e89ab1eb3eb3daf6b3cb3bb3a9c4b409c147b0868f0b04c589b88a0966b3fc5498ab0098800052251c9bb8e49c08e30a100827b7609303134ba3cc9015bf,
  0x1925b4c38136537d3538769c593a06d35e86db3eb3db4bb4ab1d9c48f0b49c5817948f5891eb5851d98a027800ac5a8e7b389afb4088d2b39d223e9d19b907003a1737611f558a36e95bb489303145571a531b2be41f0259cf90e97190d4182a3,
  0x148e27948f17875f173761b528745681c29d427b76027d9d374486d8729ac88c86b96189baf687fb3a10d46251714f9898a78a299eaf299db51b50b4f99a09f75bb2d9997539a99a8878c631767620059cd8b98ba9ca8b68b78f88dcb4e92db4d,
  0x10bf940b53b5474e93927b48b89a97a899b28176762876c6088c90a8aeb0e8ad8af9508aab1d8a98abb2175b96187f51714f99f99e999c66c65b2ec5ac5499ab2db00987c635297641dd5853568db9b79b60003b19559d506db5300a27548d277,
  0x19e19e02ab3170a496f9df87693f9dec608afb579ddb0eb3cb56b1db0cb29b559db9da98ab2bb5099a8e79d97879a896837d95520f9549d89950a17652523813699535891ee95234d718982247190b469c99d798f4850ac9d697e97d97c87b321,
  0x106a76723294dc5e949c56c68c678cb973b5d7658a5b04c55872af2868b507539a99a896837d95520f1ad9848e206d7662d43260d09e5b5c9cf9e41094f49e3900b5bb5a8c035b32f44b2f1b5954e186982b58247190b468b79c99d798f9d6315,
  0x19ac8a099d89b89f868b2d9618e999ab009189e951c37d32db6010e9e89679833547699e734bc5e00047f3ae9559e606b3477680f08f39498ee8cb8edb188ea887b5f9758bc8b3c680a53b4c67b5ec55c5b8d20009763549a78cd86e09f03c03a,
  0x12fd8c824346d44d04e86634924624023e97f13f76a35d9514820a48d09f28cf8ce9d934a7469f134776821116347e0925202b59f0b629ef9ee9ed9ecb273220c78bc3180ac97048e37f8b396c96f9eb8dd8f7aff96995c9eab07b0606a767c9b,
  0x10929f09ef9ee9ed9ec3220c78bc48e37f8b39ebb1690c9eaafe87c8f0afd8ef9708a096f89f969ae79d78e999ab0095c96a9e996837db60b6396798306b76c9a44702454719f3b2b13f76a86634924624014213c13a97f23e76b18f244009550,
  0x19f506b74eb698afb688abb678a48efb55b3fb1f395b60b660a176e74997506b76c3547698bc8b38ddaffc69c649acaf289b89faf0ae79618d4b6551c37d32db608e39f498309f76d86c46e13f46b23e76b13b4f48c0b648ff8bd8fe34776847e,
  0x13ad9b637d76f9acb6a8d587faf298a89f99a51714e8d48d29879a720f1ad10e8e227d77076d03d9f99f894794676e06d7669ac872b6a8a587faf29da9dbb5189f99a8e78d451714e9f70009f695520f1ad10e8e237d76f08896f8931714cc8b2,
  0x1af7951b0e8ad8abb6cb1d8a98f0b49c589698a09c5c5ab2bafa0717718669fc8e59fb9480a106c87717677448d27400a27748e27948f89e27b49088d27c27217977375f897895b6b8938ac8ad8a88a98a2afbb1f9bb8e49b90717717639fab21,
  0x148b89a9b297a899b2817677488c8ad8a9b55af1b1f9fc8e59fbb668770a17751e49b29f28fa90c96b87c8f73141909538c99528ff34d30a54f2f19fd9ceb478bab46b459c98f8b4eb4db4c58735d9b59b19c49b0b409c19b8876179773c6088c,
  0x12471989ed9f29ec8c190c8be98187c3222078bc9918fd5923848b398f8b09ebb168ae95ab159eaafe915b36b71c539c4b70913b6f98aae737e35e8d49888e7b409c1b6e9bb9ffb6309f995b6d48b9b289e07195f0da97ac6100097632d27c9fe,
  0x11b7908a04906b74b73b728a3afb8c88d490445f076903866a022b327b2441ad8cc97f87713b77919d55430f9fd86a8b88ba45231844c2fd0388692f9ae71414715571a455118f86634f8b4917a0119d24475855430f23f4699fd13ca004f49ee,
  0x199138837998f48c0bd98e98d3131d29dfa09b7794c4b2a082f298c23f46944aa07a00779a01b76c6ab31b30b2fc5cc55b70966b1ab51afab6d9888e7b6e9bb9ffa0691610e9e809f00806d77a3b78ce9139148d1912b759f2aeb2cca05246994,
  0x187346b13d46986886614213a23f78075814146f2409a41958c8981866b2a14213a97f34a77c74f8d7b2596617748b89fb789698668e59ff96707006b77b7588aea0b9153202c5913a0a8d19cfb7590e55d3209f290d8af90c4c13d287c5c4269,
  0x130e9bb9ffa068e39f407000809f78235f951b758d09f28ce90c34a30487c8bc99103d3360372f898f92fb3198ea03b3698d927afc17158616f5858a0966b1a98aafa9888e7b6d45e078b7944d04e000a02a0c9868e4b6309f99513f78146e140,
  0x1b788e98e7b6ea0f9bb8e4b638e227b78408e17075c47fa0e77590ab7c950b7baf3b7ab1ab1f9fc8e59fb883948877a0d8e13798e048c0bd90798d9051715a316f5a245806b14077ab6d13f781b5477bb76b17c5dc69c64b70b6faf0ae7b00b6e,
  0x19008d18c05861e18bd27600a8bc8fab098f98b08f8b168f78db8f69378f5afeb7d8f38f2a0d8fb8fc8a5c9b179773af29358ee8728ecaf19348ed868afa933b01866a029688e59d22478e494806d877171785782b528b0b24a0d9668a58a1afb,
  0x12abb2ca108c1a129818be0009fc35b8b424714213a10e9e8a1134a7871069149159129139f237e75c90c90a0032cc8e0a05907906905903902000a023bc3b23572b3a0b95793c8cc03987713b7862ab90ca100032cc981a058ae906915903913,
  0x1b818a5b72c6bb80b70b1aa0d171785868afa8e927b7848e7b6ea0f9bba0ba068e39f499517878948627800a27548427348389e88d9d2276070175788993034972a1341c2b0b7f31819ea0455430fb7e9fd86a9e244c2fd55119097d97c868005,
  0x17849fe9acb6aa1587f27d77051714e9da9db9f79d9b8216d529764b5eb80c5bb2e8d499a8e7b2d000c63a1648c27277388d27ca150059bf13f5851415a216e9bd7889412771e193fa1437f9a29a19a078713b786934b76887b17b74c5db73afe,
  0x18ba92db45925b44381365b435891ebb4287686d27800ab4193a86b9c4b389af9c39c18ae8ac8af8f69b88aa8a88ab956b2174fb83c53c659c57bba1fa1ea1da1ca1ba1a9a8a199d29ba93cb6607078d74f96906aa18789b528b0b24a0d9d427b,
  0x11074c010b01341629c00031b31220a10ea2801141629c0084599cfa27b8910945a10d45fa26312a2514d20c86214e21114f21315020b14c000a24732b88b87b86b5d77107078d8a50a3b85b849a8a199d29ba170b6617678e05b8b686a8dc9cd,
  0x13bf9b43b23b13ae2b327e9d227427295491606d09f797c6c29842b0359ef000327312877a2c45d10aa2945ba27a2610c106008a2b008b8c20f15d211168b8b51f2abb8a90c0072ad0032b900031b31631221220a008a2a01410ca2902641f2c1,
  0x1427031911910b90a2aa109818ae9159138d15861e127600a8fab8fa25c6d31a1a5909a05b7fa128c9908a0490655631890445f0769039019008ff8c08fe8bda01c568f98728f68b0b74b168f78dbc548f3937b73afeb7d753a2e5b74843c93c3,
  0x12a3b2751d159ae645e419018910b93a2bb92b9000031520a108877a3800b2af4b22b14b32ad4b12ab4b02a94af2a74ae2b54491ae4bf89f88da37a360eea35a34b918f38dab06b05afdb02c6ea300007ba5b73132b31ac0a479b8802cb0052aa,
  0x1c6fb91922b0f4b47a4aeaa3a9210a17a500a27b1da96e96d96aa3e9c59351aa7a2a3d89a1a91231a7101b9995aaf5b98920b213ac8a4c58b97af28ecb96b10b95b0f000a3a9214b47a40ea1a40071a31209568ab9743ae1b0b941a81a60a17a2,
  0x1a0a106a4452086a8b82471a58b5556314ba2b4811931b794a43ba1a4292e876926c6092434723034322534b2463552679c58fb1435c18fc2b04beae7a25a3d89aba0c71c70b9930f0e387aa3fb9db6c9569dcb3a1aa7a2b0cb9cb0ba30b9bb9a,
  0x13b22b327ba0b8cc0393177a702f9cf9ec9da9f7b82168b8cb8ab8baeb2b9ba9b8fa25a488eec6d8eda4287aa47ba8a3fb18a46ba79aca35a348f79aba03ba6ba5b5d7a5b914b47a48a5b72afda30ba4ba3c6f933b01a459211ac7a6c6c2c59e5,
  0x198827a7979089069039019008ff8c08fe8bda01038baea4aa495c18fb8ec8f68f38eebad8ed935b18ba7b879e48f8b168f78dbb86bac8f5afeb7dbabc9b8fcbaab96b10b22ae7933922b01753a2e9fb17109f7a83b79138ce8d1914b75912000,
  0x192d88292692517708992492330e7439c5a3d89a86b8afb3db99b4bb3b5b7a4dc5f7a88fc868baf1ac7a6b0cb03c65b9ac6f9228ebb0fa459217a98802cb0052aa427031911910b90a2a3177a7b8f31a1a5556318a25a059098c9904c6d326210,
  0x14d22b52332ad22c2ab22b2a7229bb548247f47a1ac0a506c5b77ab23d37c355b5434037622607135137a2315b923a5b62302b04d73460ef3490fbbb45b27173b0a55bb3a52c72a2e48147f47a0a51ad7aa86c05db0a8b691a87692f8dcbb092e,
  0x1480097933b0fbc0a63ca5c73bb8bbf863b8e8a4bbea5ca3f8a0a4689f1af0f18d49ddbb54b32b31b01ac1a81a61a41a20a55b67acca5b8ec73bb8a5cbb71af0e6377a5b9bc35137a231a5aa59bb4863bb6b0bba3c6f1a74d41a94d51b14d91a3,
  0x1c52888499394a74a73c9dbcdb23b9bbccb4fa637879a89bba70bcbca5bb8c73a5ca59bb4bb6b7abcabc9bc8bb54af0a5a6fca5b8ec73a5cbb8bb71af14a39439406c7ab5b67ac1ad7aac77a59bb4c767a94830a0bc4a68bc3bc2a52bc1a6409e,
  0x19b2c6189e97a88d27c070a77004bd14252c5aeb2b98794c13d25c48e175cc79316794ba9b8f9fea25c6da4787aa42a75bb79aca35a34b919abbcf8dab06b05babb04c55a30a48a31c78b78bcb9df00047e9bba705b77b100a97a27b48bc61176,
  0x18ff8d08fea01a76b763167948b3872a38882a2c9fea289ac360287a75a42ba2a4734c25034823a87a9abbcf9598dab26b14bd2b03b25c54bcca25c718d4a3f0003462b32b1a7809f3127b675cb1cb1baf3628a22b849a82b38839b30a17b548b,
  0x1b91a34a359ab9ea959b36ba58dab5d7b5a770713509dd5b77b18a5b61b35b97c788d4bcb9df0009bba7047e7b89192eb0372e644703e86734271d13a78054b17e866917a792eb44703e34271d13a78054b17e23e00924719824319598134b246,
  0x18dab051770918a5bd2c55a30a48a31c78b78bcb8ee8ed47e7b8a63a45a702b37b906f45a32a13a86c47055f1b113f76a242009b643127b68c08ff8bd8fe8bca79a0103d9f92878b3347230ba234c25035627134823a8728822b04beb2bbd3bb7,
  0x1b918dab060009b43b11b0b9409f7bb09e480a7b1de37c35817a43f27e44006e43e78679e2b37b9a45a707ba78896d93498f4980d8481a7a95e08d27b1e4941a1493fc79316794a38b8fa25c6da4787aa42bb79ac95ab91a34a359aba03b368d9,
  0x143271e44a75244b61b41162b4046213ff61f3fe61d3f9a7ea7d3a1a7c4af0de0a17a21a2007a317bb4440a33a09743ae3aab941a61a409e1a87bd7a21a91231a7101af5a318a77bb4440a53cf9743b73b23aeb940a209e4bb7bc1151a2007a34,
  0x17c01238ab0a0a833a14af0e19743aa0a209e1a97bf9463d30a53a14c01234af0e11a87bd1a71171a51164bb7bc09f7bba317bb4440a33a03bda82bd5bd4bb33f462541b62741c35432238837c6233f503a43806e43e1af45730e2921ab453006,
  0x1a6388d2b1a7806c09f7c33b40a44b48d81ae7bb09e7c18d7b35b9bb96a7da45a397c2c7b16f08447a3409c5a77bd7a74a72c77863bd6c5b06d7baa15a63a7d0a47c0a45a3909e7c11011a67a21a97bf8aa8a7af3b0bb97c7aa7d000a3909e0a4,
  0x1a2b89fb9086bb22ae7a2a2117c598bb93a25ba08e9a3faea3c33b53b1890a8632031631230e2b11ab0a131b7c62c6aeb2ba52816d98900032031b8772117c515a212a1715920f15800020c20aa85c52888b888b2bd8a759acb86b5eb25c7ca15,
  0x1b0a9c98b756232f91a00035b3493261440377c70099cc9082471ba9c955e32656232f876bb08c486434c25034823a9534b910e3192b0356271bdb4c312f3232cc35a27c9209e3bdabd997d327796b6297c9ee0052ab9db9f79d98f09f1a858a0,
  0x1326a3f55f1b10003c33bf3203122b12461ab97b13a0a103c0370082437ca4768c98ca8c89628c68c58c744704286634230ea87005af98c1af88be8bd8bc86d8bb93b86514403a0361427c80098c78c898b71f44d142005b46b582471ba2411b7,
  0x126734b246347230a8786b343225c54ba098bc7030f0e3a3f950b3cb3b9dcb3aaea3c33bf3bc9b43b23b13ae3aa2b11ab0a17cb8802cb0052c5a88a0a9cfa2ca4292e5cb27cba89c85c727135b32e10b50a10d520b7e13c87346d86898bb8e357,
  0x145806b00034927ca0613c13a07097f1417cd3a14af7af0a49467cb09f7c32b04be98b71fa8b7c2927c7dc58c78a7d06d7baa45a8a04686a44b2f113f46c54e1862409a47ca2471a52451a48b85563141410648b5ba2b4811931b7c686da89355,
  0x196d98f98e98d941a1493f936b52bd89aca758b095195ab378d0958b5eafc16f5858a0b9ac808ce98b34a304c7fb79a4523e1ab09f97f13f7ce5a4a8cb1294090a9368e0a84b5d3d30a53f3bdeb204cc148af236033aa15c7cc7e9078e7905bdc,
  0x14462e68768753420e4a8d863a7103d4de0a49283ad9b637da7b1d827678898e8728a5bbe98d8820a17b5af2c82c81941bdc93f0009d217616e07006d37e7d045575243ca8a14486c7cd00034927ca0613e13a07097f13c7cf1033171e427a788,
  0x1584a90a7a8864822767d127b1d2a5c9f5a09936b52bd8a75b8795a9ddb8695894cb5eb0298c8a0b9ac8094a98b3462f2c7f9cebe209f03913d7d200a96e9af89e584a909ae9bd788a15aec8e71aca8fa8e37d9d227417616e07006d2767d1c9e,
  0x192b92a929a834d6927b83c58a91af2b9ab3fc84c7f09f7d3be21421767d41243211ff27a7d1b38a8cb1290b94090a8e090790590213a7cf936b52bd813f7ce13d7d2c85a75b87b16b31b868dab2fb14c64baac7c872c84c7fbe214209f7d31d8,
  0x1b23be5baabcab2ca8aa3fbc0a923478990707b41767d48ad30f0e35b3c5f7d30a54d68a2be5ba3bca8e7a8abe21427d53899e45972109e332713bb5b35b32eb7eb47b58b45b44b43b42b41be49c39c19c527a78ec599b807177106d7b54c192c,
  0x10711777d9c9e4462e6876875a8d3420e4bcdb23afb872c8103d4de00030e954a9692839ca950a54de8a2964af29638c989fbe6c86787a94a93a2e5b330e1ad1437d79283eb9654cd14596332d751be687f0094db0707b41767301427d50a54d6,
  0x177187209f7da8821777d98a5beebaab96c81a8aa45a9a3998879ac8b0b378a5bedc87a2e8e407109f7daa4403c10b03b10903a1070394312df97cbea0dab88be98f2a961437d7a95b23a98af2376347b9689988486187fc71a8a0094dba97bc0,
  0x1395392b9659d21988432d1c28e74cd14756972300046527ba0b91d03c3607de0e43432e6036a4c4de875a8da71bf0b55bcabefa2e4654461ada9c7cc1ad45527d45275243c144c9e000142a9bc9e4462e6876875a8d3420e4bcd03d4de0a4946,
  0x19ceb47b46b589ca9c98b7b44b43b42b419c39c19b8be48cac59a9caf5b1d9c5bf38f0b49c5806d7b5bf28a0c88be0b2bbafa9aa92bdca45a9f013910a2f41629c41e2c031b7931090171070164192a600031531220aa9e7df3f08a55d12898a0,
  0x12477e205d9f38b945030f55519eaa29cd45a32a55f1b397eaa100052042635734d24786e0390037e18802b1005299521161bf5bf40097df32c1c15683383607de3181ec96b8f795395234d30a314190a259098c98ff54f2f1b8e98827a78e9fd,
  0x134924623e97fbf83b78ce91334a30437e75cb7990a13e7cf8e0b0a90745e3333543205631ba55c1ad3272d93202c5aeb7e1c569368b092fb08affa84937b73afeb81a968728a5b72c6bbf7c9fc8487fbf6bdca12bb552e52042a42642527c877,
  0x1c7caa3c5787f10d460b2cbf6a92bdc99abfabf5bc010e00820d7e53a54b2a082f2bf98c38ee94d5821d28c28bf8af4c13d25c48e137a5901ffb76b17c5dc69c64b7ab96872c813122993202c500051b42527b95413e8cc0057e476a24146c866,
  0x18e7a9aa92a8a00032d27c00810e7e61ec8f94850ab1748860c548e38459320716f0ccb5c59721097eaa1aa4bfc7e4bf827a4bd2477e2521161be3c628f78dc9e48db9eb936b30bfbbac8d89eaa848f2a96872babb61b35bf2af29e5a88a0abf1,
  0x19cd45a32a038bae3268b0bff936937bfea848a5b61afc8f2af2a9ca9b177aa7aa6a51bfdaa5a49474c81bf6bdc55f1b10009d213e2437e847024299446f8c8866b2a1417e7004b8910945a10745910d45f99a20a7c420d7e5a16c8abf2c88bdd,
  0x1a9caf2bf3a7789f143473c84aa8a9fc02b59a4513e2417ea005b0a45e333b592409a47e81417e7bf8a01c85c6892fc67a038a5bd2b358f2af2a9c89fc01b2bbaf27b450a9ba9fa8a24744e14344da45aa87cd9f39bf16e7d0c008ce914552195,
  0x1b32c05bff93692fb30b2fbfea84c03c8ababc7dbf7c9fb22ae7861c71aa8bf6bdc45f076902a45240c04016106a440374192a61090304272d310b03642b2dc000327323315a9e7ec7cd9f3b0a45e333038bae32f8b08db92f9378d8c03bab8d5,
  0x1aea9867f18802dfbea7e6c06c6daa8a45aab03c87e10b03b10703910903a00010eaaaa4403c10b03b1090351070344312dfa1397cbea7e60097ec99127a7d1b38a0598f9c1a8cb12940b7f8c990890690a8e0903907a04905a0123faa9bae32e,
  0x1aab27b7f1bdca451077f2a2901c10701b41a2ae3171e410d52010b50aa14c008ce86a34a77cc042417ea1417e7bf824718354b2ea8ac4af39cb1134457e1c9a01c85c68936c67a848f2c8ab5eb03bbe8828a1c08b9ac80ae7bc9aacc8baabbdc,
  0x18f25691c1a9c9d4bf3bd2afcbf2c9faadc57aaabc9a8aa92c8baab27b7f1a63b7ea4513d7f37cd9f39bf13f58516e7d0c008ce9149123162ae41b01bc56c68936c04c67a842411be8f25691c1a9c9d4bf38a5c53bf2c9faadc57aaabc9a92c8b,
  0x1c68a84c6724117f8f2c09a9c9d4bf3882a15a778a5c53a91af2c7cc84a63a8aa92c8baacaab27b7f113d7f3aeaaae03610aa4401e10901c42b2dc41a2aeb7fa041077f2a109818ae91591337e7d098c03886932e93692f03d4c6a84a032411be,
  0x196593e57e1cb9630a57f53b6a81ab5ab4c10c0fbfdc8d34332c247176c0e1ad7f64da008000964a990032df32d1c2c0dc0656933b46533ac6da8da12a718a5628c0cc8ca0b0390a57f558516e7d037f9a29a19a0304b7913e86c7cdc04c56936,
  0x1c15c14c13ab6176c0e2477fa3939c5891887c1217ba1dc8d3941760703617f91459371aa7bb09e7f7a30b5eb351b1a66ca0ab61ac0a47f80e38a81aa7c08a73abab3b85c8e30f1ac0a409e7f70a996c17074f06aa183448f78ad8f45b339c8f2,
  0x1c192477fa89fb228d2c1bab61760390707fd0071af14a1ad148c77a6fc1aabaab8a67c16c8e3953610a57fc1c02449a41bf2411be23f1bd249a93c0a246c194da964c0d465ab97f9a73a72c77a6fc767f81ad7f6a5d3422eac18c09c17a67c16,
  0x17f5a8d1ac007c771af4dfa6fc767fe0707fdb23b9bbcab2b8d2c1bab60391767ff006897aefb6baee88caf65b3c5f7da1ac7f83abab3c90c8fab61760710390a47fe009c861424bd1ab1454cc148a911ac7f80a57fc27b2193947f9c1236033b,
  0x1981a898bd8fe8ca86b54b2eaaf79ddb0ea91c1dbf38abb56b1d3bda82abdbd4bb3a52bc1c91c1f9540390a18024752440098c6be7249a93c0a246143801009c86c0d46533aa8d2477f5a718a58a0bcab2bc1eabb039c1d009c86c0d46533a247,
  0x14981adc0e24680379510d460bf490f1ab0f9a2a97031a0b596f9df9deabf4863729fac2232c1c156833836033a95b95aa25ba0b93932920a1090930f183a12abe9314b50fa91f24677c34f3133492f824547145306444d04f9f38c28c1af88be,
  0x1177a9e06b80539cb11344b54391be98f296596357e1cb3422eac09246803c1dc17ab3c92c8d49847b30fc0e1ad8040688bf13a77ca01b169738cba799368fd06b391b87b15afe9ab4b4ac1946802872c1d143801bc4c25c24ac0a23c0fc23c8c,
  0x1a594b93c64bb3cf4b63bca564aea6a7f81ad8044990d90714db47a0891767ffb92c18aadaacaaa3bdc25c24bc3a67c16c23c26c1fa9e03980602d87e10b01d41b2afa61a5f90ea603160a33200be31209147e34948235b48c37600038937f37b,
  0x1355485367176c52889888499394ca139438238037c178a9e06d8084da964c27753c0a009ac200490f97110d02397241e2c0a5e41c2b731b0b631509b3190ad487370481355485367b5480538812838311e38111337e10737d0fd37a0f1c9da57,
  0x180838812838311e38111337e10737d0fd37a0f1a57a594b93c64bb3cf4b63bca5693ea73a74bd7c9dc767f8aadaacaaabc4c25c24bc3bc2c29c28c26c1fa9e1ac80901810aa440231079922c0a5e97241c2b731b0b631509b3190ad487370481,
  0x109f3eb06b392c314cd14759d21b8a53afc2cc92c30c14c1f3951ad00936080c002a3dc2f8ea06fc8d37a27406a17180b3f04cd147361338a89c59af5b1dc2ebf38a6bc4c2dc2cb85c15c2bc0a56823e9545d080a805176c7bb6b16f08447ac2a,
  0x1c310714dba97b723b0ab4c10c0fc23c91c1f3951ad00917780e338036a4c9f980c394ac580a23f17e5691c1c09aad0398061ac809aaa872a27c31a12a37787c91c1f00924780da183430714db47a0891769d380b9f5b699ddb689dcb67c2ebf3,
  0x18ab9dc8a43afac7a52bb2c8d2741ad1719b98100059e2aa2b0a8b79ca91abff92fbfea03b723b0ac6c0cc8c95403709f80f0059e2aa2b0a8b79ca91abff92fbfec03a95b11343b543914990d9aad03691980603d9f980c47a089a9caaabf3a27,
  0x1b3bb3ac2ebf3ac28a65d1289395811bc4c2dc2cc90c28c8c0091ad8127fdb92c188bc32d7679448fd06b3888b09e4c32937bacb5d810935934933922b5f17780ec8ac318a5b0c8a1ba3c80ae7c1eac8abb00939581189274ea3d8af9dd8eac2f,
  0x1c28c26c1facb0d898d88a888889ca1883aca9287bb0a1813a308d7b351b1ac9a23ca030fa390a48147c009f7bba300a53a18a83b6a81ab5ab4bc2ca0a390a18134db8b289106b74e176737c12874c1924780d1718109f5b6988c8caaf7b68b4b,
  0x1bea0da499394b54340899861ca2acbc33c93394377070177818084accaef47ac2a394aca93e17ba1dc8d394377170070176817c7bb6b16f08447ac2a394aca93ea73a74bd7a72c77c768141ab45317744f71e43610e8091ad812aacc17bc2c29,
  0x1c708abb3bb938a7a3f09f3e3c38acfc2daceb85c8e1ab0a40055ca81c0049da9db9f120d17552e2d5211163107034b935202b1a13acba2632731920a10800381ac2a3948b1170817aca177818a7393ea74bd7c9dbcdb23b9bb3fc95acd8802df,
  0x19f7b82168b8aba9a4787aba88dabfeb8c90e8f2b8b90da258f1a485b69e7a0e8923889e4c6d5ca81cc2f9228eaa3fc393bead2ad1a55acec92c8d2741ac1ab17100581d46287e99ea6120f15d10b01db8c90e4252c551f2ab41b2aab8b90da25,
  0x1ad4a428d9c03a258f1a485b69e7a0e89281fbfc81dc2f922bc8acdb01acb9273b4ad3acec92c8d2741ac1711ab820035a1310881aa25a42ad4a4092e92d956b213e3925926a3f9239249273b4ad3c3aca04924841aba7c06b81f02f9cf9ec9da,
  0x1460bfa20c862822a43211168b8aaeb81aa38a478daba88f5a42a03c6dad487aa3fb06c38ad6ad2a81ab5ac6a22c8e20a1ab10809f8232d09f7a889cfa279daa2632310a10800520f8227bba30b5d813acd8d7b35a31c7ac95ad503510881aa13,
  0x18b59ca356209c3e35a212be4a87592384990bad355201c3dad78d348f0c74870b5c3c90ba14a098e8176747936c33c91c3b38b38838337e37a37632632231a30e17006a07082682093589a8b1ad5787a4ec0a3761ac1718240349cf42a2d910d,
  0x1abdac3bb3c0fb84c9320a1ab1700a110782980124747614282734208a03d4dc17888e088894aef88c893ca138b37630e170071828182246ad818124318024117f54a2eb23faa98692e6a9b8c8befc0a34330e03c142827005b0a141064aa291a,
  0x193eca159158793d93c07082a0c548e37f1729bd0b41770d016f0cc48636d49238806a8261799608289e49eb9e3bdbbd94c312faa4aa1bfc2c595bb4811931b794a0a41f02587fb2e90ac3fb7ca408ada3f950af5b7bb679e5a88c38ad6ad9a82,
  0x19c007182c819a7c1ad7d7a95b1188f0861729bd4ce8a65d1289395399aca1794dc89407082a8df3543232791c78cf34a30844f05745906c57e1cb964be6c27c17ab3c90c8f93d32031630e27293c14382b0bd98d94248d37894148335d06a747,
  0x19d734c1ee98f8f99d64850ac176747be4a87355201c3dad78d390ba14a098e893606fc30c2bc0a388c4037e37d37a37631a31831430e17007006a831462ae646120d46099dacba2620aada82734208a03d4dc178c7b89389488cca137630e176,
  0x18289ebbdb4c312f4b910e97e31b7c5aa1bfc2aa95a920a3e4b572852816d99fae645e427031911a85910a2b10782917182490ac3f951b99b9db6cb98b2182387fadab93bc8ad5c39c7dc58c7aaecc1ea24a7e10820a8320b548637293134f73a,
  0x144c051964c27753c0a3493151438379ae88e09a95d95c95a920b213acbda3b0ac0c90c8f1ab17817016e0a406b314835a4445fb8910745920a832a27a3fad5acba7eadb36d9be16e88e09a95d17309895c06a83195b9328f79534bb119179960,
  0x1392464a498379d796a47e09217674fc799f29d9b821635202b595b8f7ad49ac95a959bfb9ab958b5d3a69dd4b20ee5b779b9f0b27a85a2bada9edb2e20b45a426030b629efa3fadbad5c39b5ec558a1ba3b1abddc41c3617817006b315838300,
  0x117183a83516f0cc4923889e49e3bd9aa48a797c09f3ac0052a1bda31583898a42b035418017a3fadbad5c399278d5c7ac9517806b17083935d8cf34a77ca0123f78013b4f4b648fec429f921bad758334b4820a48b3c3e58a36e34c1ee96b59c,
  0x1b1bb98b213acaa4bfc2a1bda87fbc8c38acfac4bd4c2cc1cca342a4191ab1781700a406d31483b2325b779b8ed9f093690cba787c8f787aa85b7da2b8f2ada9ed98aa9520b45a4260309efa3fa98adbc43376824b01acbb35beeba3b3fc95070,
  0x14850ab17495e0ccb5cb5a35b32e45f83cb588b7c45ab2c14c3bc40c449c006d03734983d07786a91b145ab1c0a14291645f83c7c835520186ba878d30377c790b8e835a2129d7bad98fc3c9d61767b59e49e3bd995a920c3dad7a14a09b1cb99,
  0x11438402e6447042be614283e753ab0c3b38bc4037d30ec449b303783f0648b5c4691a35a212bad4930ccaa29ca35620959238448f0c3c3e9909beacc95dabf91f34983dc45c26c3b38bc4037dc449b303714283e1ee34d73a8f9c3e9904870b4,
  0x1a4c4c644aa07a004f4b648ff868c41c1b34631314291610903654e84277c245471c468c12471988be98123f780c4233691bbefc0a35b34a31714203645f8413729be931acc34f31b95d964452066abf91f349837c27ca138337d31b315c449b3,
  0x1b5483942b035a85a2b9ed42603041e026b624180179ef17183a93eada87f20b45a99dbc8ad5adbc39c9bc7abe0867c1ea24a7e07084405486a44e30813b4c503c9192f323f18554e84214107913f078868c41c1b93b31314210903645e843add,
  0x197ca99c18c47535431ade048c4613f04744a2f603c91933135b84145e84314384003783fc3d941a1493fc799f29d9b821635202b5ad795bad4a099598d9177092b775b779b8f795a9ebb269eab5d3a64b20ee9f031a2bc9e45ca81cb2731483b,
  0x11770da9eb9eac49c48bc843003a889b88be98f2acdad5adb0708440a184aacbb710a3a23c0fb84ab2c14c13ae082c14382b177091b1c47e350171824c70b1b87f98a88ca3fb99ad50708448abb56b67acbaf3b0bba3bcac1ea24a7e0a184a2df,
  0x17d714284cae03aba53a22c8e17630e84d33f8b003c767937b058ee8edb1894406b7439338eab5fc22c98b93b928e9872a96ae0bde3afc3ac0fbfdc30c2bc0a30ea0684c1c22467fb569723872a8734308b47b34803d4dc376828361732178815,
  0x143500672c30e84d09f84ec4c3bdac4c4bc10c0fbfdc30c14c13ae4749354767ba78eb32c2e3b5fbe98fd0a5ae3ae2ae144d71e43500672c8b08f730e84d9378f4ae0c4ab490a3c90c28c21c9617609f84e849c0632d751b930a571771f44d5b3,
  0x1b5a35b32fb59982b469c9313092b779fa9dc9ac8a789bada09f80fa96ca6a91c4c9273afacec1cbc1a94a93ab0c1324623e20a9170373498507373959d38109f5b6988cc128aeb688748af8aab67c198cab4b8a8c2e24744ea9b464a4944d71e,
  0x11438019dd8ac9dc8a8ca6a91c4cb02b55b96b2203bc960a1246853273bdb38b3844c3131593209ae08f0628ca048e0a106d3568523e792638f38db5bb5aae0927628ca04920a106d35a851c6c2999e5bf5aa3bf41ab13b3260d0b5c9e49e3b5b,
  0x1853c3cae40000a106d037326855471244009c46908aa255e3269ca35685248f0c72411b791aaa156232f35a851c3caa4bfc299a88bf59e5aa3bf41ab0f94b50fa970abf91f34985086badaa253130929deb539fa8769ac8ca89b039802a9ba96,
  0x13490fb4b572852816d1aa78bae6770a8520d856a253268553130928768cab53b778aca9b8ab0398029fa9dc8a8c22a96ca6a91c4cbb6b0bba3bca03bc961709b9857c6c2d99e5aa3adaa25bfa98ac4dc4732731220d85632f5631ba35a851246,
  0x1c4dc4752e42a32785c7d75b27171427d887f98ac4dc4c3aba53c0cc93c4fa4445fb8910945a107459a27c4dc4720b85975498999fae677099cada99b06a756b769acc328728b0b6a937c49ca2c4ec4abedca331931596751c85835791f9d6a3e,
  0x13260d0c32937b2649285db5d85e9ac872b6ac4fada20b859c49ca2c4ec4a3b4ab5ac0c1cca3860810170857961c4fc49ca297aae4c4c787c930a185e27e924bac06a756b76c50c329ac872b6ac4fca6c4cbabbedca349209f85d9e02d9a2d98a,
  0x185c9e5bfaaa320cae58583180ac97096c95c06a756b768b08f795a
]

def certLeftp10 : ℕ := 0xca4c9cc99c96c94c8fc8ec7cc83c77c74c55c48c4dc06c21c13c36c34c13bb2c20becc0ac0ac0ac0ac07bf3bf1b96bebbe7b09bd3be1b1abafbe0bdfbddafdaf0aefb96bd0bccbc6bc5bbcbbabb9bb1b8eb9eb95af2b8eb8db03b16b14affb06afcaf2b35b33b32b28b1eb0db19b15b04af0b10b0eb0bae7b09b02ae7afcaedae893785bae0ae4acba548a586199dadf83ca20adcacda4c8d2381a411f71e60d038fa23acbad08d2a7e87fa97a4f80faacab24cca9cac3ab3a9da18a21a4f801ab0a81a7fa4f89ba1bab087daae800a52a26a6b7fb2e3ab8a22ab2ab0a5821ca4ea23a51039722a65ab1aaf183a77aa8aaa95a7ed8f2a8a8848d08f88f5a1d9e08d917586a7e3882a9a152a16a9ba91a158a5a9d8a1a52a21a4e32d9ab8c68c77c98a186b8bca7803e884a3f8a4868a633de0f813a9fe0e6a31a80a5598b8d7a61a76a03a6f86389f7b0884a27a3fa6da6ca6aa69a54a66a65a45a578a2a62971a5fa5da3e0e2a468d5a58a56a53a50a4e86d8e7a4b38d3e3927a15a3812f3648da8f48a1a3725ba2c29399da408ab8a38a0a378ad8a9a3189fa3ba39a27432a3290fa2898a0051522992be45c3999ac9aba22a208a4a178f28a11ba0778d89dd9dc8a00558d49dd8fd1e48f88f58f08f087289f9fc77794f0859611d38ad8a906c9e918a9e80218d78cd7508d794638d13c2121b78ba8ae9dc8a089276388786889f8859c89c79c68ab8aa8d69d09cd9cb8b78db9b79b69b59c289d9518f694f9568a88969b09378d88d59a68e28dd8db8da95898a99b98a8689808ef97787c9588a08f28a28c89288d586686b8a895194f88594a9348b08dc9378a58cd94293889d8b18ac9288a48a291b8b38dd8f48d88f18d78a38ef8ea8e78db8d98d68d589f8d48c28bf8ae8ac8aa8a78a38a089e89d89589388a88488087d87186f86786251c84f46444714384b00084903817283382f3bd2451d43be82110e3af3b63b03c23bd0a38190068168150a372b6286285d03b33af80709e0a335711b3b34131ad3c83613ab51730f3b03ab0a314575327c0007f42e52937f07ef0387e91792b24642d47950712cb7c47e00097537dd7dc7db2e122744f7d839e2497537d64ac4811710001480061aa7cc7c802f7c93427c474f0a53b63b43b33b01ac7be0035851747b71ab7b41041454df14a0073f306d7af0e10e00de4ae0a43bd3b01b162878717b7ad02d02a29d2ca2a572c0ed06a0df3d70003b43aa3af3ab6282b27bb06f7877535b303d03746414379b11900727c10d02713a1040ee4530f934c43f0951ac1aa79f79e1ab11510b0f70f64484b40280002d479679579410979343671e7927916287bb17b78727f17b06f14503b7872b306d21178b78a35f2d444e00819830e06c7832b31ad02a34d34613c1421b33333e251f77813b1ad77605b51c1ad76e3604cc17132d1ce0a40052ab00829801200402f2d02733da52a10a37a09f03427e3e704f00200508e34c2323a745e46115d0a41dc09a0a14bd17127a1444bb00404606f18f18e3252f93de27337f0025a40c50a10981425690b117507127c1780a175f3b123c3523b506d00a4824814801721792893ec7537870002b31ad10e24313d5bb4b634a16300843715715643316c0002ae1aa00824110741e1da37235709900656944a43516845051c27b17010e00800930523e0392b129f00014048848748948a3957563bc75502101809a7501d91d836436535374339509f49039d4760e547375107149816f09935225d23c3c83ad1783a627d1423c31102483d43b94af34d3a51d40f07460a409e0a12b37490bd0ba0a137935e49137e17034674600a3763eb00247f3990d63cc1f734f13c3e73c34b74b34af0a009f42a27e2523883640cd0a43b11dc2b306b07707632e03932203c13e3b730524819801d00402501229800037a26918a1b112732a31f46806f0680610051862f333f5865a31eb3691312520f03d93bf3a50033a74233fd23234c47e0a908e2923444555292b317610c0083883d220135411b1100fa3c73be3ac41640f4034581cb45235f3b71e61061ad06d73d2ed00943d47247447573c06b06805504631f3042f200135404e05b0612f830a31334973a0020851471271062270e53d33b839e39d0033ec42f41d4093f844743144c4434411ad73934708830e08a0870864cb34706b39534a47b1777867360d80d70d60d573217344244b17673027900372c00400029f2c60f812551c00600133a72313f72204104003f14271e14171d00503743c43b75223e7183a120f709
def certRightp10 : ℕ := 0xade004c9ac97c3517bc0fc89ae9bcec75b61c06b8eadebc1c20c37b93c26c1cc21c1cbebc11bb1c0ba9aa9caf2bf1becbe8be3bddae8b9abddb1aa8a872b83b96006af2951af2bc74cdbbdbbb320bb2b9f879b3fa3199d000b04b17afeb32b30b49b0bb04b34b0997993a94e94cb16b14afb89faf7afc8848bcb038c8afd006ae98b00a5ae4a97ae0ac3acbade87f00914017b178ad503886738387934e34b493aafaceacd009884aaeaaa98a06f037ac2a4f0718a7ac4a54a1ba5ba22a1d246a4ea82a80a509acab2a9dabc8d20a5a23aae4cd5680073c8a66a65ab1ab759ca65ab3a52070142a22ab2ab054a8a0a9f8618dc13ba03a9a8729518db8d8a210028f452f9ce13f8d5a9f51aaa0872882a7786303b8a2628a51a20a999ac8c5962342a91a89a7900013b89da638a5884a8a5c64b54c7a843768a2a81a7f867927a628d0937a72a71a150a589f98b98aa6ea5aa6b3c8a55a67a51a24a598d590ea61a60a5e12430ea3f8a4517a57a54a51a4f93a867a4c5965ca8a58a0a4332206b8f58d9a318a034ea3800998ba419508d7a31a159dd9dca30a37a3c1ae99d71fa33a2fa2ca27a2d20d51b52210b4998b0937a23a218f020e8d88d532645f8f495194f8ef44e8859de8bc58692fa039278a58a09669e91738aa17189b5838f69569488e724798441d8f08e51708a509e4924c75975639e29518aa8a206c37c93498a86789e8db9b79b68ac94f8a45be86a9cc9ca8f89c89c79c69c389f8af8ae8ab8aa8a90069b19ab9588d69a79a58b095a9378d999d99c98b8c82468a397890c8f48d59378a58840a08d78d486d95690a95089f94b9368b38dd8db8d89459435b289e8ea8f69299278ef91c8fd8f88da8d98f28a48d68d58eb8d48dc8da8d78a38a08678c38c08af8ad8ab8a88a48a189f88589689488b8850044130058708682107c41767dd7227dc1ac81632c2f217610810d42300934742a1aa31840f42341681642a3fd0a516e0094984484133fd40328941d4091433ac4034804bb4167f40003a133a42f7f432c40f4033f844b43c4527f427c32d30e0084307b771f7b478a44132710613f32320c0a110e43b0a54470710055b271f0a50a144b43d1ab2af3577cc7ad3611724531ac03642714334651d06b00341d41640f4090007870a435709923f27c1774b632c0713951ae4cd1ac1ab1a91a71a33f33a142f41d3f844844c43f17110d1074174254180083123401a54c07914b54b24033fd3f843179e44c44144b3a700133f73a72231331a1aa00000410b32631731371f31506d78717b27c1ac41f2b20071a31a51a91a71b11af10d45500310920d41e00400910f00020b51744743144c44244c44344244143c43b75200200851c17958742a71f03931739534c0a151c2474245830f00461763225624c652a24500527b17745151f27c06c33f14752b51c27510a14031620e31241610810742638a5c600010c2321ad42b38e5ca14129f00017147f37b5b710b10d51e10e3484811ad24675027c1ad3cc10644a13b24524345a5504c25c738b06a14148f48248117013d4870060022b31ad1421724b45b937d3b717027a2772752730980063945d043345545832d2ae1aa0090052483b710652121021320d20b71f20f3222b31ad06d00900402531458a58448117416f75300752371f00027c17214203c24055324403c31931500214227527327727978617700035510910b31417627927748458858417151c0a41790a103c4ae24114349139900617548038237c5be5b817a4b32b31ad5bc4b937f5c55bb39e37a5b75824b23461423eb00339535517516f17348d48317938817634a03927c2274cc06c2750714985be58b11b35a4c64b83d33b83a639d0033c25cb5bd38f3814931715b85853b10a113d13b45e00103b1421404b734a5ba55241a10a1071094170045913893132434c055e35423f45b45845313a24154f03d13f1412795883563803474c25bc4b309e0a13be3af5b637a27348547e00757f75300030e1ad10e0a42695c559012734e34c3484ba4b84b43b63b43b078734375337e5bb5864b627d09f34b03d24624923f24324514314113b13f13d45944f44b03800013f13d13b44c45045234d03707047b36035534b3773434c14b75b34af0a009f3c83bd3b33ab0a36287bb27f06f2b35d007147b32d17917517316f47a00206d35434700600027317517317116f49800617b78717814300a00030f10c72b00300531432152900803603936000546414113f13d14403d00523f13c00114503b0003422414ae008534

def expandp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2145 then sym :: acc else
      let shift := 12 * (sym - 2145)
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

def fp9 (x : Fin 5 → Bool) : Bool := (4243062784 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 3, by decide +kernel⟩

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
    ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp9 true 4
    depp9 nonconstant rotated
  rw [eqp9_true] at reduced
  have := lowerp10 4 reduced
  omega

def fp12 (x : Fin 4 → Bool) : Bool := (59616 : ℕ).testBit (tableIndex x)

def reorderp12 : Fin 4 → Fin 4 := ![1, 3, 2, 0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sameTablep12 : (fun x : Fin 4 → Bool => fp12 (x ∘ reorderp12)) = fp4 := by
  funext x
  revert x
  decide +kernel

theorem lowerp12 (s : ℕ) (h : HasCircuitSize 4 fp12 s) : 5 ≤ s := by
  have renamed := Rename.relabel_size reorderp12 fp12 s h
  rw [sameTablep12] at renamed
  exact lowerp4 s renamed

def fp11 (x : Fin 5 → Bool) : Bool := (4243127296 : ℕ).testBit (tableIndex x)

def permp11 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp11 (x : Fin 5 → Bool) : Bool := fp11 (x ∘ permp11)

theorem depp11 : ∃ x : Fin 5 → Bool,
    permutedp11 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp11 x :=
  ⟨wordInput 9, by decide +kernel⟩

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
    ⟨wordInput 5, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp11 false 4
    depp11 nonconstant rotated
  rw [eqp11_false] at reduced
  have := lowerp12 4 reduced
  omega

def fp8 (x : Fin 6 → Bool) : Bool := (18442516042619027456 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 10, by decide +kernel⟩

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
    · exact ⟨wordInput 19, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp11 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282346716142841921621590876000092160 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 37, by decide +kernel⟩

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
    · exact ⟨wordInput 22, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 22, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [14, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108056__k10

theorem PEqualNP.Outside.V_meta_108056__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346716142841921621590876000092160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346716142841921621590876000092160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108056__k10.upper, PEqualNP.Outside.V_meta_108056__k10.lowerp1⟩
