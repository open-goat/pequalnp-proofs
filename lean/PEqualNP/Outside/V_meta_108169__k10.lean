import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108169__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (59392 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x14c31410974574e700035234a346344b38039984363b372b074db361af164b351ab1601a315cb34db72b2982db6b3064809f643b2f5d05b23c93aa30e1b00a24cc9837351af74eb2f0a52b298200821125a20f25920d25820b25700021253497f,
  0x1b4fb4eb4db4cb4bb4a34230eb490071ad1db1a31bfb48dbe4c4624dbddbcb41b40b3fb3eb3ddbb0005c83c13ba3b23ae3ac3aa35830fb3c0a209e4ae98a6bf2b400bb3b1ae735dba786db9db8b3906b13c00513b0634494a844b4b113f07a44f,
  0x10005b23aadb9db8b3cdc0009b4fb4c24726024525f24325e24125db5614298d54a49db55465525b5436034330e1440379962ca246b532c82432c72412c623f2c500032d248b520c8140b510c713d0c613b0c5000b38b50060dbf03c6ec246009,
  0x1b2f37634227d1799a5006b63b62b611797041776ff1756fb276b6033627933227533027332f27b334dc8b2f7523593251415949a0dc7dc6dc5dc4dbfb5cdc3b52b50dc2b55b49b4a360dc134299d363b372b074d1acb5874c1a315cb34db7b57,
  0x1550272b6cb5913d6e013f6e21416e5b4a348142b6bb6a20fb6920f20e20d20d20b20c516411b680076abb6700340cdc930f00871e9b500fb6510f01010b00e10900d10700c000b6498d46552b14375000036114400903d9ad0d247a533070707,
  0x1176172b73070b72610b41b40b3f09f63adbb4c01bf4cb1f6dcb3acb71b70005b5913d6e013f6e21416e5b4a14213a03cb6f005b591416e413f6e113d6dfb4a14213a23f9ba29eb6edcab4f23f6deb6db4a354246242240b6b13b9b74b944c071,
  0x1dd7b83dd649815add5dd4b2f36127ab84dd37282ae9882ad7272ab7262a97252a77247876cd2b372adba0a41af9d157658e31bdd2b83dd1dd0b80dcfdceb7bdcdb78b5fdccb2fb7638d38635334227ab7517006c0709c36fcb74b5e179705b2f,
  0x1b9914417314316f1414955a9dde5ccb9db9cb305c0ddd376533b98000b9b3aa2b3ddcb71b9a0d417ab990cf16f0cc1730ce1710cd000b75b98163b363429a5b48dbeb35b44dbcb97b96b40b95ddb5bbb93b70ddab90dd9dd80707071af9d1b8b,
  0x1deb984bb9bb8bb7deabb6bb5bb4bb3bb2b36b48dbede9dbdbafb43baeb42badde8de7de6ba9de5de4de3de2000ba61aeba5ba40a19d7b510b2ba345f50ade11416e75622b3de0244ba29ba13b9b7dc2b4a35addf246ba1b6bba0597490130170,
  0x148c11d000393388bdcbdbdf8bd9df7175117bd8df6bd5bd4df5df406b590df3df2595335df1df0bc7bc6bc51ad1dbbc42b13dbb9ebc3defdeededde7b8bdecdccb93ba8b4a1aeba5b75bbebbdbbc08e13b08d4554dd1416e6bbb55828fba0b6a,
  0x132dbf4bf3bf2bf1bf0befe03dd2b83dd1dc8e02e01e00ba8dffdfedfddfcb4adfbdfa359be7178be6be506b9dd009be4be323f29bbe2be100035a354352248be00399dcbdf5120394fa5652b855e2a300035d35603c03abdebdd5aadf949714a,
  0x16e7c062432abc05e0bdc2bf6c02e0ab4a35f35d359be0ba4bffbfebfdbfc117e09bd5e089ddbdbe07e06bd2df4e05e04bcedf2b91deededde7decdccbf8df1df0b4a3592b3be7b75bf7be51a99de2abba0bf6deb9dc35331b58f576bde35bbf5,
  0x1b8fdecdccb4fe10e0f3592b3be71ad178be6bbec122409e4006c11e0e17513bbdac0ebd8c0dbd3baabcfb3fc0cc0bb89c0ac09bf8e0d55828f0003c23b63b43b22b31adddcc080392439e36e1e0c6df13b6deb591416e4b4aba4c07ba26e4245,
  0x19bb3569db5652b82409e4e14e13b91e18e17decdccba7e0f3592b3be71adb75bf7be506d9e5bfebfdbfc117e09bdbbd5df5df4df3df2c0cc1dc1c4be1bbc0ac1bc1a3524e85622b3de055c29e55a297e169e3e15c17e14c15e13e12de8de7e11,
  0x1b9a0a19d7b93b70b91deededdd81af9d1b8bdd7dd6dccdd3e1ae10000361be7c26c2503c7529e73d3bce38a588c1de1900048f3bec24c2306bc22006c21bdbc0fbd1c0ec20bd9bcdc0dbd7c1cc0bbd2c1fc1ebcec18b6d45408dc1d03751213a,
  0x1dcfb80e29e28e27e26e25ddee05e24e23e227bbc3ec3dc3cc3bc3ac39c382b39e83e9bcfc37c0cc36c0ae0dc35c34c33e15bdec22e21b83dd1dcf275c32c31c30c2fc2ec2dc2cc2bc2ae209e5c16c17b36e1fb9fe1e1a99dee1de1ce1bbbdc27,
  0x1b44dbcb40b70b913bbc50e2fc4dc4ce2ec49c48c479eb000c3f1acb84c46007b48dbeb44dbcb8bb40b70dbb0a362ee2de2cde562864ce2be2a1af6cdc4562bc44c43c42c41c40c3f1acb8409e7879eb9d11ae735b890002b20a47869e900ab72,
  0x1e2a2b36cec457869edc4662bc44c43c42c41c40c3f2b02aec3a1acc55c511a29eec54bfc13bbdabd7bd806c9e8bdbdf5e37e36df1e35e1fbc4bfab9ae34e12e33e32b8ce31dd7c46e30dcc000c3f2b02aec3a1acba5178c517869ed007b48dbe,
  0x164c7ba6a76296a03c763a4cb1f6c461a29eee3ae392b16cc1ad6cb27d6c81796c7c5dc5cc5bc5ac59c58c572aec56c517539ef00b2a73f62b53df2ab3d72ad3cd2a93cbbcebcabc61af6cdb8bbc5dbbbc4e130a362ebc1e38deeded62864ce2b,
  0x100039038c37717a176bdc1789f264d62264c30e412e3ae3ce39e2b71ee3be2a7526c1c457866c27ba6a76296503aa5c34af15c62bc44c43c42c41c400a51a39f152bb5003c9e7145c5e9efc573612aebe7c26c259f0532c4537764f7866c2626,
  0x10a26bae3ae39c5de2a7526c1c457866c2c5cc5bc5ac59c58c57c67b60707dd5dd41789f2b5fdccbf82b274ec66e43e421ad208b34db7c61c60e41e40e3fde41a39f100036127ac260a57ba9f3130170b9914417314316f141e3ee3de0852cb98,
  0x1b83b5fdd5dd4b2f27a03d1799f7b60707dd5dd41789f2e4ae49e48db7c60e411ad754bc0e3fb5cde4b5fdccb5be479f31a39f1dba78656946527ac2603a0a59f69f00a59f3e46e45e44c6771ee3bc572ae27ac267539f564c6296953c262ee2b,
  0x1b5ee52b50787c6ec6de519f532c499e50e4fe4ee4de46e45e3c71e9b5b92e12e33e32b8de4cdd7e4bc69c685bfb40b8cdd74ae163c671ac9ec000c3f343b8409e9fbdc7dc6dc5dc4dbfb5cdc3b52b50dc2b55b4a36032d1423429fa752070707,
  0x106b5b457e2d3e55000395376360343bdc27d9fdc54bfc13bbdabd7bd8bdbbd4bd3e5606b5b4bcfe36e55bcbe5427c9eebc62b1407c751ad207e1fe534ccc73c72c71c709fb3429fab9a1799f703cbdfc6f5276256a3b703619f0c53c520a59f6,
  0x164b4cc983b95ddb9fdbc71ad9ff2b1363b92b90dd9b8ce581b1e2ec779feb93b89b567876b4b5506f53200037636030e1aeba507003d343a00b305bf09f6434ae163e570a57540003c93aa3603430a203d1ad9ff9f7c76b2f03d1799fec28530,
  0x110ac80e5f47ae5eb6920d6d320b6d220f6d4b67e5dc8142a04adc9326c80e5c72ac52b3db8c7876b4b3f06f5324af164dba376c7f49553497fe5b496c78b67e5ae59c69c7a05a10cc7905910905810705700010ec78007b48dbeb44dbcb400a5,
  0x1318314c80a0b42951c21c41801b20c008c8fb6771fc8ee6431421020ec80107a0a02be6302541f44441d43b52222c52022700031a318e6200320fa096d7c8920d6d620b6d5b67c8821010da08468c87e6142545f10d6d8c7de5dc81e60dc9c82,
  0x19fdbc72b13631ad9ff1799fee58b5cb93b92e2de32e11ba9dd8037996039527c7dc7fb8bdd7b52c7cb89dc234299dc7b7876b4b56e6606f532b55000360c90376a0c00820d6d120b6d0e63a0a20fa0910da08e65e5de5fe5cc81dc9326c8231a,
  0x1e69b8cdecc7aba8de200941303d754c97b64b5430e0a51ada129f10a49bcdcb3ac0a2c96c7902cc8510d041c9541f445c94c93004c92a0be68c913211c431b1a3319198315182bb1e674bb5f54b95ecbae1aaa00b40b700a564b4cc983b95ddb,
  0x1e6fe6e9e7b4fb4a361c56c5103cc9d0ca14298d00032d144c9cdf8c20bd9e0900038ec9bddc16ee6d707b83dd5dd4b5fc76b2f070c9a5b6bd4e6c06b52cc99e6bc98498158000394377dc1070177a1398d1430ca465526e6a996361208b37c61,
  0x1b4a34324603c142a209f30a49f07bbe72412e50e4fe4ee4de46e3ce4471ee3b7526b2144dc7dc6dc5dc4000142447a1f6e7b6eb4f2436e62416e5000ba623e03cca1dc7dc6dc5dc44464a1e6a49d54b260ca0145e51c9fc9e34330ee71a1de70,
  0x124a211237c94c93e7352f47c527458000326c8231e212005a23588b78e19b77bc7bf82b13d15c73d206d589b4a48f3572b31ac17807038aa22e70e6fe6ea20247a1db4fc99e5d00030e03cca425fe1625e24125d54a4a1e6a49cb4fe10447a1f,
  0x1de3e764af16071f6c900030ec8ab40caa6d8210a08c7ce59c69ca973427d32d2b13d1b4a5c65921ac178ca808fe0c08e13b08d000b38140ca7004ca6ca5e7542e48a00032b329e62003a24c796d210da08e5ae5920a008c8500946dc95e7420f,
  0x1b72c750a5627dd027b345e80b7ee7fdcee7eb79b92bbfb78b3fe6dbdbb93b89dc8e6cb4adfbdfa328e7dbbeb6b176a3944241f02a31aa09c89c8fcabb67e5ae7cc7bca6e7be7ae7500031821010ac80329a30a24e79e78e77c27b3de12b8cdd7,
  0x14965af42f05259b350cab35f51ae844630beb6cbbbba0141cb92bbc04cafc01bdebf0bf4cb85985a6cb7cb6e085a1b83495145cb5cb4e83cb1e82176a39c07ba8de2e76c88dfbdfae81e7d10ccb0b6b003070a3a2bbcafc9dbf0360359b83cae,
  0x1b83bd4cb1e8ce8be82e8a06b5a1c99495145c88dfbdfae81e7de88003177a3ea3acc0e89c88dfbdfae81e7de8803800303ca3d0b245f50bcbfe87e86e85cbd00035addfb38cbc1581769d54995bb000b9b3aa39532d2b3cbbb71071a3b48acba,
  0x11aab7109ea42a3ccb8bf4bf3bf1befbede8ddd0dce00038e38835627e27a278274272ddcb73b3806b03938da416d320ccc26d220f6d4b6771fc8ee64b69cc10ba140b510b9461519bf05985a613d0b113b0b045e50f03ca3dcbcbf4cb8cb7cb6,
  0x1345e80dd0bb4b91e7edceb36b3fb5fbc5b9fe1ecc4c67bf8e1ce1bcc36236970005c5591b9b3bc3282b3b3cba5176c3806b09fa449e9ba82b372ab56c6203b4f3b48dbe355681c96b44dbc6249ecb91e2cde51ad1b0de4bafc67b40c573b8351,
  0x1389a489c306d577dd2b74b7fe95e94e25ddebd0bfae93bcce12e92e91e904be1bbb2f342cc61adc39cc5353a470071af1d2b34db7c964c261db57b91babdd8e8fdece8ee5d1ada12b5438a30e2ac2a81aa0a5a45323b83b72dcfdcdbfbbfa27b,
  0x1dcee07bc5e98e054c8c71cc9b9ca420a5a452ad3cd2a93cb6236975c73d2c96e12e33e17b8dc1ee8fe22ca7b93c9add6dcce97e96cbec7ccbdc7bca4b54e8130e2781aec26c38cc838aa49a4459057ecc7000b9b3bc3282b3b3cba5c39c3806b,
  0x1b7bb9fbf9c27ccd1ac73427d32c2773282733262b13d05925870a161acccb9338aa49e18b8ae22e99e82e8ee5db5432830e2781aec26c38cc8356a4a0071ad1e71a91e335aa3cccbbf4ccabf138ea41389a48bede8ddcf27b345e80dd0dcde7e,
  0x1071a3bbc0e3fdd7e30dcc179706b2f395b76cd4be832de620a400327ba501a331aa0b3191983151824bb5f54b95ecc91e68321e9eb48dbec96bb1e67e9dbaeb42b91de8de7e11b8fba93afc4ee9ce9bc47cd0c9fc8ee641aeccfb30a4fccee9a,
  0x16ecbe4be323f29bbde142a3cbe2be135732dbf0cb8bf4bf3bf2bf1b83befe03b72ea3e01b82ea2dfddcebdbe07e06e56e05e04e36b91deededea1ea0c52dd6dcce1ade2bcbe54b4a34227a1a9cd8c38cc8176a51a24cd7cd6e27e9fa17bdbcd5,
  0x1df3df2df1df0bc6c75e1fb9fbc4ea9e1cea8caa0a1a4fb49c96ca4ddadeededde7dd8cdcc53e8fea7e30dc8ea6e8ae76e5dca9e66cda10aea50a4a53a24ea4176a51e94e07e05e12e22e30e6cb4a34227a1a9e620a4bbecc800306ca52009247,
  0x1dbcb440003ba3b23ae3ac1adb38039ce0a13cdfc9aeafe43c66376a041aeb58160b34db7c61c96eaee69e12eade4cdd7e90e6ceaceabc810a4a53dc910aea5cdea3ccb8bf4b83ca8e8ce8beaacb6176a1706ca52bdb071a3bdd327ba50df5df4,
  0x106da57e05b39e12eb6ceeeb5eb4b3fb83b89e82e8ce8bcb1b2f1adb38eb3ce8003ce7ce6581bcdce5c1cc1fb41ce4b3fce3b89eb2bf8351a560003ba3b8eb0144bf703906da573b2ce2c0deb1c0b0003b8eb0c08351a56984bb5bb7bb6bb9bad,
  0x152d245c89c8fb83c9dcab27b34ee7cca6ec1e7be75328a4abeddd1e02e80e00dfee7edfcbfbddebbdbfae93ce7ec0ebfc96ebee23de7dd9ebdc52ebce22ebbe99dc8e52ebadc2e65eb9eb8e86eb7e66cbdcefc38ea5356a59a24ea4e94b78e07,
  0x131d319cf1c08cc827ba5ba24cd6cd727ab609e6356a59beedd1e02e80e00dfee7edfce07ec7e93ce7c27ebfebee23ec6dd9ec5ebce22ebbe99dc8e52ebadc2c7deb9eb8eb7e66cefec4ec33c8cf0bcdce5c1cc1fb6db6cc0545c504ec2325470,
  0x1cf6c9d27ba5bce7cf5ec0ebfecdca4524231b90de6de5eccc89dd7ebbc8f42002fe99dc8ecbcabba8dc2e65eb9e7cca6eb8e7be75318a30eb7c7ac81ec3b64cefec4329a5ccb9292ce3eca455ec9ec8b39baaceeeb5eb4decce2e8ac07cf2b4a,
  0x1a3032848342c04d106cff05342f48c009413c8153225421123752723653024fdc932a318e6200320fa5e24fc89531483c8f42c04d106cff02620d22641c43952043a213cfecfdc8ecfccfbcfac8c328210c80319a5ded3ed2ed1ed0e0eecfece,
  0x1ec3cefec427aa61ed3ed2ed1ed0e0eecfececf6c9dce7cf5ec0ebfecdca4524230b90de6de5ecc20c008dd7ebbc8f42002fe99dc8ecbcabba8dc2e65eb9eb8ec3eb7e66109a5f00027a210ec420ea606d120ccc26d0b67c7ce59cefc89109a5f,
  0x1eb5eb4ceedece8ac7dc07c97524231c8831827bcf1c8ac08cc800320fa62ed3ed2ed1ed0e0eecfececf6c9dce7ecd420030e6304d42d48353024f52423120ea60cf5caaed8ed7eb6dd9ec5ebced6ed5dd6ed4ebadc2c7deb9eb8329a5ceb7e66,
  0x123020c008c8f42002f106cffa5f20fa62319a5d329a5cec327aa61ed8c07ed7b90de6de5eccdd7ebbb89b52ebadc2e65eb9eb8eb7e66cefea5070a63cb9292ce3eca455ec9ec8ce2cf2ecd420030e6304d42d483329a2432aa5e53024fb39baa,
  0x1212210524a6728f5594ddca7ca1b59ba0c07b4a35addf350ba1b6bed915a4995bb178a3bc75c74ed8b39ccdeb5eb4ceecde070a63ed7e40e92dd9dd8ebcea7e90ecbe1ae96e5dcc1e66cefc80039a64cb9292ce3eca455ec9ec8ce2cf2ecd524,
  0x1eb6dd9ebde8fedcde3edbe5aeda10dcfad05d04ccfd031ecbc309eb305d14b2173d023aeb71d01a13cdfc9aeafe43c66376a041aeb581601ada12b34db7c61c96eaee69e12eade4cdd7e90e52e1ac99e5d000dc1d00231c8920d23020b22f000,
  0x1ee1bc72b1a70b4aedf59b599ee0cacb6b359a713f135d9df35e3fcb4aedf359246ba1b6b2b1a7003110acff03010702f000ce9d06cff03010702f42144d524a67e5fe5ce5ba23c9131d1aee6831f1b9321e9eedede9dbdbafb43d01edddeee32,
  0x15bb000395dc1d0e4efd0dce4246a72c062412b8ee3c05b59cafc00c01c02b4aedf5c9b7638d35f35d3593543211accac06bb6ba75d0c122d0bdf7000321cbbd0ad093db2b073427d335359a71b79ee2b4aedf5c9b7638dee0cacb6b06ba729df,
  0x1d1256dbc4eb1c36e19bc2b83eeaedddeededbaade5cb1b8bdd7ee9071533c7fcb2ee8cb5c52dd6d11d10ee7e6bee6e65d03ca9e66c9800035b3573511ac10a06bd0f177a7a001b5be4715a03d9fe178a3be23ee5edce90ecbe1ade2eacee4499,
  0x1e5aedaeeeca4d03ca9e66d173573212461acb7310a03cd0f48fa7c77220ea5fc86e5acc1c7bc85eede7ac94eecd1624314213dd0f320a7b6cf20a008cab20f24ac95eebe7452f47cc93e73d15d1449359a48f588df5df3df11a8b581ae4bdd13,
  0x14c61e5bf0d08bf4d1cd1bb83ef427b322c89b7db7bb79bf1c8fb78cf9ed2befcabdf9ed1c95eebe74bd117712ac93e73bcdc914c0e9ed1ad195c6d18a22c9aef3ef2ef1bc2ef0bf9bfaeeaeefe12e33e32de5e31dd7c07c52dd6dcce97dffedb,
  0x1320a7bef8ef7ef6b68eeaeefe12ef5de5c1e003a53e31dd7ca710b7802b2c48d22d21d206eae8aeacedac0a1410b33564f9d03e66eeee0d45f0b145a0a3d17246243d1fd1ed1d13da7d2b2be2c35b6fcb8be3e87bf3be1e85bd3c18bcf037a75,
  0x1003a53cabc1f10b77fe84b6d13abbca7def8ef7ef6d01efbe23efae31dd7e3006fd206ea1416e6bbbba8e96e5aedad03ca9e66d17246d1fd1ed1d243a81e9e1a31bfcc40003211b0d251a61a4d24b581c4cc4ef9d23e08a7a176006c2048fa7c,
  0x1de5e31dd7c07c52e90b49e1ae76f01f00eeeeffefed17ee0b73d29039a84a64e5fefd42846fd28007e64325c82070d1d004a83324bf1bc7ea0b77df9bf82b13c6bd1b4a48d3552b31ac0705c4a8257fce5b78bc7df92b13c6efcd24d27b68d26,
  0x1de5e31dd7e30dcccc0b49f05edbf01f00effefe039a84eeef04b73d2948da85a4010a004c95eedc85c93eecc94004a83c91d195c6d18a22f033241d9177121cd3321a7fcc4cc35c4a82c1bc1ade055c29ee16a81ef8ef7ef6d01f02ddae23e32,
  0x1c52f0ae97dc2e89f01f00f09c7aefed2ed2df04d1ec8010ba86a0610aa2fe5ba2331f1b94bf6065c23bd386577dd2e68c91f08f07f06d2c492d2bd2ad0c121cd3321a7fcc4ef9d23e08a72c9aef3ef2ef1bc2ef0bf9bfad01f02ddadeededde7,
  0x1edcdd6ea6e97dc2e89e65f01f00effefe000320ee0d1ec80a879de17713327b333d1cdfce9f58abc7592a2b2b13e7c1bc0ae6a78e5622b3de0e166e3e0c780bd2df3df1c9abc6d0e1ab1d9bc4ef2ef6f0cf02ddadeededde5ca1e31dd7f0bc07,
  0x1d2f490594e7bc8fcabca6e755953353595005612abf12e5fba0f11d14bf4f10bd7cb7e08a72b83f0fee8176a1c360525b5227ba50df5df4df3df2df1df0cc0bc6039a53caa10ba86c9aef3ef2ef1bc2ef0bf9bfaf0eeefe12e33e32f0debde8f,
  0x1bf7be51a9a8a009c34be4c33be2e15cb8d08f16bf3b79ee2b83b78cb1f15ee8e82f1406d59bb4fe10c9ab9ebf8ef1f1349213db4aedf5c9cd4327323d30d07142be5177a891cfcd31a51cbd1a0003231b0d251a61a24c2a8824552c470c89e7c,
  0x131cd31c92a87c9af1ae98ea9f19f0cf02ddadeededbaade5e31dd7e30dcce97f18e5ad0bd00f0048da85effefef04b73d29320a8b58fb78491131e6d172d0ca89e06bd0e05e04bccb91deee92decdccf17bcbbc8b4a38a327323d30d07174b73,
  0x1a8bef8f1ff1ee77deff0eeefe12e33f1debde8fedce90e6cf18e5aee4effefe48da85f0416ed29170a8cbdd58f06d56e49113148810d172d0ca89bd3c0ebcfc0d4c61e54bccadd32a8abd2bced1b4c2a88ef4f1c20ea5ff1bcc1c85eedc94eec,
  0x1cf3cc7d333889dabd4d0e06b5aaf24bc4ea9e77f23f02ddae23e17de5e31dd7e30e6cf18e5aee4effefe49714a48810bf22f21a0610aa24002f20e6831d1aee79e781aad321e3cf4ccbcf3ccad33f06e0858f49213a49113148810d172a74320,
  0x1f21d2dcdad3410ba9013d176a17bd8df5bd0df3bccc9adf1bc8d0ebc6c751ab1d9bc4e7ff0eeefe12e33ec6de5e31dd7e30f27eacf09ee4d2ed03f26f21f25cda10b06dc80a8f04542846f10aa24002f2031d1aee79e783241d9cd3cc4cf4cc3,
  0x1bccdf1bc8000f2a3ba2b3ddc16ec081a9a91d321e31ab1aeccbcf4ccacf3f06d3349213a48810d172006bd9177122d0bdf6e56e364c2a88d24d35f2931cd31c92a8fc9af1ae53f23f02ddadeedede17de5e31dd7e30f27f18e5aee4e60f28e7a,
  0x1177c08005a93004c95c85c93c94323a88321a7ff2ff2ef2dbeef2ced0489d3dd3cd3b1ae31cd31c92a2f1aad32a91f21c9af1ae53f23f02ddadeededde7f1debde8fedce90787d3ad39d38cfdd37d36cfca90f28e7acdad34f2ba17df5bd0df3,
  0x1e33e32eb6de5e31dd7cb4f0fcb3c52dd6f33f05f18e65c980a5d3fd3ecfca90d03f2bc7ae7ad161acd3403ca94a23d15d14f3231f119bd8df6bd5df5df4df3df2df1df01a8b581aeec8d33ee9d110004213c2f313baf302121b0d251a61a41a2,
  0x1f0fcb3c52dd6e8af18e65ee4c9810ba90effefef2bcdad34246a9535059a5af35f51a49714e4630beec113a9bbf12240a8cca8bd9cddbd7bdbdf5df4df3df2df1df0cc0bc6b83039a53caaf34d28d0e005a93c75e07bc4f1ee05deff0eeefe12,
  0x1cad177e8806d038003142a960c0e0c0b113b0b01410c1463522d0859a5af49714eec1f121430b445e50f03ca94d15f11bd8f10df5df4df3df2df1df0bc6b83caaf34d28d0e005a93c75e07bc4f1ee05deff0eeefe12e33e32eb6de5e31dd7cb4,
  0x1f1debde8fedcdd6ee7edbe5aee4effefef22d40b5d73e13f73d13d73c13b73b03cbdf51bd0859a5af23f29b49714ef39ec1f12b83be42412a3be3cb4cb1f0fc9ab5f5632b455f2a655d29fba8de2d15d14f32f38e76bd8df6cb7f37f36f35247,
  0x100035f35d3591ac03cd0f211a99a24efd42846f00032b329325ce9d4150f45f0b403c6ec142a96d15f11bd8f10df5df4df3df2df1df0bc6caa039a53e5ba93246a95b83cb3cb4f15cb1f2b10ba90c9af1ae07e1eea9e93ea8f3addadeededde7,
  0x1dccebade2e76ee4e6bc98d40f28e7acda177008246a9aa8cb6f2472a0e87be1e85e6aa75bf4f3c322f38bf1d09b7ee01e00bdbb79dfddfcbd1ea0bcdd0ed24f24ddee53e05e1bf0eddae23efae31dd7e30dc8f33f05eacee4f29ca4f3bf26c83,
  0x1323a9b3c8cf0bcdd09d24f3dce5cabc1fc18e84b6d03751213a9bb5652b8240a8ccc1211a99b49b68ca4d41cdccbab7fd08cd9becbf0d2fb81d1cd42dcddfddfcd10b83b78cb1ef8f24ddee53e05e1bf0eddae23efae31dd7cb3f15cb4c52dd6,
  0x1f40d251a4177bf7cc5b6b48da9d57fce5bd1c1abcdd0dd09d24d27f3fc95c93323a9be95f3eb9fe1ebf9e1bbc0ef5de4e90c9ae0f48938ac24247d251a416eeb3cc5005039a9cd0c12bc2048fa22b5ec1bf17d43b4a38a2b32471ac172b73ce8,
  0x1e0bc05e0ac02deba9cd08f16b79ee2e07ec7e93e12f42ee9b83e8bf41dd6de2d11d06cb1f17f40247d251a417716e142eb3cc503c00538aa9e324bf1354a75bd1d08f16bcdb79ee2d24e07e1ee05e1be12ef5de4b83e8bf41dd6cb1f17320121,
  0x1cc1211a99246a9aed7b68cdcd41f16d08d42cbab7ff44b83d10dfee7edcecb1b78d0ef24ddee53e05e1beeaeefe12dedde5e31dd7e8bf41e30e82ebaf43e6bc7be76d40f28e7ac98f22d45a223564f8f13d43f1cc87e61c94f3248da9dd44c06,
  0x1e79e78323a88c07ed7befbedcdcb74f49e02e80dd0f48f47e26f46ea03241d9d0ecd3c75e07e1ed1ac74c15e05bc3e1bd19eeaeefe12e33e32de5ccce31dd7e30dc8ea6e1ade2edbe5aee4efff45f3bf22d46a8832212ad1948e5865c6d18a9e,
  0x1e53e05e1beeab92e12ef5f4ee8fedcdd6dccebade2eacee4d27f26f4df4cd26cdad0f107aa1009b6fbe32472b5be4e87be1be2e85e6aa75cb8bf3bd3bcf4c61e5bf4f16d08f3c322f4bd1bbcdef4d24c89d27c8ff3fcc1eebe74c95e73c93f4a,
  0x1f1ae07f1ee05f53ddae23b8aedcdd6dccebade2e76f01eabe7af4df4ccda10ad0faa2b5d09ee0bc054594efe0ac02deb4f1d0d246a85bdebf4f16d08f3c322bf1efcd24b49f14ca4beecdcb74d09b72f52f51e29f50dfee7edcef4fef8f24dde,
  0x1ddee53e05e1beeaeefe12e33de7de5e31dd7e30e82ebade2e76f01eabe7af4df4cf2210aaa3005cbee0bc05de1e0ac02deb4fad43246a85bded1cbf0d08f3c32bf1c426d47c8baa1b49bf2f14ca4e03cdcb74f49e02e80dd0f48f47e26f46ea0,
  0x11d9e7fc96ddabbfebddd7cdce30c9ce8aeac27b333ee4f09f26d2e000595361176d49037c80aa42c232ba98f55d48d08c9df3ca50328a39bd0bccbc8bf6deba53bd3e37f54e35bbdcaae5baa2ed7cdcb72f52f51e29f50dfee7edcef4fef8f24,
  0x1c03c02c01bdec00d1cbf0d08f3c32bd35004c92aa4ed7bf2f14cdcbeed42dd1d10e02e80dd0b98dfee7edcec9ab78f1ae07f1ee05f53ddae23b8aedcdd6dccebade2eacc84ee4d2df26f4df4c10aaa3f22037aa5500bbdec2d0edd3c9dc751ab,
  0x146af56246a842412a3c33c18cdcf14d42befe03d10ed1b98d45e02e80dd0dfee7edcec9ab78f1ae07e1eea9e93ea8d03f4cc84d2ed2d10aaa3037aa5d01eefe12e33b8eebde8fedcdd6dccebade2eacee4f26c69d4b0a5de1c06d43c05c04d4a,
  0x1e08aa7eee17111ebfbf59ec7f58e24deee92f57e99dccb59c0ce0f35bcc6d4ebe613e09fce848daa833fbf3b83befb72ea3f51b82c9adc8dfeee2b2fb76d4d35b27a176d0acc5aa71d91aad321e3ccbccac37c36b83c0a27b333d4cf09f25e5b,
  0x1ea6c0cc52e8ac0aee6d4cc7af5bd2ed51f2500027a247176d49ec4aaa1b0c1ecf4ca7cf3141819d33cf548810ceb6170006b3fbdac9ae90c97bd8f5acc6d4f17416e144bf7ce806daa91b0cf4c1ecf3ca7d3314181848810b16eb9913bcf5bd8,
  0x1299d0dd43d4c31e458f29d35d1b004c92aaabfbbfaebede8f60ea7e99dccf5fe8aee4e5ee60526237c99c7af5bd2df5e27a17610bbbed1d247aab006e95494d53e20aa9d0bdf748daa8c0545c504ec2f09f59f5df58e1bca0bc0e33f5ced5e90,
  0x1dceb78b6f06d9e5f0b141cb9aabc07e07f5db49e05e1bca4e12ded03dd62d61d60d5fc3ef64d5dd5cf63c6ec6dd59d36f62d56f6127a10bbbed1d176aacdf8bd9d0bbd8df6e08a473524e8bdbbd1bd2bd3bcdbcebcfc1cc1dc0cc1ac1bc0a55a,
  0x1cbdbdec22f13d35f4acbaf44496d63d53e20a57b83e8bf41176aacc07e14ddeb49e13e93ca4e12dedeb6cdcea7c7db89e82f5ff67dc2f66f65c84efff5bd2d00027ad49c90039aad6e3c35cbfc34ba3c33cbdc22b83beeed1e02e80dd0dfee7e,
  0x1c02debaaded7cdcf6cf6bf6ae1de34ddadeededea1f69e90ea6f68e8af66f65e5ee60efff5bd2d000d49c9027aaaf9e6babb78b3f06d59bb83b89e8249213df13cb3f41f5a357327323cc62761adbbe177aae6e3cbfc35f0b2472a7c34e86c33,
  0x1f5e42b42827b24709fd34037ab0df8bd9d0bbd8df6e08a473524e655a29931e458177aaeb825949a0526237bdbdf5e37e36c0cc1dc1c35a50a3564f83544efd4cd43d0dd1bd35f29f4af72f71f70f6ff6ec06d4aee32412b8c05c00f55c01f6d,
  0x1eecf563212a0f74dcaf73f2ff2ef2dbeef2cb62b61b6327d311cf2d113514dbb68f71455090d41c06ca0cd5c03f6fc04f6ec05cdcd0ec00f55c01f6dc02d65c75f6bf6ac74c15e34ddae23e32628c77706e90f5fe8ad06ee4e76107043efff5b,
  0x159633df25e5bab141c027e6aab0ca0f79d64f78decf5fe8af77ee4e76efff5b42a04ad2ef5e27bd49d34247ab2a1ece3247292eb2ecabb8ec8b39baaceaf76f75b3fce2b89cf2e8ac07d11b4a42141d27bcf1c08cc8005ab1004cc1c95eedc93,
  0x1a3cbb2f73ccbf2fccaf2ef06f2de21f2ced0e0eecff80e15b6fca7f0b141cb9ab2c07ed7cd5cdcd0ed65c75f6bf6ac744cad70c71d6ff7ff7ef7dd68d67c77706b89f7cf7bde2ee6c7af5bf7a00027bd4900806dab362ac0cccac0a38e59cd4c,
  0x158859633d59232bd1bd35b68befe03d41b74cd7b7fcd6becf82173d78d77d76c2cc2bc2ae20ab3c83cd527aaafe5ec84d2ded7cdcf6cf6bddef6ae1de1ce1bddadeededea110fd75d5fd22d21d5dd5cf63d74c6cd73d36f62f81f6109fc90d71,
  0x135a50add6d4cb2f45fcc6247c23cc5037327ab682eb74b78cd5c9ab5ee6c27d311c99cf2f7a00035031d30e276274272247172b73141c3827bab5005ee3c0514182ec00c01c02d4acc0cbcbb4ef9cf0590c8246127d33ebdef83f08f07c3738a,
  0x1c00f55c01f6db49cc0ca4e02e80dd0cdcdfee7edcef6cc17f87f5df86e77e93f85e12ef5d06e22c7de99dc8ea6f68e8af66f65d7132cf81f6109ff84d7933fbf3b8349213dcb3176aa7b7ee80dd0e27e26e25ddebd3bfae93bcfe12e33c0cb3f,
  0x170027800ab7ef51e29ea2f47e26e25ddee05e24e23e22b89e82b2fcc6f8827cab8b60324f38bf1efcc1c3544efd09d0dd27424d7acffa5f21124b20f24a52f47c327ab627bab53514db455090f72ce4c06c05c02d11f4af6ef6fd4aee32412b8,
  0x1dccf5fe8aee6d79c7af5bd51d7b09ff8427aabb3c8bcdcf0c1cce5d173bcc24c2306b355abad1256dc0deb1eceee9cf6d11f4acbaf44e94e25ddee05e24e23f57e30d00d06c7bba8c7defff5b7536c8c9800027d24709fcc5d1d177ab99bf177,
  0x12b327b247c2306b039321abd3e9c37bcfc36c0c35aa3cc22355aba00049348f48d3c2f312b31ad144bf706b03927dabc3e9c37bcfc36c0c35aa3cc22355aba492d2bd7dd7cd0cab9f89e28f3ee07ec7e93ca0b91deededf60e22cdb27cab8e99,
  0x1d1d27babf618c1dcccc1b38a588d4359232bf1cc87e61c94321abdb68e03d41b74cd7b7fcd6becf82ea2f47e26e25ddee05e24e23e32e22cd5e99dccf7bee4e76d71efff5bd7927aabbf5e09ff84247abe60fc1ccc7c1acf0d0d590322d173bc,
  0x1ef4e0dc89c35be3eebe74b6fbe1c8fe73e87e85bb4ef9cf0590322d27f3fc95c9332332bbf2b68e21d41b74cd7b7fcd6becf82b81dfee7edcef8cddef8be93ca4e12e33f60ea7cd5c9ae90f5fe1af43f8ae65d71efff5bf7ad1738a24609fcc5,
  0x1f4431d110176006c2048f58848956de19eb127cab827babfecff80ca7b7fe95ca1b7af3ef8cddebd2f8be93bceca4e12dedbaacdcd06e22cdbf69e90ea6f68e8aee4c1dc97d79247abeefff5bd1709ff84357ac047c32733dbf3bd3bcfc0cc0a,
  0x132227ab60324f38bf1efcc1cc1fb6d424d7acff76ab6cbbbc35c34c33247abee86bdecbd357ac0b7eb80b82b79ee2c07e14ddeb49e13e93ebee23f60e22cdbc7db89e82f5ff67dc2f66f65d71efff5bd7900009ff8448dac1000d4100544ecba,
  0x1eb1ee9d11f4acbaf44ecff80f8ecb9abbd79b83cb3cb1176006d0b48dac1c07ed7e02e80e00cdcdfee7edfcf6cddef86e93b92e12f8dd06e2210fd75d5fc3ef64d5dd5cf63d74d59d36f62f81f6109fc9006cac2000d41005460cd7cd6f82321,
  0x1f9027dac832dcddbd2bcec1d0003beeb0c08357ac7004d71ca9c95009464c85b9ac93c94177121f563212a0f74dca179123f730a5614bc0e3ff2fdd7f2ec7de90f2dd51bf8e0300045f45b4594573c2f313ba2b3f8f1adc08037005175ac656d,
  0x1e45e3cf937526b1e4403abba4de0374dd00055945503c350acc3c8bcd388581c1cce53544efd0dd27f3fc95c93f56f74f71f924dd351a56cf6d4abdec17f91cc0c15e34357ac7039a57e12dedde7f57d11b89b59f77bf87536c80002b3cf1eb3,
  0x1489d3dd3cd3bd7facebaadecdc8f17cf6b4a31d2b327cf8fcf1bbef90176acfac6deb4f9bb3d19cccd2cf03b62b63b61f72f71f70f92accbace32f94e90de2e0f5592b327cf8f1adb75bf7f90350ace9f30a49f07bbe72412e50e4fe4ee4de46,
  0x11adddcb38c08039ad32b82409dfcafdebec9ec8ce2cf227a9e5f8ecb9acfd8027dac8c17f91e77e38e23f57d11b89b59f77c9ac07bf8f40212cf110ee88f90ad170027800acb1cb5f41b5fb2f27c070d8000acf7f96ed127b310c21f9558d56f,
  0x1de8de7f57213cfed75d5fd22d82d5cf63d74d59d36f62f81f61c90f97a98f6ef6f246d812b8f6df55cc0f79f6bf6ac15e34ddae23decf05b4a465cf1eb3003038ad4a3cbb2f73ccbf2fccaf2ef06f2de21f2ced0e0eecff800004553c2f31f30,
  0x1efff5bbefe0300027ccc5008175ad782e27a00acf7f96b78dd1e6db63b62b61f9827ff64c3ccd0c9fc9e38ec9b37630e27c247070141ad63d3d2cbcebeec1db743564f9b62b63b61d44f92ad3d80cf5038ad4e5bad1ed706cac2d71f79d64b92,
  0x133d32332b32132227a00af96002f2031d2925594ddf8ead6ed9b6acc0f38cbcbf3bf2bf1b49cdcbd3f83bd2bb4df4bb8dead86d42d85de9d84b45f99d83bafbaeb97d10b40bace32eb6ba9b8cd06b98dd7e65cf7f98dd6c9cf68e8af66f65f97,
  0x1345b7bb9ff9ef9d35d5125652bb329a9832aadb324ad9dcbb9b2b3d4ece9f9a00327badc34eb79392f9cf9b35f51bf39dcb2b327bd4ef9a32aadb333b7db9e5c86244c51db359500ec20003c12b327bd4ef9a324ad9a07210a67e5c52544d327,
  0x1276d8b2e858955b5855492736f34840f94800e7b5fb2f38037cc3a278cc516fadf1271709bfdf748f58848d57f7876b5592329590320071533d10b98000d8addc17417206b279ade33bbf3278d896f82756f72736f649213ab5ff5ac3acc5f9f,
  0x1bd0bb83833a738139cbb737d386deabb6bb5d86d42bb1d85d84bb0f99dbdd83baf5bf5f65bd5edb435b95dbbaeb42badb97d10b40e12e33e32eb6e11b8fba9b8edd8d06b98dd7c7df98dd6f7cf68e8af66f65f9732cf81f6127cc9006bae02fb,
  0x1df5bd0fa2d85d84d83fa1b40de8fa0dd7f98b89dccf7bd00c97c7af5bf97000c9027cae130458b564276d8b6f52736f4486103170d8cadf279adef9f27badc002f2031d2925594ddf8ead6175ad7ed9b6adeb984b49cdcbb2df5bb3bd1bb4bb9,
  0x1ddf352350f8fb38b6b005ae3a0b31b1073190fe3150ece5ba2331f119d15f3248756548555c48154abd5bd8d14176a17b67b5ef67f6516f0d5f5bbd6bd747d538000cd4be838438238037e37c37a37817800806dae20d516ea1747d538e08ae0,
  0x1de6de5ee5e91f0ac52e8af66c97c7af5bc69070ae9347b7bb9ff9ef9dd02eb0d8735cae86245c93dd38d5905953354c51db0003c1eb0d87358ae7a233212a03272b5dca56350ace4f5631f299f7455b4e6f72d44f70f924ddcf6d1100042135a,
  0x137d386dea37b37be5adeb984b49bb15c15ffbafb455bf5f65bd5ed5bb5e45b95dbbae5b75d2e11ba9cdcc9cc7bca9d4227cae1bd1bd2bb7bb3bd3bb6bb9fa2bb5bd0b35d86f99d84fa3d85b42b44fa1badd83b96b970a0d8dad5b91deededde7,
  0x148e58dbd2bb3b35d84bb0b96b40b95e40dedee5decddba77c52d00f27c97d4bf26070ae9000d8ef9c3935abf9b59b35035f51bf3932ba98d28d48bf6358ae7005ae3d66ed9caf35cae8e9fae2d06b67b6abb2c0ebb8bb43833a738139c37f391,
  0x107a44f4c255227d31643741b021415012c04c8610d05010b04fc0142d489c7dd66d51caffa935234a344247b3810603735daed4095d0648b393955b4ba8e57cedfa8fa7e557536c8b92628fa6fa5fa4ce1d87360aeb0d047a5331769d517912c,
  0x15d064827daebe57361524d93fabbd1bd3b5fdccc7db39e8abb7bb9bb5ca5d51cedfa8fa7c97f99b43d85b44badfaaddadeeb41e2cb8d628fa6fa5fa4d4ebe6f9a32aaee06313ab5d0974574e64494a755a29954c26831e45b31041c42303513f,
  0x1ca0ba8de20394a0c7dbb7bb3d86b3dcedfa8fa7c9754a261d51fa3d85b97ddadeededde7dd9dd8e8ffb0faffaed7bd4fd8703caef6fb27600ab74fadbdbb79392f9cf9b35f51be80e7eb9ff9ef9d35daedf39f9fc9afac0715bbcae4985b3c75,
  0x135d5125652bbec255227dcbede1329489325477316437d4342c04d42804341b02032246d42703ecab10d05510b054109053f9f0715bb42f492faccae4985b3c755d064832aaee389d9561109f64327daebe57361524fb1bd3e82cc0c78c53b39,
  0x1fb22b30a406a27caf40d516ea1747d538bd4dccc9af5afb217606a070af3ad0d96d8eb2f27c177af2a1fdbf143750fa934203daf000afadbdbb79392f9cb82f9b35f51ab7d4630beb9e5c898a13ab5107ae80e7eb9ff9e35950044f4c2ba3f9d,
  0x135234a34634432c240e71af7c2852fd96fb4176af51799a527caf4b7730ed90fa4d50fb23763422b30a406aaf6af3b9ab5e3c4d99d98fb3fa6fa5fa4d50fb22b31780a406a176af59d5179746070af3b5e177af23c4d99d98fb3fa6fa5fa4d50,
  0x1bde35cae8360aebbb7b42b44bad06aaf6d92bd2bd3fa2bd0b35da003daf0c53c78b39ba8dffbb3d86b3db3ec7dcedfa8fa7c97d84fa3d85fa1d83b96b97c981a3d9ffb6d9ed9dc50e2fd9cfb3fa6fa5fa4d9b177af8984fb5de2d93ca0b4a361,
  0x1e8ffb0faffaeb2fdb9db827c1760a006b070afae70e6fe6e9d7247aef06aaf6bd0fa2d83bd2d84bd3d85fa1177af8b3503daf0c53b39e1ad86b3db3eceafb9f75c97b96b97c96e2dec6dd8dd7e4bfb8fb7da1e70b4ee6e9d7247af7bb6bb9bb5,
  0x10a471fafc364d105b299a1af755b980a49d5179746070afab5eb39bc0e3fe8ffb0faffaeb2fdb9db81760a006b27cafba02c7dfbbf7a32c35727a00afbaea3f51e95caeb79f47f3ec75e07f1ee05f53dc0e58c7fd10b98dc8b39c9ab92e12e3f,
  0x1b7afb5d93ca0c9d1ab205facd92fbce9559c35a71fafc03d9adf3ef6cdded64e05f53dc0e58c7fd10b3927cafbb98ceacecf75f27de2cebda1c97b92e12e33e323abda3e2efa6fa5fa4d4f06b178afd9f0e45e50e4fe4ee4de46623fa5fa4361,
  0x14032a94022a74015d14072b074db373619f31af7552b2982da4db6d8dafe177751c76070a14ba8da17536c7e4cdd7e4bfb8fb7fbd49b32c205c781aa9d2c7dc7671fafcba8d650a5627c97d64f85f42e4bfb8fb717909fafeabcbefbedf03b7f,
  0x120835a1e63561d03541c5b3703d754de2c97c614c662f4c261d4c0614b57f78e32b8cb3fe4bfb8fb7fc1009fc0fbfb4f142a20b4a34303c246b025095632b4fbeb50b59b55ca0b4a36035b326e71b010d347b5343763645b299a2afda54042ab,
  0x1ba8de2c27fc3da1fbdfc1d51f78e32eb63abfb3fa6fa5fa4d4e070b05bdd5b306d52fda6fb430ed90fa439537632cbdc177b04004c85c9542546542746e32029f3222a655c4ee55e4f7fbe10d04b10b04ab50fc2c7dca0326b01d51246b02361,
  0x1dede17dd7e4bfb8fb7be6b079d51777513c4d99d98fb3fa6fa5fa42b3cbb0a4fc41d13564f9d19cccd2cf03b63b61b62d44ce3cf5455ad3e08afd177b04b355b35be4ae1633424a0c18ca003d9ad54a261d9ad93c75d65d92c52dccc74d64c78,
  0x1c75fc4c52b5ee6cde2c97c74d64ea8da1fbdfc1b92e12dedeb60a3c4afa6fa5fa4da76e823e009b4dfbfb4f000ba6143b082b8caf2409dfdebad3e08afdf8ecb9b05c07fc4f79c17f91c52dccb50d64c15e34ba8de2c27c97da1fbdfc1ddadee,
  0x1dddc53d01c9ac7d37652fb5e0a5627bc4b59fc5fb4da0ca1c07bf8bc2da7edddeededefadd8e8ffb0faffaef40be017714206db6b09fb0a9dfbdedeba57357ac7e085b3da6da0176b0732dda9da8cfdafcf6bcdcb50143b08247b05d65d52e77,
  0x1b8de4cdd7e4bfb8fc8fc727d246ba1c120a5b0cb532c82432c72412c623f2c5000248246568b0bbbc79613b79510ccff03a424464bbb321a7410b040ba0bd61730ce1710cd10703e42646dcb8d14ca8fc6bd7eaadf5e37e36df1e35b3e4af5be,
  0x1b0ad64ea8c53d010a5b0c0a15c02ad35f2ab35e2a935dddd37652ffb4fabc9ac7dde2fc5da0bf8da7eefe12e33e32de5e4cdd7e4bfb8fc855b2b3be0177ba406db0d001b5be4735a59d5b7eafc62568b0bb50b34db7b4fde2c61da4b57fc9dda,
  0x1b97b40d01dc02af3612ad4042ab4032a94022a7401e58c7ffca37752d3955b3e9fb0dda6d92fbc57f2d2b77fc5da0343a20bf8fc9ddae18b8fde5e4cdd7e4bfb8fc855b2b3be0177ba4b0ea3cf11fc6eaadf5e37e36df1e35c181ab205bc4037,
  0x1b47d1a355681fa36249ecfcbd01b40da7edde183b3c4ffcce2efa6fa5fa434332c09e0a4b11c285b806b5abf24ea9dda628fa6fa5fa459c59a4982b3bdc09fb10205d6409eb305bf4ae161b923abfb3fa6fa5fa432c0a4fcb007b47d1ab3efa3,
  0x133e58f31a35f52235b5103534ec4620c1f72f70c06e5513b73b13d73c13f73d342af036152bda603cb0ed9255a297c78b6eb50c7db77dc2fc5da0bf8da7edddeefa0e4cdd7e4bfb8fc8d3024224017714223eb129e9ba82b372ab56c6203b4f3,
  0x1deededde7de5e4cdd7e4bfb8fc8142cd8fd39e90a5982b2fdaac7904aca6ca510d037fc2fd2faa42345c32613cfd1fd031e11849259de3dfcf48a579e0857538e1e83861bcc66fcee48db7da4fcdc604c662f4be60bdb6b1109fb1059b350597,
  0x1fd3f23c981adfd6f7ff7ef7ddabc4ee9ce9be72fd5fd4c25bbe177b18a02fbbc7d32c157c98176a91bdbefce35b3e4af5beddd3769fd4985b8e085b4e55bc7fc41799fe342af02b140736152bbfbc75c53daadccb50bc4e8ad01ea9bc2fc9dda,
  0x1f7ff7ef7ddafdaec4ee9ce9be72fd5fd4c25bbe1aab1903e106c7977fe8442646d10d79513ab516e213d6e0d14240b0abd7cc0cbcf11fc6eaabd3e56df3f54e54bd4bc606b5b3fcbda6d92c75c53c78da0c9adaab77ca1c07bc4c7dba8de2c74,
  0x1b19568b0b1abb1ab4fd64fd3fd7b50ba8de2b92b3fe4bfb8fc8db0cd8b1ba02fbbc7d32cb0f0a575371f6c9fa94cd1abb1aa02c7dfbbf7a32c35727a9debbdcaee9fa91177b18bdbefce35bfbc75c53c9adaadccbc4ba8c74fd3bfaf231adfd6,
  0x1cdfbc7c9afcee4ab3be49e48db7dccda4fcdc60e41e8a0a4b1cda7edde23fd9fd8e9be72fd5fd4ba4b1d18a1a6007b3eb43d1abb0b970a0d8db1bc53daaba8d01da7edde183b3e2fd9cfd8e9be72fd5fd4c25b1c525cc0e479d2c76178b06070,
  0x1b1fb122436e62416e523f6e4cdfc9ae4ae49e48db7da4c60e41daadcc0a4b1cba8fc9e12eade4cdd7e4bfb8fc8db0141b1ebbc79613f79713b795b65ca5efdca6faa428476fd2fd0325134fd1fcfe3ee3de0852d57f2d2343a20ca1c07c7dc98,
  0x179713b795b65ca5efdca6faa428476fd2fd0325134fd1fcfe3ee3de0856c58d3113514e3ca73841b14bc602141b1e03cb1dc7dc98cdfbc7c9afcee4ab3be49e48db7da4fcd4c9db2db1b31b1cdcce8afc9e12f8d3adfdae2efa6fa5fa4db0752,
  0x138c27d24717703c06db22b5d73e13f73d13d73c13b73b2452c82432c72412c623f2c5d93fabfdb246b1fb59db3fa914203db219f30a49eee50e4fe4ee4de44e3ae392b16cc27d6c81796c771ee3bda7eddb8d0a3c4afa6fa5fa4db379613cb51,
  0x14c0614bc7fddc62c7db34db7d51b57b5ee6cfdceefe12e33e32dd8e8ffb0faffaed7bc5503c0a5b2359d59733e49313c35bb0132748042a04bb65ca5efdca6faa428476fd2fd036135a325134fd1fcf59d5b7e3ee3dfdbdb3fa939439239038f,
  0x16a3361524debdb4693357687355681d93fabfdbca0de2db3d8ed7b03cfde12a32346ec87e6142546532012110d04b10b04afc232613c48e58648c57d492598e9fb22cdfeaffcec6638e1e8c6538a1d23881c7c63c61fcdc604c662fc5f4c261d,
  0x127d1aa142178b26324354a3cca8cb8cb7cddcb6fb536035959c5b8e085b3da6df5e37e36df1e35f1fe7fc46d01c530a5b23c9ad96da0d93fabfdbfde246b1f03db21daa06fc3cd74e51db5fd6f7ff7ef7ddabfcce2efa6fa5fa41aa142177b25,
  0x1bee356a41dd1b81e01b7efb5360359facb7cdfdb79caee9fa91bdbbfbddec75bfae93fc4df5e37e36df1e35bc4e7fc46d01c530a5b23177b25d93fabfdbfde246b1f03db21daa27ff64c3cd74e51db5fd6f7ff7ef7ddafdaefcce2efa6fa5fa4,
  0x1fc23222a632029f326b0155e4f755c4ee35a13e35612c354123fbe49259f48e58d48c5843619d2bd3e56c76bcfe36b3dbcbe544af15fbc6c7dbc4d51070a14bc2daaf05fdcedde33e323adfdae2efa6fa5fa4465247cad1a417903c09fb27a22,
  0x1fddc62fdfda4b571a5b29ba8fdcedd3adfdae2efa6fa5fa40a5b2aa6cb3d4af15dbc0b8e3abfb3fa6fa5fa41a5b29007fdfdb69ec09fb27fdeda7edd3adfdae2efa6fa5fa4465247cad17903c1a4b28004c95c8510d04b10b04a42746e425465,
  0x1d16b2cdb43e73573d13553c6c18bcfe36d9abcbe54360407bc62b0734bc427db26ef6179b28c46d93fcbd92fbcb50d51ca0fdec530a5b2a1a5b29daaba8de2db3fc9ddae33e323adcd2e2efa6fa5fa4e71b2b6ec246b0803d750142b26bc7c9a,
  0x1750142b2103cb2b246b2cfa9b2eb1f143b08db3
]

def certLeftp4 : ℕ := 0xb33b24c64da7d51da3d9cc4bb5edacd8fba6b1748814614f5ad1ff642cd2b0fb94c96b4ab3acb6c98b06c97480b03b4db4bb5aaffc7d49bb72cebd8eda2d6cd9a0d1c4a378d92c67d94b64b7e357c78491d91cebceaca3d90b66bb03705c9b8dadd6361f163f1fc037611d80ad5cf8c10b3f6c0455d52005212d7ebaabfbbfac99becc38b9fbfab92008bb3333cfac1ed6dd6bd69c9cba86c6d65bacd06ceccee4f8bb40b3ce40972c2d48bf6bfbc16d64c9ac7cba8d00c97d21d5ad57d54cdcc52c9ed52b3fd4bd50bd3bcfb3f2a751bbcbc27b7eb80d10b78c53d03d46bd1d41d42b79b7bb98d45d2fd00b3fcb42b3cabb7cd26cced03c962c2320393be9356c9ab491223bc2b3cc3cc7d23b74a923be461c7aba8c68a06bfbd01ccfa8e44ebc4c74b8e469c86c75bc2c99bf8d1ccb5a2212ba3eca8cddcb2c27b8ed0177fb7746fd19ccc59bba7d07b74c96d00c7bca9d03045bcdb92b8ecc7d0ec75c74b4124abc4b9ebfbbc1b9211f23c461241d01110cb3d06c99b8ac7bc04b7dbf0d075cdb47b91c52b67d00a66ce0ca4ccdc9ab52cf9cf7b74c11c0dc0944dcdcc9c4dfbb8cf3bfab90c52c80a5a2ada24c27b49b91c53b8acdbba8c7cc7bca9baacecceacb04de312ce120ac5fb8dc7cc7acb7bfac27cdbc9cc80cd9b7eb79b3fc9ac28cd3b43c4bcd1b80b89b9eba8c99b81bebbc1b90c9ab5eb8ac99b74cb2cb3b59c99bbe09bba34f076acb2b77328becbc2bebcac24e482c681fa1efbc3c7d48123f46aca2247b4cb4e142a17ba80d0bdfb921e5b45c7ac7dc8cc8bc8ac85c83a0724bc7ba06c7ec7cc68364207bd1359bc9c74b52c6b6ca6c96c66c5b8bc6ac65c63b343616c46c3529c64c62b57bc0b8c5925a46a8c5d6814f3b91bcfbcdbc6bc2bbfb41b8bb89c4ec4abacb8f64f532b82b7ab7bb7dbfbb91bbfb78beec28bc5bc4c15bf9bc2b4f32dbabbaac19bffc16bc3bc0c13c07b4ac0f2b2bbcc03c00bd7bddb9fb9ebf9bc1bedb7fb80b82ba7b7ab7bb7dbeabe8580bda11dbd6bd2bd0bcebccbcabc8bc1bacbabb89bba184bb0babb90b8fb8db3fba8ba74f82a5354b9e365b75395b91b8eb8cb3fb5fb87b859d2117b72b81b7eb7cb79b773c74efb66b5e05f05e05d05cb5ab5930e99a4a3b46b44b426ba7ba2ac2a6b32b311ad35bb204c54ae1423bb3af1a33c83afb1643010fb091572ad7531b11adaf9af23c63bf3bb3ab0a15243c03ab0a37515c54132c949b000008413aea09f16f2753882775ce06b16362c61a608464241ad035014148c174247106ab759a4965981791450a510dab44c83c83c63c43c33c03bf3bd3b96282bb2076434946283601797bb17b4642b271f7870a575332c30f1ac0004901db6c438e1761ad38d2b5aa69df09f2ad108aa0a9f0a52a7a0ca98a973430073855c14bc42075310f0a500746a00856e1a9004246133045a4058948e1740080004600391aca7f58017b06f14317003c00833547c1cd61838a48d24613d12b5c038444e52c005a772a0177120170a743501aca6e32c000a6d3c5a6ca6b10910f71f10b10d30f6fa6f96fb292a575fd3b231014257f21071f71e72172272010c039a5838832409ea2a56f1ada559f2a5458a52b5261ac14509f34e34570138a0071b17bb75300827ba123d362a3e95c80393c827a06b1c260f20ba400010050a54f9a3c17814e24733f58159c6ff6fd7006fe70109f5125b41aa142004a2fa2ea2ba2a04e052a2162330ea1e6ec71f000a1ca18386a146c06c56cba1003f4604690031cf0086cf00730f00010710a00871e03f00403924123c32040c003a040056ac6a8412a0310ba021797064096445ce4c84c409e03924914503b75364d0089fc9f41f41de75516400764b6396277536ae68f6796616566516221aa17817172a9e90a43b33af3ad1af1b10a36282b27bb7879ec6b462161f61d61b00062227f06f78700027a09f06c59a33f0092a54fa17127717349659a59849459449006a06d0031760a427d09f9e610d1294f04de1d11c64fa4f12430011fc1f163a67166b03c10c10b56e3b25fd1e71b050c4df06d9e20050ab0b80be4ff51151a9df1731711753fe63b6326ce09f50035732459a58857f34713b1291201425a138e38a38624614203c2b229e50c4f12400379db06b06e9da13a12759b5895805770023e93d33c83bd62a61860f6061e31cd1c21b77340071ec1d763161f62069a68e0709d813d6e30391bb1b018f17916e1c61d11e762b6195fe5da5c86956896786606c16b12461a203c0a323f1429d63f33dd5c809e3c19d51759d45bf5c06444097356a56a067d66565a6556506be6bd6c27057047037020a400a33113134214a34a59058f5a25aa5ab0026b739117600616e9bf0a29bc9bb00909b0050379b60080006ad0000049b481a81881927d6b96b81410015255266b21ab5c36ae52956924598f13f98d6b36ea6e96e86eb75298c1b718a1736106075e35d16830036a71615c31ae7292a898814216200736515f15e15d0a40a1786
def certRightp4 : ℕ := 0xb34625b3bdb3c7dd9c3adda3daadadd90b6603d42c32932b4973934cbc4e1abb95da7b642acbf4d96071c7d42b0a5b4cb4ecc0179c78431cf7cecd94b64d6dc1847ad97c9bd93b3fc6ad8eb7227bd9242e008ceececcd1ca2d8fb433795b5b901735cc4c9d884cbd875c5c9a09fcf9c11b9071ece3c16c12247454bbfc07b49c7bb7f09fc16d64bc2c38bb2324d72c0bd6ed6cd6ab5ec5271fcdcb92ba7cebced55fbb345ed4445632ad66cafd65c17d52c7dc52c7cba7c7bd5ed5bd58d55b41c9c71fb9ecdcc68000b9fbf9baa323566bcdbc1d42b7fb81b98b8ed45d40bf1b68b72d10b7ab7cc68cd9b59bbfcb2b4ad26bebd2727cd40d01567279c88beabe8cb1b773213be3b8d19cccd2cbed1763c2320d03b5ec7a326c75bc200016fc7ec75b9ebaa322c87d0ebf9d06c9abf0cb235748e328cb8cb6cb5d01b90bc113bb89325ccbcca38eba8d16beec27c7cca4c7ac6810bbd1c27b41cc3c9abc4bc2bbf52ed0ec75b9fc74c96173211529211c27488cb4ba8d00b8cd00c03b7bd082465cfb48c96b3fc99c7b246c27b49b3fcdbb5e00acf8b72c21c0ec0b31cc52b525594decf4b9ebabb8dce806c56132bcaace0ca4b8dcdcccdc9cc97cdecc1b90cedcebce945558c2b3395c60bbfc99c7bcddc74bc2b3fb77039cbab74b81b41b7806a1c4b44cd2c4a345c9abc4b49b59becb7abf9bbfb3fb89b8bba8b83cb4cb5ba8ba7c8a13bcbe459109cb3b5f356b80c74b7bcad20d530ca932a328c15c9942c20d52bca303c009b4db4b06db7747b038b57327bb0c68b67c8d10810ec86c8421152ec7c10b002c7dc7b5b34cdbd259dbcabc4b77c6c2af1ab27b177b8cc67c66c64c62b5a247143360c65c63c5fb92bbf4914950066c0625354bc2bd1bcebc9bc3bacbabc53c52c4fc4bb91b90627376becb81b79bebb7cbc1bc0b3fbefc29bfbb9ebfabc3bc1ba8592bc0b41244c18bfbbfab91c14ba7bf8c1056213ec04c01bd806cbfbbd3bfabcfbeeb7ebecb81b4fb79bebb7c393be906d00616fbd7bd3bd1bcfbcdbcbbc9bc2bc0bbfb3f036349bb1bacb41baab8eb8bb89b5945b55e356b9f5b217ab94b92b8fb8db8ab89b88b8617948ab74b82b7fb7db7ab5e00055d413b5fb5d13f13d13bb5bb4f32d0a5446b47b45b437bb0002aeb3ab334aeb20a3c75363962724668367db09a106832b249ba021ad4997221ab6500000a127ca106956896551ad03769a68e6500713c830e56932daea413aea00800300600a38a00a3fe0a13435cb5c75c36b89df1771b0a2a1291200000390381315ab5aa6ac6c16b1a0310b63a61f6a56a069a69568e6896836783283604cc5aa52b6a7526a146b96b7a189e96a86b24126cba039fcaa65a135871f7861ad24738e5621ac24610b32403f38b17745a55e36000306da6ba2156e3b25fd6c1a6e6c06a8a6b32206d38400744e2b332442921038a13b12903c0023204241ae4c03886c26b86b71ac16e0393583261a94c33d30000003273235fd3b231c37700807155c00617517248c35e2404209fca030a10001a50a50046ad6ac412a40a2e27527327755827d4bd5c058c1ad3880002a92a72ad2af2ab10e0701773c859045814038427d0a11761ac59303d3600003280a432a32817738e1aa6556a76c11ac00a0a55c64c75ca61f03c5c42b30701a94c100810b03613e14145b03917a32aa1e35b59159727727327927527b10a56459c1ae1781061ab10d3574541091073439f464d1411436c06c424646438a17975371f7531a310942542700032307020b6a84129fc00410c20e00042610810752a52832230f0081af00010f71f00732c0044306a727b3945d064363b63161f5256c16b36b26b162300030f7bb39138d0713761ae4cd4c94c56b203a62b62161f61d61b00027a1aa0061af2b217667d66565a65572a6be6bd6a79e96c209e06e68f6796616566516246c26b96b76ce27c17607038e59624224555f3421423311315aa5ab5a25a159058f00209e1aa1422b31ad3571731753543504c24c035635400903835e35c4ca3b73b506d17116f4893855c14c64bc35a35009f23f14013f13d13b45c46046203700613a1273925ce5cc78714256033f35559759359135c49248e48c17149439138d38827a17607024324556355d24600124100207016f17317149348f48d48b06c38f38b3893875cb5c75c55c34c64c24c04be27c1a81a51a74c84c45c83c43c009f35800513f00135335134b34734535535735b4c74c34bd4b54b13c33bf3b93b178703b7521aa14213d00924024239038c6326203c507100647b4af5b309f5d12b23c83c63bb3b33af3ad3ab1b10a37bb2792772752731aa27c27717327516f27359449059849659a06a06f3931781741702790a41a324124445813a03c2412100042139b410c41317316f17100a27f17b00503c0370391450074ae75303b00000956800546424924324123f2450001431a91a71a54c14bf4b74b33bd0a06281ab0a51b02b12aa2b21443421ac3771a91a71a55c3003000

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2863 then sym :: acc else
      let shift := 12 * (sym - 2863)
      let a := (certLeftp4 >>> shift) &&& 4095
      let b := (certRightp4 >>> shift) &&& 4095
      expandp4 steps a (expandp4 steps b acc)

def unpackp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp4 2 (w &&& 4095) (unpackp4 steps (w >>> 12) acc)

def certTokensp4 : List ℕ :=
  List.foldr (unpackp4 64) [] packedp4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp4 : ¬ FormulaSat formulap4 :=
  check_sound formulap4 ((List.range formulap4.length).map Nat.succ) certTokensp4 (by decide +kernel)

theorem lowerp4 : ∀ s, HasCircuitSize 4 fp4 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp4 rowsp4 rowBoundp4 unsatp4

def fp3 (x : Fin 5 → Bool) : Bool := (4276092928 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp3_false : (fun y : Fin 4 → Bool => permutedp3 (Fin.snoc y false)) = fp4 := by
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
      permutedp3 (Fin.snoc y false) ≠ permutedp3 (Fin.snoc y' false) :=
    ⟨wordInput 11, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 false 4
    depp3 nonconstant rotated
  rw [eqp3_false] at reduced
  have := lowerp4 4 reduced
  omega

def fp6 (x : Fin 4 → Bool) : Bool := (59552 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 3, 5, 6, 9, 10, 11, 12, 14, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 3 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
  0x14dae65445edbd900880bfc1e4b5d715ebc43880cc006c3f87af15e0af47f0fd1f83ec658ca1920cc1b244de101833c058cd01432c04b223680012d1963286486900990a02101afe402cfcffb3ebc07f0fd1f83ec1b09cc84,
  0x151a0e81c10191c034695e101833c058cd01432c04800be60759a9d31957c81733b3dc344128cd046cdcee00200002642df1736a45398c573ea8dff0f700a755368aabe17bc9cc842662789888b26a2a0978a570e992f738d,
  0x1c4523c80c8e5563654b89a74aae9c8a7b076d7546087bfd7f6fe5e7c4988efd5ad60a00036df900e735921cb646725911c764271590104bf00f87f83c1fa0edaa207c477d5469000740d647a1c6bc12f112076aa0f400296,
  0x17d46c8020000066b6f25e24b4217030096b97bf16dfebcf87efcdfb6478054686db59249901c400e71d909c964472d919cd6497df0057b6020001d5ff00e735921cb646725911c764271590104bf01f47f87b1fa1e9b9a5b,
  0x1c0d7bf16dfebf379ef3624b5abcc1ca0d51b24d91e01c12016f362dbbebe6ff5ec57f8215dcbb578968d993760601976d7a5ff6b2495f997aaf65bacb982b265cac596ab0259abf0001b546c93c0e378cb8dd32a370c98db,
  0x14b421713defc5b79aefaf97d725836e0cc02b755f1380d582c6f99ac0e378cb8dd32a370c98db000fae4b31cc143fd8b8fd62d7daffdf52000e8e2c95c0e378cb8dd32a370c98db7d46c802000012d70019adbc97892d085,
  0x15aab249b8030cf266448674e6e444ba65380fd47419800c655859936157f0cbb0cbc87ed9b9f966c7dd9a9fd67179703609bc04dc045f29300e4685f20703341b8cb06cd0503008000014d900335b7893c0d6748acb14264,
  0x16b410efaaa3c20a49381c40743fe4d0083fecf900b3f27125dc30864b46d2f60089317f6f38ce0067ed9b9f966c7dd9a9fd67080d7f5e51960c46881619a052fdb3e3eacb0dfe00bc69d866a6412f81b07e0e0db83300adb,
  0x146e00308292c520de4f0426b684f1124f6e21cc002a95240e81c0fd93ad907e5f863a71803e23beb5e8e51c838865c821001fc32ce649b266728039cd2770c51b1c92490a51243247c71d8c611bef7e81ba136d017db0051,
  0x1550686352ae7463353b9f567e0c70c0cd032cbce54011f6a84c3e175325d5499638c6a4af745b501155375ed0cf26717debc5d79468b0fbc77ef11dfabff819fb0ecc558506703a00665e4f804c2640c308ff0bed8512b69,
  0x19423a0cc00632a398c9b071957840b0cd028fd0e032c37f87af057a3f87e8fc1f632c3383300800699650007396c7ce4b1e38ec77050ff93440433b6a47aa88c7c64538734a49c528ae745dc384a09c4f261106f2787ec9d,
  0x13face0fdb373f2cd8fbb35bda19e4c99793e33e4c62fbd77ab175e3bcb81afddfabff8ab0a03a01000e5131b39001ce2b19396478e391c2017e0260ff0947348fb5e4330990d61106f27b11dfabff7d7082975249901d0fc,
  0x1bdb7b310e20bc979703609bc04dc028669460c70c0cd6e4345ceb3e3ea7348fa7619b0990d3a255d846359a106e8b954c9d6cc15c7e4a152c5ae2c27872225d32ca054261e31a925325d62da8052658e2aa6e53e5fa30a89,
  0x11c0a79173f1375889278cd01e32c0732937298447b8d4d9150b1a9293adc439b660af793138005a0b1154e140ce0e81c00800a3f65200632e3b0ca8e1326380cc8f27ee731f89ba7fa7570ba6111e9b4555ee71a9b5cca88,
  0x1c4edc83e86dc19805692d04026589b86706e01481ca80998287f84a20219daf2196d48f4002a352f8a41aca7bf0187098ff0a2da51bb6144a0030862906f29af0b0f19ec30cb6071e4ff4eaa6d154e6543c602fc65470993,
  0x1bee7258f1c763a66480b3b3df00cf827318ae7d51466332a9124b6c0de344128cd046cdceedf1736a42311875408ddb406138b25709b610a672d8f8093680ed305f05546ab05c6c5677b2fead75c57a6f393967f893005e4,
  0x14923340c9951d6db0375e419e069979cb7ee7330bb934fd168baa9844ad8029100bf12a3138005acb49682cac298647f0fc0ce0dc0400532d2a4baa9844d16d3f42824ee4850a66398fd87599400c64d838cabe40b8e6007,
  0x1736a4231187541299b0a255325d62da7e724285331cc1a2c3c67b0c7ec3b0cb4a95546aa362b3bfb89300627000b59692d05958531486706e020028fe954c1cc900619578417999202cecf7c033e09cc62b9f545198ccaa4,
  0x154463d4b16b8d4aaa322988b09d0334a30080016bae2bd778efd0039457fc039b3be182ef65fdc597ab1713967f892fb606c558500403a95726ce5b1f38b254e69273924930c0cd0460ed303720fb82b09c2944ccdceedf1,
  0x16a88381d4ab0126d2fb5f0be77d5c328cc292b2f082519e0686680f1960399b9dd65e72d949b9be385d3088f736a41c9a7e71a9b2311878b45d62a1635408dd4c22552484db405f6c0145ad0431fd2ab114a71fb291541a1,
  0x100a4bc649331724d44b13112983dce297c1d8a25693795982ef65fdc597ab175e6c48801a462a5184e25709e2640149888b26a2a0978a5bdce3536b99510001682ca5884e89c1360d32b41f904bf00f88083d1fe0f07e83b,
  0x15546a93c0d6be11b159ba45657bc978c92662e49a89626225307b9c52f83b1426589c56b05a00690a32575fd2732bf17dfcbcf796f35fbbed826f9df596002101afe3eece8fcb3b3f6cf0feb3d3fecf900b3fc137809ccaf,
  0x1c1d8a256de6bbebe717ad1c3b8730de1ac10aee5dabc4b46ce5eabd26ec0c032ed5188349cb05af4bfc1c2f3b592c304cb759730564cb958b2d5604b357e0025900420a1fc8187d2021f07f87b1fa1e9b9a600752ac049b4,
  0x100a4bc649331724d44b13112983dce297
]

def certLeftp6 : ℕ := 0xc5988312e15bf97d70960dc0d813015fbbed7d2f4de7bcb78d65ac858aafc82003142b996e1370a43f000a985529cc34b2392e0124a4be332c0c42083104204002ff9229a1752c8600bda481035f0bded603591633c5988600a9fc012675b0b4d672c357cbf5762f25e2bc068dde
def certRightp6 : ℕ := 0xbd98af13616bd382483066bc781701de5bee0daf55e8bcd79169ace590b0c830ca4ceb696a2012024101a2a0744e400149470e40836abe00d5ec9a9332624be45dad20ae196e2c8bbe0e49c80439e41c0000164600d37a5b26ce4c3406b5a6b4565ac557e4ee5f19b1a601c01800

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

def fp7 (x : Fin 4 → Bool) : Bool := (64672 : ℕ).testBit (tableIndex x)

def rowsp7 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp7 : ∀ r ∈ rowsp7, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp7] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap7 : List (List ℕ) := enc2 4 3 (rowFun 4 fp7) rowsp7

def packedp7 : List ℕ := [
  0x106a686f5e30bd0a814b28d074d51fd03720d79c1a1010663fc190fd062000825e60020dcdb035342d781fb550620014b28d0740e07ebf701a34af280c19e02c6680a196024005e401178ef15e1001778fe1fa3f07d8365e0,
  0x1bd8a48e2a8e38ea3ce4a90396a44823f86a8fe95089d52e2081dacb5181bdcda1e72280dc31f0c657bb18a6ebd76b5398000da4e5fddec524715471c751e725481cb522412f38571fe155b49d1202105af9b61fafdc1b001,
  0x14833051fcb94772d51b4b346a002fb8063322d0cb8b332a2c8c98b17d457802000012b28019594b41b6fb0074bd5ed38df525e1ec9889726a288998a170c7c09cbfb72280dcda1e73e89efa632bdd7cef9323be21b6ef3fe,
  0x18aa7db03e35c0d806fedee0db8d319a5bc0626301066bfc81dc9086be1806fe06bbf78cf0007c7217feff1f57181cef7dfdbf81aefde33bf28ce5e23151869e5da320709865fa3457c7bd2d15fbf15e936dac4dc1a933cb7,
  0x1c1f80d2d15f26e9c6fc57a4c06680319916865c5999516464c58933c1d83706637c8efae0300e652594020000125cd960130009953000600432e0286e70e7b2fade026a240fd92e3fa4e0fc91b3ee46897872c1316d04608,
  0x15918830fe34c678783383700a33604023199794150cf02a32c09b3731cceccbb2d2e6020000052bc00cace1d4e428f0e5f5c95925cf21fc9186f07d7b4b780df5c06c6ab5b0d60cc178ff1f63dbf101df913800b8f324e48,
  0x13037db0d800af4330040054d902503392112998bbc5a266a60dfb60090402f3a8d3957b07290507a0ecd8b2e03271c709c51c03fc1c8fd07108cd735b35aa4c90c553e8e303bdf5c4392b24a602cb9072432801f80320601,
  0x1816a23118fd09a415478ff50c71af60fa38a3d41d9cc206140e58f86ce722179c9c4518507b981257d710e4ac9390724600c818196460bc698cf0f06706e9b60500632e9e8caa7919d794100cb03a6646419318acd4c03fd,
  0x1c678781b86981b7940b0cd02833c120cb04ecb0b5b3630cce8c7e1cc3a9c851df5c959100100000b02dcf21fc4986f21a5b80f5ed2de48c6ab5b0d60cc6f90b1ee1e06e01833c0c8149b2048cd8117a2bd1c80ce0dc04005,
  0x1bf978c9de473900ded640e090402f385020aa48e60073963e07e83838e384e28e08466b9b09bf076731b39c885e7247f8396b66b5499215324cf11621bc07f49c1fb25c7e48d9f72359070445b411154fb606c037f6fe4be,
  0x152e994e403b822020fbaa83f2aa4fdaaa3faaaef0de227001721e02c2183f01a5a2be4dd38df8af49b71ae32bf978c9de47c4a020fbaa83f2aa4fdaaa3faaaef0de22700149ba71af49780340cc87809c85ffbfd0371ae32,
  0x11fe100808561fa150e28fc3963a8e38e86bc6cdb41ce86073e131b4c500ee08e1cbeaa5894aa028990c1bc0ec4392320e45c6b8c89de04c667209c06782415c810041fe154828441fa0fdb49d6202105af9bb20f89f132a1,
  0x138f05a048cd01eca4b2800af49b13000800b054120ce00786ebda5d1a2058668141960899616b66c6180026f4ca66801c143980e9493670a2730039c551c71d479cb5237aed6e2653c9b0e4105826a488200439801c81842,
  0x14360ecd439b13579937c1400400082c13bed86c02c15c458900395f51a462bda714c21dd3689206f03b046094b700b03c4f3db90722df4be181afedeec638f5009c826e1a532c17516408020ff50c41f13e262084007e03a,
  0x10cf0481bc0ec4390722e35c0d7befedee0db817239c82710611239f14719ca6a7331ea94ebb3b04edb42e0ca00633d7b0febcea34e500738f058808561a20586681439a400e28fc1fa151b41ce6585ae181cf54051314462,
  0x15507e5549fb5547f555de1bc57f2f1ddfbf58a543e231faa10e25ec1d672c751c71d040c210ff081098da35e3678a01d9a8bcc41609a96253161006227221fd32c17c109b4495f526a2409787251a46304e0789e7b434002,
  0x1c86a48d6e02c200d80083539ea80a26120cd7fa0d36008ed681ce2d8623fb25839c598af0760dc198830fe3fc7d8f41d0ff8364cd4c1be8b68231403735aa4c90c553ed0a07864bc8b806fecbec66d85ad83a0d3068041f7,
  0x1075074e9836002da42a03539e3f0021015123fe0de2d206a32188fec558a483e2ec598981d2a183803d9496519800c65c0500800001c14c4896e038cf5ec345865f600e9793087771a7d0e6901c375ed38e1c8a84870edf5,
  0x15ea008001cd1e40160ae1d4da249338894c21df0ddf5af696c9a890c4801caf92f0e5825c9a0773486d2dc02c0e1a00106742f18ca20fc0083fe0d901512a860e62d206a32140f0c977ab12e00c8181965e2fc3f8ff1f63d,
  0x494e1152e6ef07b5e0821a4f6e2389c4607eabc1feaf5461a8075076f31c71c27147062d206a32118e2c977ab12defbdd7f035dfbc6707c110ca006cd8c30d1616335700cf
]

def certLeftp7 : ℕ := 0xc8d8f31d638c678a712e14c277b6f55f0c157b6f8e17c2b84f01610c0b7eefce04bf57bef6de958a0e5485ad2670620c801b5a002081600084f15b2c50da7204d07f4beb499194027c258931240fc85cfe1fb0044c5692c80da1ad082113ea9249dcbe804859224010cc1a51cbfe97c0020025b7fe98002a544d69680024e47c8d2ef9cd4cc995325ac206fe068bf64d8ab5563f2
def certRightp7 : ℕ := 0xc557831de39c6d886f4e15c2d812f5df9c0b7ef0ce18c2d85309611c1782b00605bdb7c25f5ea48899482a648207209c8344cb042d6809200a7d0023e4736b1372641a6951ff9fb3ee4bcfe9f926b18a2c3900cd0060024e47c9adccc6171ab45ff26b0d2e69659333f60096286d4d4ffc98806bbe66c9b2d62772f9fb2d2590afd2d00739e41c1c800008d5401b23406804ff939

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
    else expandp7 3 (w &&& 2047) (unpackp7 steps (w >>> 11) acc)

def certTokensp7 : List ℕ :=
  List.foldr (unpackp7 64) [] packedp7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp7 : ¬ FormulaSat formulap7 :=
  check_sound formulap7 ((List.range formulap7.length).map Nat.succ) certTokensp7 (by decide +kernel)

theorem lowerp7 : ∀ s, HasCircuitSize 4 fp7 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp7 rowsp7 rowBoundp7 unsatp7

def fp5 (x : Fin 5 → Bool) : Bool := (4276145152 : ℕ).testBit (tableIndex x)

def permp5 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp5 (x : Fin 5 → Bool) : Bool := fp5 (x ∘ permp5)

theorem depp5 : ∃ x : Fin 5 → Bool,
    permutedp5 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp5 x :=
  ⟨wordInput 10, by decide +kernel⟩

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

def fp2 (x : Fin 6 → Bool) : Bool := (18445330104990040064 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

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
    · exact ⟨wordInput 21, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp10 (x : Fin 4 → Bool) : Bool := (59560 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 14, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 4 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x13fd4470397f57f414340714140313f40013d3fe7f335f35434223f6ad1f03420cf2b046c7f20005b23aa1ad0a56ac00b2b53de2a74432a94442ab4452ad4462af4472b14487f11ae4547f00a52b26a11572107ef15620d15520b1540002127ee,
  0x180503d6af0372b080400055435434e34d34280303a1426b080203c13f03b13d03a13b0394462a480124223e80003d6af7ff03b13d03a13b0394467f67fe2bc0372a71434091414055561705511627fd7fca797fa2411687f334e7f97f87f77f6,
  0x1a7e8178162b26a17f05be3b62ac2aa2a82a61b00a56cf21134e0f02b046c0005be4bb0a51ad6ce55781517155616f555a7d8138121436c81e727c8111e1a7c80e80d27e27a59c6c70741407ff07313d07213b07100080080c005a7ba7a807806,
  0x11716da82e07c17b080a8217107982b17907e80130e82a00b2b53de2af4472b14482b34498292ac2aa2a82a60a41af6d182800f10b00e10900d10700c41224c8278267ee21382582482347232d1268228211aa8200f21ad6ce4ba361b71a80a7f,
  0x128442a02c52e14d84284184083f83e83d32600800383c004a8483983883741f26a00032031a10e8366d12a74432a94442ab4452ad4460a56a11ae4547f17f083500f83410f01010b00e10900d10700c000833002832831a8300038238107006e,
  0x16ea03d14284e30e84d00924915f24515c24315b24115a23f15900024654b6e803f14480203c13f03b13d03a13b03984c84b27284a10684902642727b83ca8628610d3f7a8584532310584482152e14d52a1485281430004c64c24c01ab008843,
  0x1866863b7330e6d917907ea8b47b8640713426f342086327a6c71790c7862a8a59d33a85f85ea8985b85a06f33c0003943883823618590706f01e527a6c700084f27e8587fe2a203729e00054a44685785640b8558547fcb724640767f384f143,
  0x187f47187e7fb17707c84d87d87c8211aa0071ad0d03426f3b7347a2f50706f087ba971a70ec1a50eb1a90f81a30f5a96a95875874a94388a93a925d1249870a91b7485a06f33c0003943618590a46f486d12da8e86a516a8d213868823470867,
  0x137d2b31af6f76c727b88c88b0c7b7559d33a85f85ba9c1ab6f51ad128b71a804b93594ae8866f481a885a9ba9aa8985a06f33c80d85988438f81a4cc12681832c2987f1869a9986675388286882347282271f8818654b84af0a51ab6f5a9854a,
  0x13be3bc35f34d7f930f2b38981788971756ff7ff04289689589444c2a689389200035f89180089000388f88e4c00f84af0cc1a80071a71231a51221a312109f387a93b768171ad1281af12a0003953611b01aa4cc6fd3504b40dda9e0a4449829,
  0x11436c803b2a38ad89980127c2468ac8ab8aa8973547010057f4aa1a7d8a78a616f7007ff06513d05da7a8a545b2cd8068058a48904478a3558aa08a089f89e4c136589d89c5c421e7f489b89a03b2a33883158994920b148e0a848c09f0003c2,
  0x119e7fca798b48b28b38c87538c70071a31161a90d71a70d61a50e08c68b18af8b08c58c4baaaac870a91b798ad3762f2b780001aa17a8bc8bb57f7026b07f78ba8b98b88b74868b68b570023f6ada7a806aa8aa7aa6aa5b778a481884baa27f4,
  0x14031407ff40013d3fe13b3fd7533ce00080003c8d63fd23e0097f58d58d48d3a7b8d28d18078a28ba89f8b989d8b889b8b71415394928d08b68b58cf8ce8cd8cc8cb70124715e54b2a18058a48904478a36c81756ff1794258ca30e19c8c927d,
  0x113f0498ad7f345b4534508ac8d88ea8a6ab527c70b4208c9863ab2b7d8deab1ab4a96aadb798ad8e7b7c8bb0a170a005a7b0008008a68e64208638c9b7dab2ab18de81687b8dd8dcab0aad86eb798ad8da8d900035534f27cb7c0a48bb1ad704,
  0x105d4510488337f345323e8ac8d88ea8a6ab513d70dabc30d4ba8f78f6ab82af8b38b00004534508f52b38f406d85709f70cabb27341c863abaab38f1ab1ab98ef8dd4c21078da3562cd34eab82af8b38b0ab770a8c2ab616f4fea9f8ebb7ea79,
  0x1ac5917916915ac4912ac390f90e83c90d82790c83690ba8585590a909b8186724517f8d490590486355f2cc5572ba34d2af8609038e3ac10392bbac09008a187b8baa978ff8fe5c58fd8fc8fbabf70c27c70b8aeb80abeb7f7fcabd2413ff45a,
  0x145345144c2422401ad8138aa1449218e80a170f91b33291aac5917916915ac4912ac390f83cac890b909b81ac1ac090087ba978ff879ac7b82a9290e81890d7f1a8590c90592091f90a34d0e6a8b4513b591e91d91c06d0374b870e91b33291a,
  0x113492992892783c4802fc8275851a792690b836925b848559249069099079088f38678d54b50da8635632d53492a6ab2860903b7d902acd0392bb8e0ac09008a287b8a0acc8c887a8ff923879acbaca877ac6b83b797fcabd8d675392286545f,
  0x127d1bab7d933ab19008169328dd9318da35a2d634eab82a68b24b49308ec70f45004924340224140145e06544d04213e92f70dacfaceb79abd8e68d675392e8138aa8008a6ab51ad7103ee20a00891292dac392c90f31816b92b34c92a70e211,
  0x18c9ab2a8ab7dacdab1ab4a96aadb8693e93d93c8640a18bb93b0f81a80071a30f51a70ec1a50eb4c1b857110003c79389351b01ae9370a29361161a20071a50e01a90d71a70d68b1aa50003c79351b01ae93409f711abb27341cad051a2791d1,
  0x1ad5a95ad4aada7eaa29457f4abd93b89984b8339448649430a18bb34d71701a10e004ac300010a10694200924740b7fc854b727f346536114371500985224740b142707a7a8d38d5243185ad38068d18078d27f335a35434e03c94188b4258ca,
  0x19209509460003b535434c91e23e20f1ad94f1070a106d03713b718004ada24716b94c94294b94a949496332948ad9ad883c94682713a71083690ba85895909b8186789286392b903a8a8e38d6941ac1ac08a48a2ad787b8baa978c8923ad6879,
  0x1867863a8a8e3ac1ac08a2ad787b8baa978c8923ad6879ad5a958aeb87a7e945aa2ad3abd89993b83380d8ac8bc8bb0a171995128b00526b9499074963328df00926694881690e91a87890daa490c818ac590a8467f194790590486791341c016,
  0x121e3883168dc9568d99552b38f489735571a91b33291aac591791624695440624340524140414071013b71891591495320b3ee91395292d10671692c90f90e90dadb90590434d7178d61437154642e590383c9418278a483684d90bb84b81909,
  0x1aa089f89e89d89c89b89a4920b148e0a817471017909a8df8168dd8da958805adfadeaddadcaaeab6a9e8e6aa214595d95c95b92e8ac8ea95a09f0708e814071cabc30d8da9599588e68097f480689935571a0009382b31ad95789703927d71b,
  0x18e11790a3860acdae08d99614580582771d096095f8f293390295e8f19008f09328ef9314c210735a2d63562cd45e06645a05f14071c27d71b805adfadeaddadcaaeb7ab797f4abd89994486494309f0708e813a71d7ff06513d05d8a545b2cd,
  0x17198d6b82aa3854a9f80cb7e24996595d95c95b92286557e3618ac8bc8bb1427201d25963298c996496285d8638ad1750b196000038f3269632728138d706d49271fabb96286385d2771d09608ad933902000963272b7c8bb38e71eabb962863,
  0x183ca8696b1c15842fc90b30f19d8c927741727541696a17282e0b249271fb8496932a18e32718891f8558d58d28a289f5ca96871e8d48d38d134f704ab21790a3a8aacdae08d927d71a5662e1961ae113a71d805adfade9268b1aa55b89668ec,
  0x161f3950003953611aa787722828037977ae443197497346f8269727ee855b8432d6eab7271f97172057f7027fc8999368700a538f4cc6fdbabb8985bb888848ad80d96f07006a17a7218283f51093f020c96e1349299283141a594b96d94a96c,
  0x107072117b98372288480d8591aa72398298198097f97e88671286f7bb3d90a33453c697d97c97b97a9799783906253926233913422a36273931af3ec30e2520063c71ad3ea71e3df03a3cd3762f47523e006e3d361b3a961d39c62b39b621396,
  0x100032b31910a003727a9898734219e27c98619c87c8c68c58c4aac86eb79ae7ae63762f2b780004461ab0a48e857f7260c717882e0c5ae51710c188900084f17a985828037977ae44319749734708267eeb8432d0c571f98488b0c7b7549933e,
  0x100800510b72a26a86941e01d0036e498984489f89d89baea98fadd8b9ad4ab68b8b8aae88b782198e98d98c89700898b8283f41073ee20a96e14d20d13c83820f14c98a41f26a52f286869b8400372783d32b32631a31900898998871694a90f,
  0x155e17f9958d48d35572ba8e600035a35634e24824680395703714072d70714105f8964532ba45b2cc462aeb2ce99355e18100035f35634e32331b80085724772c3f410c8493ef84783d10a10699213451c25a84284084183f83e41901383d315,
  0x19a49a38efab19a28169a18dd9a099f99e31a26b10d3f652299d96e99c99b263af0aefb7bab6b74aeead3aedaec9429928219999981728ea10a09f8e800510672f4062449974052414047fc7f37f803c99606513e92f05d45f2d545b2cc562186,
  0x11ab89737773372a00497326641c01884683d3193150029ae3cc2120089ad96d95292d92900725296c92c92830f9ac86532b3193159ab28684489f5ca9683289aa35a72daf22bb8e613b4891419a972c52e14caf14970b79a695f9a595e8f18f0,
  0x1aa3a9aa8585a82106f2f49b427d9988ea09f8e817273500691ca8a85eae09b832027386998b0099b703484a106716af632c125b8b9b5addaf4af3aa3b7484685a82106f2f49b41ab9b389741d7342f382a87c8c6aacb869b29b19b09af57e342,
  0x182183399923e9ba9b906d03710673700497510d03210903043129c42f293008729172735377733af632c125b8b9b5addaf4af9a9eae9af834319faf757e27d9988ea8e809f73682803210903042f29300884872f10701641d734af6b8baddadc,
  0x1aeda8584b821afc8eaab527d738004ada13a72d89524716b89292b9bf588305adb48508e9be94c94283c9bd9a58273551c39a49338f18368de8e090b9008448f084587b98f81687c8ff9239bc874879875aca8c3b8da7eaa2b8c9bb87da8584b,
  0x1b0243003484a8e79c48971077399c39a918e8965662dd893af1b019154cb9c29c1988737b003551c38de8639bd9a5a8a8279a48e39338f185e836ab190b9008f087baff98f87c8ff9bcafeafd4af9c087373657f726b8fa92a9f945b8eaeead3,
  0x199f99e31a26b10d3f652299d96e99c99b263942992af6b8b8b1aa5b07ab6a9eb90b03aec1077398218e71ab1729c88bb00573a00a9c79c6b0627942427342187e91ca8a85eae09b832027398b8699c59ab32c125b8bb05aa5ae3b04a9eb90b03,
  0x17399ab32a9d39d29d19d09cf9308ec71327d7383c68c297a9ce9cd9cc9cb9839b19ca8249c99af9c49218e80a473c03283410b03110903000010e106b0988b42116f41227200a8f28f195f95e8f09a327b1b8b088ef8df8e09a28169a18dd9a0,
  0x10008599da9d973c9d888485498580cb111436eab1087db0e1aa72380d85932d7400ce4af9c08733874cd1259d79d582681ab0fa9aa99b0ab0e9d6afc002b0d4729d582686632d126822b0cb0ba9aa99b0ab02afc9d473a98b004973293b09107,
  0x14c1b853519be94c94290baec9929e0b0ea8b3c23be3bc8f51ab1060a200310a74426952299d86d3f000926594c84141e01c41d01783d31a9df003109743037834ae497700010e9de828037977ae443197473f1aa7237ee2138259dd9dc9db740,
  0x1afa87db0e0004469c40a106a07074707c86317b080a8217107982b00030e1789e23519be8858c5b138180a13785211397f14c61108428833266e483f84083eb0a90bb0e30f9ac8653c23b11ab0a20039e17ef3f620d3f510c84974384398fb12,
  0x174b464ad046017346217546300027a27827627217a9b307174aa9854a87f4713426d917874647a2f507074787a5b3abf37eb92b15b8fb83b7fb039e384db0e9da9e0afc859b1400924740bb7214273c8a434319f93b57f2f287a877a7e85bb91,
  0x1070b1985d279424b069c79c62734217f003d9ea0761426b49e914446475000691ca8a98b85e06c9e874a27b1e5a7c80eb189e72b124787b9e68dcb17a93b16835b119c5a9f4cc1268839de817b0daf81b10ffb14b0e9da9b80003211ab859178,
  0x18e38ef8df9a285b9a107174a9a027b1e5a7c80e99eb189ae9e7b16991948af52b1247816b0599aaa59e68ddab099fa8431a6e383732174b9eaae3b1aaa3972a9f869855b919c5853a87852afa9deb0d87da859dab149d49eb98c859143752471,
  0x19e874a27b1e580ea7cb189e72b12478f08ef9a29a19a099e9ae816b16948af58dd9e69b599aaa5ab0a8499f83731a96b74b8699c5b0db14ae3b1aaa3a9fb91b10b1ca859da9d482114375298c85917875306fb1baf14970b79a695f95e8f09a3,
  0x1ad3b1e9ee03c9ed97473f32d1962469541942431932411925692e79038d603d7511787530392e880c143752883ad3b1d9e387daec9daaf78599ec80206d13f06c13d06bb1baf113b04e4522bf9a48e003c73c4970b79a695f9a38e395e8df06c,
  0x147b07e070b19273421a9ba9f9c69c7b06279424b7e883b1e9ee3421aa179758712870b1688e9b58c6babaaca91b8ab1e0003773601aa09f75746f9728557fc853a878527f30099f019624695419424319324119223f1915692e7af22e8464750,
  0x149933e47a2f50709d975e9f15d038cb2393687087ba9788ea96a95baba9ba9fb91b221797589e3b2186683380130f8590a175f07d901863a8a85e8e38df00038838237630f17a9b306d75e0071ad0cfb931af4744ae8868737578c48c13762f5,
  0x16f73810e88478879ad1ad0cfb939d681b4cb3864b93597f29ed9f3ae3abe8a4b8984bb919f0b220a175f1797589e39d7b2183380185900909e761004a844252783200a048c31983983841f26f31a0974863109d59f29dea8532d0c5867863b73,
  0x10004984964844801777657128708aeb7ab898292b39349f8387b231ac9f76f70a53599268b09f6baba91b8ab1e9ee1aa9f500410b01394bac341825c42e29241c26531508632b0bc31908f863b754853034812fa85f497330b2439311f88837d,
  0x12731a14973304812fa485303b7559d33a5852fb39311f37d6f73810e84cb3864b935985fb24a9cb93b0cae3abe9f8b28b90b27b1eb210008591ac76601310a004ac394b42e29241825c41c26532b0bc31508631908f008b940c57eeb25a85867,
  0x18769feb76ae90a57687538c77669f5b210001709fd2e8b2d29db2c9f09d5b2bbac9ed03d4733420cf7f2819a9ab10b299ee1ad0a57687589bbaf22e8b2c9f09d5b2bbac9ed03d751b10b299ee9fb17976700a27d426b0617882e765a7c2751a2,
  0x18200d1b931ad6ac7f2b2e0a48ec3795ca9683265961d02768114192734184920b109f349a04a03a02a018c3ac99fdb89171082b7e27941b48108447b07b7f027c27a07017576a000b2b9ed8a484d534a009ff8259dd9dc25230f75f0097618c8,
  0x19008169d55d038c8ff878b329fe81aacfb1db31a9faecb909ad8839d6b309f5b23a071ad96fa06b2f4f3276a054f427341285d7f5b10141537aa1a7d27a27424717892116f76c4f213a802537aa19a617341685cb10a7d2471788128ea27576b,
  0x1aecb8c9ad8999d69fd80d32c27c2749fbaaf03c0a176fa0541f96485d1764527f071e2ae27c2742722461aa14227a76ea051d18e5a0aa092734154928d08b68b576c27576b17976724645217576a27d1e627b1e49d81770c4a084983369f09f1,
  0x10c4863a11a109f19269fd9e69f60003c93b132c2b3b7c09f770095a0f81558a1b88ca27a76ea0e071335a0db3431a26e91a41f01b91891294710b49eada94613a9c39a9195a0bb008d6aa0b338ba9f0b12874afd9d58aeb80b32b31818b1db8e,
  0x1aa2aecb979ada12a028999d648508d48108480d34232c1ad0a406b17577276f27d1ddb3ab9613a9c39a9195a0bb00aa0b378d6b12acb9f09fe9d509f770b3281ab8fb36b1da9faecb8e9adb8c9d6b2fb35a072749fb1788d7a06174771336499,
  0x172d9968d69f09d7aa08ba9d5b12875b32ad4b1ab1db31818aec247195aa29ada0b883ad39d6b2fb35833a079fb8aaa060370a17731952466aea0b92b9038d69418a48a2b37ade84b923acba15a149f09fe9d509f3498c3b7ab32a13a04a9fb1d,
  0x1aa3a9f32d29cb908d99de88396184789996783d2461ad93706b03900913b775a1aa19a18a179d09cf9308ec7739f09d5b328aeaa3b1da9faec7f19adb109d6899a079fb8aaa0603777445227b19d17741d57f1992747711790bda16b34b9613a,
  0x19f1b989e699ab3bab08da9588e613b7751419a915e54b2a1b2d774175772b2f8d68a484b9f09d79d581ab77b32a9fb1db90aecb979adb309d68338019fb8bc32c776b1917877027b1e4b9aa22b40a08b3fa1fb999f1b989e699ab3bb1781aaf3,
  0x124677a7ff40113d3ff2400098d6243185141066ad38d28a57f324624495703c03935a7793658725c421eb8a3883148999568d900048d8f4a263557784258c985d27d4267f0278276274272070a25b1917877027b1e4b9aa21a08b3fa1fa1eb43,
  0x19683269329aa93135a77924517855d2c535577848c0a14920b33206e3326728907a0f8168dd8699ae8da9599ab95894990e805927a0ca1d890b458b490cade92699ab44aa59f68aeacfaa38e6818996aa28d6a85b97867899999a28957a26a27,
  0x1b4a9aba8592594990e9278678f3b49b9a805b9bb3fb3e890a1cb458b490cade92699ab44aa59f69d8b77a2c818b47b7eb46a79b35a2b9e9a2a95703c09f77c21e3883148dc590a298cb2c5872b8a89948c0a155c17a999247a28a2603932177b,
  0x137d2f89245851a74b50da3496fe34c92a7818b44ca77fb9cb1075392ea2fa2d037a2e0e69bfa1eadb885b869b29b192e8f4a2d4b878111d9a8a0db018aeb869b29b192e8f4a2d4ca77fabc30b4ba8f78f62bc48609899331a96b77b24677a869,
  0x131a31931500832b786537a32aa17f4a7d17895716f78541c27200a85d8f37f0963276274070177784abb27941f27341c962ad051a179087b9bb3d9269244b50da3492a644d042a31895a9eb90b10a2eb3589400023ea2a957a300374517831fc,
  0x15399c5b4ba343181ae3271d371f3e58c92734158e513f042245163a0aa0944c2a65502a79008168b28ff878a14ad4b36a048188a4b7e9bb883ad3a0284ba2e899b4198e98d96a00058932d23e1ad1789570a1a330371737877329899ab83d326,
  0x127978b784964ad0785173787179090b41a39b3eadb90434d2af451783a2eb008a2b374c7a38b8577c9d8b87a2ca9fb47b90aeea79a2b753a37a36a358eaa06b4c3839185cf23e91739332e91659b1db32b7863141642469971622413ff13c802,
  0x1a04b798a4ae7a0284bae189998e98d96a000a3b963a2f13ba2d17378d16b2466ae92bb378b3acba15872ab6a138188d6aa2b4da7938130184b8995891ae0007f927ba2fa2d31878c0b081549332685c9fd17741f17541b5961d17f038e9b3a3a,
  0x1b379d88ffacba2c8aeb87b47818a2b8d6b90b4da7984bae1b3041e01d000a3b27ca2aa3c13b0a110b78e84826a0036e441e01d9893271d331878cb4aa85a3471f3e5b4f8c9a0ea0db01ad8903b08a0a0392c4a09900b338b28ffb4ea14b82b36,
  0x1a8584bb3071f3e5b4f00059b342a351781728d79b927b78f82e08ea39a1dadb90434d6b055516bb13a8627452814352113984283f32117a84024649e83e2138689c93c810f01f0099b703617378d27978b1790bdb34b3955d2c335faeb2c4900,
  0x10a848f31d5921ca9a19a099ea8483700495172710b78e32117a31816b2466ae92badea15a14a13a04a12a0248508d4810841740068caa2e55d2c3af22c49678f0b379d8b4c9bcacba2c0a538f81a8c2b7ab47b508189c5a2b8d6b909deb4da79,
  0x18aeaa3b47a9fa2bb4cb90b4d84b753a37a36a3b27ca2a94316e79141d274784964176a4276a27b78f17378d27978b1790bd59aa41a40a3fa3ea3daeb2c4ad79d8ad6a2cb82b47818a2bb908a4ae7ae184b753a37a36a3b27ca2aa3c13b0a1790,
  0x1a2cae1b4cb7aa9f985858b90a2bae78a4b3084b801a358bc1427938ed2dc9418b48a2b374ca3834c7a38b8537fad4aad0a39cd9cc9b2a46a4592e4621ada065ce792006a25177784a0eb41b9ba0da1ea1cb45b3c5cea44a439668ec7909d8a2c,
  0x197179332c7767539228659fb8bc342794abc30b4ba8f78f62bc99324648999e486098a8431a6e38379ae8699ab90eb4aa85908927949867863b4848d314a1da1087bb3c8dcb3bb179568d9961945b2d2dc9a827c791a1659aa41a40a3f7929d8,
  0x130ea989c59879de854b84b2c8671436ea86332c770a25b9aa1fb9bb3fa1eb43b45b3c3607625cea44a439668ec342b5134279481aaf9ac9b7fb46a79b308339448bc1aa79586d12da8e86a516a8d86630e03d4462a4a488418463616eaa4771f,
  0x18b95bea4e6da85b9d89f19e6a4d81a8c3805a4c8188908317f18b490cade920899b44aa50004844813c79389352b38f480006e85709f798000b5330e15db4aa8591f880a49b52a4a12d20c008a8e21313086a000a4986d12da8e86a516a8d866,
  0x191f00059d49935434227c91d171142a0603700806b79a782903a57941832a568a2b338ba87a923874afd5b3abf7983c6a55a5497c97b97a979a539cdad2a52a51a5095da4592e48748448147aa2fa06a4f9683289329aa93135a71435571a8ba,
  0x19351ad80003709f79b8283f610b3f310974395395292d96d94b92c96c94aa8696b17a55d2c396731816bb4fb3ab96a347f58c9a60a5f894abaa5e8925542b0b558b3ab9a159bcb9e352b07ab6a5ba13a9fa56a5ab7ea12a01b10b84b9da58899,
  0x1743aec83d31a20a10a10600321079e7148a08a28ba923acb8c3aad818ae97f31ad03c0390a179d79aa57832a568a0a974c1a628fbabf79baf3ab6ba0b9fa4f145410899830b5600059d49947a34291d171943a2703779c6feaa7aa6aa50003c7,
  0x1b1352113935a2d75621883266e484284083e10a79f96d96c8c3b7984188394b91fa2489994a00058932b32231a27c27427291d8970390080037a027b9a01088283f752a14821079e84783d32231a20a10600800310a79f3f620e86d3f510c849,
  0x1a5e8313826da9d8aa790c9f1adda1b9e6ab779d805a4fa5a03779cb58b5617079388eae3b1aabe4af0cf82ab47a9f85690b83585db11817854b84b57ae71b112bb2c91f145410a4a899b50a8b84f2471421ad7a11d09332769861ae900932931,
  0x113c0002129df5227a33ee10672b83d10a008a633ee91220a00883920f13d10d02810902621114820d14641f26a98a42727c52b27d0049517a032a18e3231815662e155f2ce9468a113a70796989e8078d189c8ba58830589a8b9a5f85b8b8a5b,
  0x11ac1710a406e31b7a729c9de9d5a85b5332c0c486730e746b49b78a8217107982b57e2ef47aa669d9339b5a376b5985cb9385ab0cb2e517a6586559d4993c93aa3611b01ac06e0a57a635d9fe87199fa9fa6482931b2b31ac09e0a47a599d86d,
  0x147a1ac0a4008a6727d32310552a14889e89c2107a389aa6398a85b9ae8699d89ab9f1b8b9e6addaf4b07885a9eb9fa4da59b0a846a4c83d31a1ab06a00809f7a80029d88318329f190c8169e6a1b8dd81aab699f81809e7a5a64a4da838292b3,
  0x159b58a56638e27a8128d7800a338572787ac05f45b2cda32896a7b4622e1453ab82dd9a59a89a4925abab5585da5ba5ab587f059b56638a38227a800a338571717aa9d931ea568f087a9bc5b3abf7a88c2819a64a9f31b7a7b9fa5987da4c83d,
  0x1003a687aca0998d81585c2797ad7f059b56638e38227a8ab8d7800a338571747b041f176a4241b9604933265961d185c9fd1794247f038e170a3a2797ad0668a5a32a7b8968074622e1b2d2dd9bda0a98e8159a49a8a259258e4a89a0e8e57f0,
  0x1a68913a63b15ac89008438f087baff8ffb129bc879b4e9febaaa64b5bb7fa7985aba106f2f491f9b42471ac943a33a2709e7b2084a109269244b50d831525651d13395392d92c990a15a13a1248508d0009353883762b32129df1ab0a106e06b,
  0x185881aad4885ac9856b28854b7eb1180c90bb97b5787d84ba4a91fb522471423617b43a83b635c8188b8aa238230b88395987d34e2bc86799399f4860989992479baa2603931b7b37779c69c71787b02797ad1717aaba327b1dba0eba2916b5c,
  0x1b04aceb749ea883a489d49b87f336032d3212b006b1ab7b61888d29bda0a9009324c61104920b332678631b7b3aa89a89bf3481a727c784b49a16a0eb41b61b60b5db99991af0b3c9b68b1aefb3b4b49307b2a56b5fa640a57a682a1ad7a1985,
  0x1ba190ba4891fb573617b4a4a84bb5224714206b7b98200d181fba41ad7680a47b7819b289f58293763603432b31aa7b83429fe819b51a9f1ac7638293432b31aa09e0a47b7b6227d1e6a16b41a1fb61b60a08a0cb999f1b989e699ab3bb17ae3,
  0x10a47ba0068e3171094a0fb652bf45304e13a80206d13f06c13d06bb1bba39a8ba2b5ca68913a63b15827843ab4836b12879b4eb5ba943885d1249395337b189e71ad0d03217b64af0cd9d41aa7b8b64a03a01ae3aaeb7a9e2a9f9eab91b10a69,
  0x1b66089a4da61170a369340a506a7bc339b24a9cb93b0c1ad768b2e0a47baa4da4c06b7b9b0b9e2b289eaae2b0391f90bb57a69a483617b4a4a84ba8ba6ba6a000b538221aa762ab7342b76ae9b51ae81ac7a9a4983383d47a36034332d06a008,
  0x19e91aa0a51ac7bf29c9de9d5a85867b5386330e746a25b66080b73b7847a2ee57e2ef8883760d1b68ba49fd8191717bdb28a49b529340a57ba7be7bc06b2ee3760d1b68ba4a9ba9ab66089b670009340a51717bd339b24a9cb93b0cb0bb28ae2,
  0x18a4a5eab98c88b39bcacaa15a94352a5b8aeb1aabea13a56a9fa12a01b7ea5abadb8c17079584ba6a899a6c9e99fb14206b7c13c48183c938f7f1b50883a6d7538c77bfb2e9e9a6c2ee47b0803762f417a3d406e3d37863e17ba7be9fd1717bd,
  0x18c5a6f8aeb1aaa38b8b7f8d6b8c8a489984b8b700048f487a6e1ad94306d7c27a398a21148000495128b913912a6310b49eb4a94d94e2138258249c93e5b4fb3ab967f57fd8947fa241168a348925542b08c9903a60996aba03979da4f8d6b55,
  0x1a6c84ba6a9e91aa1421ad7c4128a6d1ac007a709fcbacb71a801af47432d7c04ae8868733885d124939533e8c4b0ba91a9a8c19203762f500049948747a2b30717c310789e3562ce55e17f9958047f78b289c89a8d38d18058ba03779b8b98af,
  0x17c7089a61a4c06b2ee47b0803762f417a3d406e3d37866e22b37c51ad7c4a6c000a6ba713e17ba7639200001ac9372b37c57628c53612eda6f03c6ec8b83427c28b785b06b7c180c7f4b298710717c386ea90ae2b66089a4db58b67170795a4a,
  0x1a947c79eaa69a4881aad4b8dba0b919c5b10ba6b0284ba71a6cb521ac1423607c882e784b41b61b6027d1e6a16a56b99a08a0cb5f9e230fa8d9ab9b68afb989f1835b46ae8aea8219e68b1aefb3b517a658653c93c79353601ac9980a400809f,
  0x17cb1869958d32431858d28d100035a34e2487f80397ca09581517109400081381216e4867c90068e3171094a0fb652bf45304e13a80206d13f06c13d06bb1bba39a8ba2b92a68a679e4a639e29e19e0ac89e784387baffb6487ab12afeac7b5b,
  0x1a730377cc4027fd7fa5542b0241401a31894896892462aeb7ca9bda0a98e9bf9a89a4925b41a1eadb9beb1352113720c0089299289b6a14a04a0296a81599683585db69b8cb0a8e5a0eaf759b58a93538e27a2469df998812a3ca30a72003170,
  0x1a5982f1707cb8e5b15b80a09a9f4867c9996b7eb69b8cb0aa0eaf759b93538e38a38234227a2469df1ab812a3ca30a720031787cd3ff2400098047f77533ce13c7ff04244c2a62451635502a78968938a49bb44784e35f35634e349248246803,
  0x18f0aff98f87b8359709bc874afd8798839febaaba1a9f821829376a6e1ac1ab943a33a2709e7ce17f55f2ce99524147b7f5a7b453ab87cc8047f73481a7a1c9269244b50d831525651d13395392d92c9a59a89a4990925a158f2a13a5da12a5b,
  0x103900513b7d03655c421e38831448c0a19b832027384a912ada7f580b9563546b07f7835b97af880a82180795534d7f927d7f89baa7310aa2603900534e7cf4242787779c69c71787cda688438fe9239008ffba327b1dba0eba2b92a63b15ac8,
  0x100058b3b69baa2631b7d21635502ab99524140144d042a3113b7d08944502b480423f167ad387d83d34f89124620aa7310a0390055547d196e47f20f47b20d4782409541715562bd91294e45304e7fc87daec94d83d34f24624223e20a14210a,
  0x17d2a63b657cfaa89ae8699ab9969bf9a83481a79279908d627c784b49a16a0eb61b41b60b5da1da1ea1cb45991b3c99a8b1b6a5b89667cea5683585ca01b8cad4b7aa67ae8818821829a6e1ac1ab943a2747a7d3098a0f816835b038dd82199f,
  0x1a7144784ea6b00306b7d67ce8568543607c887a8779fe819b7f80c9c5b979deaf882184ba6aa4aa6ca71000a6b09ea331ac7d524c827a4b517a65865008006a743269aa90035a2d79325621854c61104920b37fd7fa2411683267865547d131b,
  0x1832a56830a58a4c06b7d687a816877b9e37eb92b15ad4b8dba0b9fae6a6ca71000a6b0037d700aabab55a4fa5bbad8a41707938c81ac7d507133527b1dba0eb5d8f09488169bc91ab9e37eb92b15baa4af0cda9fa74b7e9c58839deaf8b02a6c,
  0x17d890ca1bab77d94af0cd869a749c581aaf3ab6aceb7480cb979deaf8b02a71a4aa6a0037d784ba6c84ca756e384598facb10f9dd9af9381ab0050a17d99d97c20717c38c88359701ac7a9883a4db58a5887da4c83d4ae24694300806a7d8002,
  0x12422a7241819b28a038293762b396f5d07dcb591ad6aca709fcbacb9332d7c07f20005b23aa3762ac2aa2a82a61b00a57db7d31ad7938568543601e627cb629e2a25b60a0eb3da23a16a0d926a1fa39a24a1ea089f19e6b3499a9f6a22a1d06a,
  0x1a07070a7602383483a00010e10a1084247df12ab68ba481b9f81ad7dd9f15d07dcb0ba0386fb8a7f396f06b3767de3e18837ba3c687d6293c49ad3c938f9d6b5032d7c0a6d0a47950005b23aa96f1ad7dd7951ac7630a57db2ad2442ab2432a9,
  0x1128a6d1ac8200fd38931248d0a03212784247df83983841f26f31a0974863093822125be6cf4c036a86381fba481b0a4873770a25b78b738c42ad1ec2ab1eb2a91ea2a71e957e2ef47a2ee8c13767de9fda93b36a9ba9fa709d5b8eb2bba7b95,
  0x18eb8964622e191632b293b0910701b41e26e9692467c28078c88c6a5fa608d1a5e8ba805aa78b903779badd8c5a6f8b88b7a4f85ba7706b2eeae3b833761f1a9f9d5b889fcb6da797eeba6badba894492103c5b37e2128a6d81b0003c91ada77,
  0x192f50f8d124645227600aa248ba8b4a5fa60a5e27b19d5883058b9b2d79b8b18b38b09d71770c4b3157f2f290ca1ba4f8c5a77a6f81ab778b8a9fa709d5a5ba5ab7e9fcb6da797eeb1cb958b7a56a75a4dba58339b41ad17114203c06d7e304f,
  0x141e26ea5fa609038b33231caa34a2503979da158c9abab55ab99bcb9e352a13a1206a9d97e387a5b37e2a4f85480ca79a7781a8c2ab6a9f9d5a5ba5ab7e970b2ba99ba6badba89449213617e418e32b2935662e1b0994610701b41e26e96913a,
  0x19217e61e48c9a088f29f1b6e8f05d038ca09a57a4f9bcb2385d832a5aa59b568a484ba5b8168c8aca9fe9f53617e4a7781a8c2a92a9fa70b889fca99ba6830a58ba80009211ad7e54897f599e24719589410b02710d01e10701ba0b892426280,
  0x1855a747f1852850851853a47afab1dba1b709447e97c3a4da58830170795a771ac7e786fa7081aa7eaa29fc883ba9b6fb6b0707e6000a78007b931af4747f29f87f19200003aa2b31b01aa0711ac7e77bd9f81ad7e5a70aa29fca99ba6ba8000,
  0x1b946ea3607c78c5a6f5bea4e30bb652bf45305231b7a78309e7b64a03b5fa641ad7e99e29eaa6981ab7797244703da9f855a74b88852850851853a47afab1dba1b700000a41717eab946ea360762ab73421ab0cdb51a77a69b0b97244703da9f,
  0x1914a8a95991348d31434e2bfab4b15956453052a96a867d93542c8b5b9fe45905909f7c79e73217b63616eab6432c7e0a03a56b5fa641717ea1ad7e99e29eaa69ae3aaeb7a97244703da9f855a74b8e852850851853a47afaae8b700000a47eb,
  0x1b947c00a47eba47b1dba1b700007ed91b32d91a9159e51767c9a0f
]

def certLeftp10 : ℕ := 0xba5b95b7ab7ab0ab6bb1caecb67b63b5eb01a85a9fb27b54a83aa2b48b41b3db3ca79b38b2ab26b1fac4b11a89afba8fab6a79af5ae9a9fae2ab6ad2ad1a85ac9ac6ac2aadaa2aabab3aafaaeaa3aabaa9aa3a9fa9da8fa8ca87a81a789ada5d883a76a758b08d681fa5817b8f61f07f2863a22a11a67a16a0d9147a588888783015ea61a09873a4b9e90d01281db8788837888479dea25a11985883948a1ba1ca16a23a20a0ca1da109269f69489189468ba88d8999488169fc4419fd76d73d8ed84b9f29d68998188839f98419f41279ef9da81e81c9e39de87d2e48719251e688f1279e174825f8fe9707f486e9d473f7f281984173b8e48c24258b188587d82191a94181687487598c8727fc8858479af9ab9b681a8727fe9a79908b088387d8477fe9908838467fb8218629758ae9709678dc8b48b28b08ae90a94d9199478a08748788c37f493f8738b587186e85e81687587681983687787291891391090685e9018738198ad8f88f38e58168ed8ec8858e88168e38e18df8db8d78c28718c185d8bf8bd8908b38b18af87188d7f18a88a181881888988786f7f17ee88087a87887687387281986e83585c86b86982b86586085c85285084884683a82f82c81d81b81a81881480f80a8087fb7e87e17e07da7d414003c7c673f35e2467687c01427bb2a47b17a906a4137637a25bf08251b53809131d0a04144130a60790022f53c33bd0a306f7871457993820c176925179779675575603b7535bc5b81754963925ce4cb35f14232d07008d4c106a0001ad1b806b00500507014278206b3387551704c017700806b7771ad1ab08b1a30843083013002f835235e34c3484ca0b735634d2073000832f730b1d732e32d2e632630b33732c03c2791fc1f12f72ee4302130037692961aa00532d7631af34976212a0032972497563cd3607557543e275132d07145338811a7442eb74674524c20a74271f00732d74106d33e25329a00073d3183144ca4b84b40a36287bb17b10f71f09f42242329c17014132b42f0a01b00e31d537029d1770a10fa4300d838737617078775371f0007323c74137311d52471dd3320061cc1ba09810527c0260ef00420e20d52037f27d17824372e00903617372b11a0e30ef0b00951ab72926b7281066ec27b7241767871a91a71a51a34ae3bd3b73b43b03ab62803603503400200940b1423d617021114f28c32108317338e05509e14541e27841d2c40b00a831e03b7877530a41ba2bb13a1c33bc24500813900313d1424b448925e02f28b0bb23e2dc06a4261ad0a47167142b27bb27f7870007134bb0a03b60a47123b11aa32837711209e13d00013725f6b04b81332560851fc00a34d3784130703ed3e327d1ad0a13933831dd11c2dd18e0bb28b02f00401901725e08e3052072533560b30a109807d1b00e50013272f123437936f4bb5bf5b30a05bf38258a34e3b51ad4201c831f22936e0380370a100514207003c27c7071b51b40951bf1bc30d30c31635c36535d0f10fc17416e70318617016f2d72bc48648d3895c54c035442000a0d01ac3410033433ba3b41f219b19a1991980a406d0f135c21330c17216f11c0e50da37e3513483bf3d417a17617051a4fe14213a2d62a41431121070fc37736e23422932731e3ea1ad06d06a04a0482dc2af3496fe36634639a1761790c30c04740070a43a16f63e02134136e803d0063df0ce21e1f236735e34334235d36609f3ae3a84493dd3dc20d12e12f12c0000073e424c0001700060c209f09c3393153d83d70023d306a6ed03a6ec0092ed40a40740940832d0006e91426e70201090053cb3ca0fa1106e50083cc3f33f13f271e6e402302001d01c2736e36e20046de30c30009408b17707b07a0786d97ba10d00029810f0070090cd3e81af0cc0cb0ca0c938f3c43943c63da21300627c1781742751e31e21e03616b405004f0580552bb2c400116914414134214213f0390093d23d016a34223e6ae03c0053d17523463e178620f69e
def certRightp10 : ℕ := 0xa59b1dae3b7bb1db6ca99b1ca83a81177b5db0aac9aa25bfa59a9ea21b42b3e948883b39aec951b209e5aa2aa2ad4835afbafa991a9086f835ac662893a841ab68ae908aaea9f8358e517a8aeaada90aaaaa481988aa9082da8881f9eb8478e59f29ad9d6a1b85c887a618ad58a2b181c784a39a21a010bba0c9e531b9f40d1a5930f82fa5da5c8668334ae4cc32a8748a413a9de9c5863a2085885ca108b1a1da0ea24a21a0da1ea1c90ca1ba0d91a9478a08719fda0c8a09f22af8993601ab03880c9fc9ad7fb86f9709fa9de85b4cd8839ec81f81d9ef7ee9de4638c242659d8c51ad9e400331992385c88381982132c81b81a87d42e8e58ae27b9b58728838469489038458798788338c28838ae87d71f9ae9908af8ae0369a894899a8d67fb8419949917f187d88387d88a97681a7f194687b8908b38b18af90c94e91a9189008ff8758ae7fc9409391768c388d8de8ba87487888d8278788c39199149119079028df8fa8857fb8f900a8f28f08ee09e8718e987b8e48e28e08c58d88c38728197f18c08be8058b48b28b08ae8858358a98a286e88d86288881981888315d8168798770a081a87186f8187f186c25182c41386185d85385100284783b83082d81e81c7f281900081080b8097f41420a517032d30f14206b1aa1ab0a13423600a532d24734217506a2ee7961aa20b36648013f14117959335e27527348e47b06a0713bf3ba3943e13d63e027d21349817000554b51703c0093e03d037f35200632e32d23e38311c16e34216e1753783ea76932d31b07014013e0a11ad27d0a13943601ad1c31ad03c09f1792792751712771750715884845845bc6fe11c0e50da16f4b84b45bd38117348048727359a49656859758b59c0000a400a5b95b337d37769e7420a006a0031ad2962970a47125b809f3950a400539414375300032d1ab71f17900000227c5d04cb10603b47b10b30f2104303cb3c729a36100207130e0070080a511a0e30d837e35139a3dc3c63e13df3ca1702752770091ab72d11a28b34234c4b935b5c73431ab1424c029c3144cc0001783e13e03df3e810b71f24c00359672e35e59a16e35734f1774c23224264ba10813d1391375ce0001ab0091412442dc55620b32a31831b49248600017352310a02f54a00a4983e43d70070cc0cb0ca0c93bf3ae3a83a139a39410b10910729600003c3e206f1aa00820b5326e348131b2344583493d227727c27535417317548f3d13d03d413a58a34e14259000000920e21100052217710d10931910742e32a39235f46317900014241d0393c66e23e13d83d427c36635d3bc1aa1ac3b51ac5975cb4c63480053ea20d5205540e520f51c31437c27c5b84c73ea14278771f2b324717723e5ce59b4cb35f56749732b42f10610d10941c3184843800095bc32732131b30f5894b903649347b38f5cb4c336735d35e34321335c0f11ba3b627d27b27959338b5c72bb00100313c1700a406d00045227727517327927358b4875915bf5c50a14ba4c017817023f2452432415635570b009c31521e3650fc17727a3433ea4af09e0a13c33bf5b227927727527317007034f4bb5be38209500635e34c3484ca4b84b43c67871ad17817413f13d17814045f03d6e735b3573554c74c35ca5c638e38a75327c09f13b14113d46245034d0370a10a53b042000617516f0711ae3463b43947873df3e82466ec17875330f3893775c55bf5b34af4bb4c10033bd3b71af1b10a300820f21120b0043cc71f0036de17a17617317516f49948d27f17b06c78717059c03c34324603d24523f2432413616e744700044742400400010f00732132721121021320f20b20d00010b10d10710b1094250052b210c41306d06b48648500617517316f47b0000040020053cc3cb3ca30e71f0071a91a71a51a34cd3c83ab6287bb38317275217a17600a27927727300046413f13d14113b45345903824323e00500014400500124224903b2453492465552a413a1450004ae7bb000008534

def expandp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2030 then sym :: acc else
      let shift := 12 * (sym - 2030)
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

def fp9 (x : Fin 5 → Bool) : Bool := (4240476288 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp9 (x : Fin 5 → Bool) : Bool := fp9 (x ∘ permp9)

theorem depp9 : ∃ x : Fin 5 → Bool,
    permutedp9 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp9 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_false : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y false)) = fp4 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp9_true : (fun y : Fin 4 → Bool => permutedp9 (Fin.snoc y true)) = fp10 := by
  funext y
  revert y
  decide +kernel

theorem lowerp9 (s : ℕ) (h : HasCircuitSize 5 fp9 s) : 7 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp9 s :=
    Rename.relabel_size permp9 fp9 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp9 (Fin.snoc y b) ≠ permutedp9 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp9 s depp9 nonconstant rotated
  cases b
  · rw [eqp9_false] at reduced
    have := lowerp4 k reduced
    omega
  · rw [eqp9_true] at reduced
    have := lowerp10 k reduced
    omega

def fp8 (x : Fin 6 → Bool) : Bool := (18445330104990089216 : ℕ).testBit (tableIndex x)

def permp8 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp8 (x : Fin 6 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 6 → Bool,
    permutedp8 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp8 x :=
  ⟨wordInput 20, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_false : (fun y : Fin 5 → Bool => permutedp8 (Fin.snoc y false)) = fp9 := by
  funext y
  revert y
  decide +kernel

theorem lowerp8 (s : ℕ) (h : HasCircuitSize 6 fp8 s) : 8 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 6 fp8 7 :=
    widen h (by omega)
  have rotated : HasCircuitSize 6 permutedp8 7 :=
    Rename.relabel_size permp8 fp8 7 enlarged
  have nonconstant : ∃ y y' : Fin 5 → Bool,
      permutedp8 (Fin.snoc y false) ≠ permutedp8 (Fin.snoc y' false) :=
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp8 false 6
    depp8 nonconstant rotated
  rw [eqp8_false] at reduced
  have := lowerp9 6 reduced
  omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282362880239311110567515898519748608 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 14, by decide +kernel⟩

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
    · exact ⟨wordInput 14, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp8 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108169__k10

theorem PEqualNP.Outside.V_meta_108169__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880239311110567515898519748608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880239311110567515898519748608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108169__k10.upper, PEqualNP.Outside.V_meta_108169__k10.lowerp1⟩
