import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108248__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (65192 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 1, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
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

def certLeftp4 : ℕ := 0xb9fb9db9ab95b93b91b02b0caf9b58b6db19aefae0b5db55b4db3fb02b24b23b1eb0bb00adcaf1ae9addadbad9951a3d9d1ab1aaaaafa21a278878b089a8f893a8d29159f89728ac94f9d79cf956a67974a50a1593ca6094ca40a61a66a248ad955a2aa5a951a30a5ba408ae96494f9588aba4ba47a45a438ae8b094e8aa8d8a3ea3ca3a989a21950a33a2da2b950a22a20a1b9438c495a9d79568cf9ec8a78dd9058df9f89db8fa9ee9559ea8a39c385c9e39d78d696195498a8b48be9359679629608dd99a9a69a399593794f98d88e9b698b93396195a95595398798594e98197093998c96498a96398a9599549869888b88d687798f9388919339579539508d78aa94898498385c97794c96793496396095895695495295094e86193e93691891490e8ca8d78b78fc9088f58ee8dd8e38e18df8d68c88d58d18cc8c68c28af8aa8a089588f88a86388487887687286c85b85617681b84c75343021300000530e7ed84638a38235e0fd3b44df1af0a57873de3da27338503c06b83383214482f5bc4b934d1e50031761053010540058103ab82400545855d52300413c14434f14431a81609f35a3543480714c64c04b43c925e75806f00000881080400055638b03980680327c80219f33330e5bc4b42b23563c83c23b40a324903b4c216f00037d0a313c03c07011c3a52327fe7fb3c95170001ad03c7f83d512624145000a5ca4c74681050fa7d72c013c1af1ac6280a57bb17b06f78703b7530003574390a12910884db0c60c43870fa7bf35603c3c53aa45538b7ed0070e10e00df0de7ec7eb3447e704f2f87e534d1ad7de0001097d771f19c19b18a3c90712683e33e23d110f1097d01767cc1707c617538106c0bc0bb37638107632e48b48a44f0067bf0707be38b2464880923b64b131f38631103c2093840c50bc1713ad3891ae16e0a406d2001fc37b0bb58010e07003c00837f34c38b7af2a73eb00341c10f0071080960a10013f342f24509a21238d2464c90770013573603571f80040a02757997981ab3b10cd23c00648f0060ee3bb3ad2a72a92ab2ad6281790a22072030c50c335b35c38037f2733de12f00438337900210d2b200507049009b35579179078c13b7821b11af03d2b32930e33a139d39e4a54a44a34a64530000a178014277f77d1790020080224321681610112b32b62bd2b429877910d7784bb4b10a00c747d06c06b3860863ca3c13c23a73a615c45903407671f42a42341641140a4033fd3f84484474314bf44c1a93ac3b11ac76743745c0342d408823c3b129f1590081622b224727e25e10f2532322273ba3e73cb5bf5b55b30a009f10313a2c22d43bc3bb3b73b43b03ad3ab0a36287bb27f17b78775321300745b45a03502b02101c0084902771e91f41cd3710060070cd1d91d835335237d36734709837d75e1e51e237844a35237d06e75808708508434708a17517317116f47a07043e34634217700237816f0a009909838848006a06d49144100038638107000644244b4380b40aa0a908d1ef1d437036734c36834d38237834227d1033d03b50a13b50a221174e27948e48d48c17844378674b74a74913d71e1400f00e511c13112611143b1681ae06a3211a42447411a600506931c03635273f1b33261972a835503a05b31634e7ba73c10700511a10c00007106f0643013251a62bd00371b52000617317817471f10b00028d00a00943643547347547471e04505c0542f230d03734d14414134223e14213f2ed03900943d19623e00100543c2ec7523427183a120f709
def certRightp4 : ℕ := 0xba4b9ea2fb20b94af3b33b0297aaef866b6ab69b58a49000b4e9fc959b2593ab1fb0cb0aaffaf2916ade8db8d3953876887ab28aa866aa59d188a9378879d18ae8d39168c4975a4d94c95a8ad9d786697993ca608aca509f88aaa5aa679c794f956a21a40a2a9501448d693a93398a9d7938a4ca48a46a44a278aba308d6a0187aa3da3b961953a2aa34a2ea2c9522b31aba1c93ca159cf9599589e738f0058b89f506a93c8f89ec1729581768a68cf8d685a9cf94e96295798985596e93c06c93396394e9bd9a59a49a293899697089193998c96496098a95795498698895098494f88e9b698b96096296195a95695398794e8d794814393a98d98b95895598594e8618fc87641386193e8c396893b96496195995795595395194f8d693f93791991590f90d8b88dd8d69098f68ef8d78e44848e08dd8da85c8d28cd8c709e8b085c8a787000288b03600447687700003885c21044f1400a443c70974984628d29138b75378648f48537d4b50714bf7de44c4c209f5c706f06b1421ac47b00038b2473ba1055890a08104b934d45113c27c40309f13e81b3212b32b40541ad35731a34f0091427c613c1260fa7fb3e23d04bf5c238644c45503c1770047f800055603c00917737d06b31b5625573d03b63ac4bf13142f41c7ec44b43d4397f87fe38b31813e09f09f4be4b15b416f07100077874e2b31424c25c44c100971f27a27e3e723f34c34810c42235a3f87de7ec4317ed44c44244144b43b43937d75314200530e00917517148f4b524638b0a14ba4b07537860a51ae1a91a71a51a31ac0a434e03914144c03737827d1af7d000442343624324154c5c37c63885ca4c65c44374531ab17827b0a017900638937117317148c38613b45e27b27971f17214116e27538f31127547c5bc4bf37838937807035659248f48d0065b838b24617410e07035427759048d58e1ae0a406d03906b06d00016f0034cc09e3bc79143600816f1730364cd3c800931435a59634214313d03835b58858435310a48500a06b37c0004b44935b917037f16e3114234113f84a34a44a54a643117527b27317316f48458859248e38a5c64c310625e2532320007914bf0a127b17748110d32345b00527d24323f76700500930f0a54af5b32ab2a92a72ad71f7781ab10900044755e00606a20a10b71f21120d10741f0075275234150050044133ca3c13a617736734c00238b1734bf4bb5bf5b54b152120b42b45f4353c23be3bb3b73b43b03ad3ab1b10a36282b27bb0074b43b51ae14321320b10742a17737c5b831551d21020f52338038e38731b3833793775bc5ca5c33c13c23a739e0034b94c732132742a41c41641140a4033fd3f844743144c44344244b44a43720d20b42b42541e41d0a417900a27527927358f17843217127927758448038106d07148138217334c27938275306b38607017517517116f47a17908808708608508434778706f37600606c38100617117517349235b35200217906f2ec38f38214217617b78775317517317116f34f34548b48747d58b58138637d34d3143184c04b80033b60a400851700a27727527349027f00027c32c43000500014234534335335635434f03b5261b013f45824524655d31f14013d45832535555b32255e55531935703c13d4573520001af00400031f10e00213f13b14145045a55a31e00055452700800617a17646400400400327c24610f00724124524375213b13f13d44945300134e23e00500024214400544600124224924524603c13a14503b00034423f4ae008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2133 then sym :: acc else
      let shift := 12 * (sym - 2133)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4277970944 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 3, by decide +kernel⟩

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
    ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 true 4
    depp3 nonconstant rotated
  rw [eqp3_true] at reduced
  have := lowerp4 4 reduced
  omega

def fp6 (x : Fin 4 → Bool) : Bool := (60608 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 4 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
  0x1ad300fad210f01010b00e10900d10700c000ad11b931e458004ad0443acf0005275224be4bbace1ab99a6df03dacd05cd566e213d6e0acb1436e91416e5aca342ac9363ac8ac7ac60005b23aa1ad0a598d25ad5525920d25820b257000212ac4,
  0x19a920d20cac520e21120f21321020b20c000ae115a178006177158d5ad5900036132d17aadcadb0cd16f0cc47a533000376272e8a0719a36f407153347b0ccad8ad71797031776fe1756fa1736f71716f5ad6376ad5ad040c005411d57516ace,
  0x1177aee40c30e4120066a9aed10eae504010d02dd5e426466d5dd5732932331b212ae8495d5c496007499000535431008ae605ad5b05910905810705700010eae4756ae32b200b2b56c02a77252a97262ab7272ad7282b172aae20007ba0711af,
  0x137ab135c73d05c23bbb125ba38f5b6379b113571d13521bab1034a18e346178ac7b0f1a3172e8f1ab206b0b4c361e4be60bb0a4b65e7d69b07b06d68d67b01b0049815847b0d0ae6ad30097522b2736affe8ee8dd621af9a9e8ce8baf0aefd5f,
  0x13763645d14075b298dac73612080004cc49947ab2a0a5b291ad9ae240b2852a46bb27b26106b25037423457b24b23b22b21b20b1fb1ed6cd6b48e58db1a48b57cb19483558b1847f546b17b164945a8486569b1538b3d33863bcb1437e39037a,
  0x1d7117b15bd701aa178ad90a5070b2f00b2a77252a97262ab7272ad7282b172a2b56c0ae21ae736af0ad6b2e5b6d6d52c39520a3761641ae0071ad9ae1a3172e8fd69d6f628d6e6b5ac60004cc49947ab2a1b01aab290a59af40a3945b6d6d52c,
  0x1d74b38037ad2b2441b43842345c10701141541d109b374263160f431e1183100d93120e248255048a57447c53547e53e10fb36b3538737f37b37917700906b9b349bae400899ed6030e0d032c15771fb34adb0cd16f0ccb33b07affaf7d73d72,
  0x144941f02dd5b04010703e42646d32312b48f58938b1d3aeb42c4883291464955a4d6d9b337a17a37e1903861bc3911f437816f0089abe9232d158aefb3fd59b2fb0b4be60bb0a4b65e7d694c361e1ab74de91e90ae3ae2b3e628d76d756ce000,
  0x148f58942704038b3d3d7d02daec41e4495c73d0aeb42c48831b1073571d13291464955a44875654c361eb15b14b13b12b11b10ac7b0f1a3172e8fb0bb0ad69afed7cd6fb3fd73d59d72b2fd7bb44b43d7a070b400a59b51a738256548610731a,
  0x12615692c900036134232c30fb522479bd751142b5605f13f05e13d05d13b73cb5500034223e144009b54b534f60394c345b0a444e07a00035734ab52b511c5b50b4fb4eb4d0003bcd7eb46b4c59cb4bb4a35a1e6b49b48d7eb46b4512b32246d,
  0x11ab2054af5bed89b72b71b70b045b2b6f52f47a0d1ed0d86d85d84e94e93b69b68b67d81b64ad1ad675232c1ae0a4070b401779bf005b631436eab62b6124529eb60d80d7fac9b5c55d4f1b5bb5aacab5934230f246b589beb574a003752454a,
  0x1b045b2b6f53057e2d127a734d66d86acbb82d612af723b814af1620007ba71e34230f2b32461761420a406d0371ad9c5009b802412b8b7fb7eb7d5564d3d8b9be2479bdd8ab54ac9b7ab79b78b77b45b4cb761acb751cc1a31ca1a51ec1a91a1,
  0x1e9706db9e007e96b82b994b9b98b97b96b959c6d8eaf4b93b92b91b90b8fb8e32c30fb8db88b8cb751cc1a31ca1a51ec1a91a11ab205d89b72b71000b8bb8a3ae3aa32c30fd8db8809f9c6acc0a4b87b86b8545a4f6b84b83b7ab79b78d89d8c,
  0x1e98acbb31aca27c1add92bb1b46039bb0accbaf071bae44d4babad349184bacbabb94b9faf4baaba9af0ba8ba7ba6acb13d7e0ba54800e7aca3ac2b327c1ad178ba4b4603916f9c9ba30e71710df48154aba237d386ba15b95dbba0d91e98b31,
  0x1b764af5be5b2b6f53057e2d159d35727a7341ab205b772af723b71b8cb70e9ae90e99d7fd95d94b31b9eb38b69ad1bba32c246e8a0a4b401429cb4ba44c071349184bb9bb8bb7bb6bab4b35d0ba9bb5ba7bb413f7fd4800e8bb3d939c9b9fd6f,
  0x1140acc73e13b73c13d73d000244242bbfbbe03d9ce4a43429bc446061acbb6903c6ed23f6e9ad1aca2470091439cd0092416ea2456ec2436eb23f6e91429cbb5dbbbbba32ce8a0a4b402469ccbbd6e82436e72416e6140d989c527d35ab54ac9,
  0x1006bc616f819140d9852427d2d357f530bc55b35be5692c94aebc49bd03d9ce24525f24325e24125d23f25c54a2611439cd2469ccb77b71b70b9e1779bfb8c0a59b5affe8ee8dd82d85d99d72bc3d7bbc2bc1b69ad1b43b42bc0b404319cf73f,
  0x14d3b78b72d9bb6ed86d614af162d72bcdd9abcbb9ebd1bd054b25facabcfd58ba406d03c2459d3b574a1bce00054a446b52bcd062144b5605f13f05e13d05d13b05cbccbcb6e8bca23f6e52436e72416e6249bc96b014509a456097bc803cbc7,
  0x1b751cc1a31ca1a51ecb72d89bd5b8ad8d1aa09f9d51c6b4c3544f027cd984d2b78b72d9b45809bbd44af162bb9bcdb6313f6e354b25d240bbd9d3b6dd86d61b5db6ad72b81b31bcbb9ebc824223ee8a144ba406d03c1ad9d41e7b45bd327cd98,
  0x1be4d9fd9ed9dbe0bdfd74bdebdd0a4bdcb87b85b8445a4f6b83bd9bdb144ba4bda08e4554e313cb560ba13f0b913b0b7461519bd9351bbebd8006d5ad59d9cbd71721a2007e8fd690a4b959d5d6faf4b93bd5b8a3aab8d1aa0a20a0bd61a11a8,
  0x15b3da4da3bf2da2befd973b6beeb3dd9dbedd7406b00909f9dc4a134299354b25c23e9d4b61b5cb7cb45becbebbdabc7bd8447bea6c4d82be9b78b7ab79b81da1be8b72bd609ebe79b2b9ebd7be61776c62476c5aed10e9aa4319cfe9b3b8be5,
  0x13bcbfbbfab2a1770a209e06bb580091ad9de9b337836f37a37a37e3903863bc5b436e5b63795ba38f5c23bb34416d34617834a18e3521ba4be60b4b65e7b09ac7b08000bfbbfa2b3bf906b0090a59dd9aa43149baf232c157aefb3fbf8bf7498,
  0x1178ad9bde0a59e09d60a15c8b44b080a49c71ad9debebbc2b6aae4bbbaf2b69aefd57b8b3c23bf3bc3bac03bfab2ab8d0a209ec020360091779df009c012472612452b3b61c0054b4a0ac9b5cda6b7cda5bfdbfcb5db690a59ddb81ad1b923c2,
  0x138838027c27a272e8a06b3919e2009247261c0e245297c0154b4a0c0d55b4e8c00bebac9b5db6adacda6dabe96b824c1c0ac09c08c07b97b96be79e0bd71779dfe9ee9de8d09f9dce8cc06b2eda8d7bbdd30ee9cc040090369e19b2b44000499,
  0x1bf45d06484cd207b7bc0bad5b8cb4ec1bbc5bd23619bdc1ab99c19c18c17bfec16e9fe9de8dbcbbc2e8cc15d82ae4b2ed94af2d7bb69c14ad1e97140c13c120092479e32fb27600a275342279320c11c1048c11dba5ad8b6bbf8b31bf6c0f000,
  0x1c2945e0b2aca35a246bbfc12c28bbd29ec2755d4efc2645809bc2500035434cc24bbf03713b9e4005b6013f07a4594ef44f4c255c2a055227d32046431643742503a41b021c23ea0c1fb87c1eb84b7db79c1dc1c3919e227b35727d35959c5b4,
  0x1db3c3735d9e62479e3ac9e93b7bdb2b76b7cdabe96b82db1db0da53c4c35dafc32c31ea1be3c2db3dd9dbe0c2ce9c140c13c120091769e7bbd6ec2436eb142c2b9e4c282412b8b87d7fb7db84acab5934cc2a140c1235d9e62b3bca56350ab5d,
  0x10369e1ac9b6ab7bbadb76b7cdabad5e96bc5b82db1c36bffc17bfeea3d8edb5d73c06ea2d7bbdd30ee9c140c040090a19e86eab62142005b80b85b7fb7eb51b835564d3b7ab78c3fc3ec3dc3cc3bc3a48f12648710213d7e0ad8c39bf8c0fbf6,
  0x1c31c43c2ebe3c2db3ddb8db7be0c2ce9c0090709ea9dd1769d7bd6b2fb440a4b959dce91e90e99c06b2eda8d7bbdd000d74bde0a09e93f33915a2c38c40c3735d9e62479bdb774cc648b033955b3499157bc2ae4b6caf2b64db6b6871fb349e7,
  0x1b31e970713769ef00adb6b68b3fbc6bf727930527d311bf5c4b58c56cbf23843b1c4a5c0600c494bd1afc483514dbd8b4e74560974550904530891409e8b54ac9d82b76c0cdabad5e96bc5b82b99db9bff5b3c46b969e9c06bdd3bdc45c44be5,
  0x1da8dbaac7d701add74c4e569487102ad8bf84945a80709b2bd70003903821aad740a51769f1006bf8bf74945a8486569b15b14b13b12b11b10ac7bd6b0bb0ab44b06d68d67b013769efbd7c4d0709ead97d7cd96ea4b38787bedd74c4c9a3ad5,
  0x11436ea5652b8aca35d3420382419f6009c0e245297c01c0d55b4e8c00000352c53248c2ac52158ae6e92aefb3fd59d5a000b39008c510d047ac50158ea5dbcd60071c4fb349f1b14b12b101ab74d2af723b0ab15b13b11b07b0bd97afbd96dbb,
  0x130ebf90a4070c5806313ab560974494a813f07a44f4c34574e7bb8bb7bebd82c15aca352c53344247036c579e6bc7c5603d9f7c52d7fac903b4a2aca35db5935234cc53342c559d1b55143740000342c2a14403d9f74a303c001bcbc5403b4a2,
  0x1b88c60643ea7acd0604cd20736152b4640cab923aa32d30e1adb8803d1439fb0601429d1b55c57c54c5d3291464955a3dc25a5598348c55b79d8ac0cdb2dc1b76c1dbfddc0db0dbfdbec59d88daab94e8dc1caf5d84ea2ea6b68ad675249932d,
  0x11add74bbec04c644d7bd0bd4bcabb9c0ec01bb8d7fac9c0dc00bb7aca35dbdb34ac63ba413e0393469fe25f244c6225e24125db5dbbb71f6a924726000741223f25c00030ec619d9b79be9b73be8ea7acdbea9fb000b8b3b93aa32d30e1ad144,
  0x10a564bb49c6fb4daffea9dc6c6e179708c6dae44cc208c6cb4b590324c6bd84af2360527bd3c6ab2eea8ac4ad3c69b81c68ea6b68aef5682c8bd1c67d5f353347212bf9c66039ace245a01006bf8bf7da4dc29d4b32bc7b31c6538324624223e,
  0x1bcbbc7ad371f6a9c68c69d5f752347246242212bf914213e09fc04ace353a02b256d610b6d3c7fc7ec7db23b22b21c7cc7bb1fb1eb1ddc9c7ab1ab18dc8b16c79c78c77c76dc7bf548d57fc74c73bf2ba1c58b4ac06b4ec72c71befc70c51ae6,
  0x1c8203cc81240b2852a46bb27b26106b2579610b780bb9b63240bbda01b23b22b21b1fb1eb1ddc9b1ab18dc8b16c77c76dc7bf5bebc06bdac80b79bf3dccc73b78bf2ba1dcbdcac71b72befc70ac9e91dc6c6ec6dbcdd84c61af2ea2e93b68ea6,
  0x179610b780c25bb9b63240bbd29755b4e8353a02b22b1edc9b18dc8b16c76dc7bf5c06c80c6ddd6ea6c64c0edd54b2c849fec0deabb51bf4b79bf3dccb78bf2ac9bf1dcbdcab72befbcdd97d7cdd3c61dd2ed1e93bc7dd0c4cdcfb81dcedcdbb1,
  0x134c4cd55f2a4554281c8c241a04b7ab74afddd8ba6d7fbc7b8171fb353b434b347c8b24624423ebf9c8a10a108c89b5800513ea052795524c544f078bb9acbb63aca34bba413eb58241a0455bdd7c1bc88c87c865883004b819ac8534c4cc10d,
  0x1c70c61d66eac5862f7c6dad3af4d82b6cdd1ea2bcbbc7c68ddbb81ddadd9b65aefd5f34b3472462441adc8ac66c8f177a07009b5dc29c8eaca24624423e03c13fa0643cc863190fec8548555b10d797c1bc8dc8713b0a25883004b819a45a4fb,
  0x1d77de0d95da8ddbc81b81dd0bc7c4c000347246dcdbb1c8203c244a09006bf7bf8bf5bf6c65383e8ac92a05b24b22b20b1eb1cd6bb19b18b16b17c75483552c76bf5bf6bebc0613fa06bdac80ac9ddfc74b7addec91ba1bcddddc72b74ddcc90,
  0x14e8c27bd1c67de3555282244a09eabbf4ddfc74b7addec91ba1ac9bf1dddc72b74ddcc90c70bcded0eadc61dd2d82ed1ddbc81b81dd0bc7c4cdcfc68dcedcdbb1c8203c347a0a2f7de2becc93c92177a07eabda3de1ddec91da2da1ddcc90e9f,
  0x1c24bbf03913ba0b6d6c7fad2b21b22b24c7dc7eb23b1db1eb20c7bc7cb1fb1cd6bb17b16b1ac7ab18b19c79c75da4c77c78c7648355248d57fc06c6eb4bc6d5862f7590324c6fb4ab4ec73b6cb49b4dc71ddadd9b65c6cc6bc69c64bd3c6a352,
  0x150bc29244a0645e0b213ec2ba0bc01bb8c00bb7347a0ac91c90ddbc81eabbf4b79bf3dccddeac9bf1dcbdcaddcbcdd97ea9d77c61dd2ed1e93dd0c4cbc7dcf753c95b30c94d74c8a03c09fa0c4fb55f2a4de527b5524c5de444f07800035734b,
  0x1316312212c9600820d6d220b6d1c23b24c7dc7eb23b20c7bc7cb1fb1cd6bb17b16b1ac7ab19c79c75da4c77c7848355248d57fc06c6eb4b5862f7590324c6fb6cddadd9b65c6410d798b4ec73b4dc71b4ac6bc69b49c6a3524e8c6cc67de335a,
  0x1a0f004d5ed5ddeec79b19b16deddecdebdeaba2de9de8c98c40dd6dd1db4eaeaefad639138838337e37a35c34e27210e10c10a008177a0ec976d920f6d820b6d6ad210fb366a900741230f411b21b24c7db22009437b1db20c7bb1eae1d57320,
  0x1bf2c4ab5ec49bf345f50a34f4d3c38c56c370394e835d9f8ad5b7cb4eb7bc0cdb2c91bb6ba1bc5bfdc1ab99db9df2bffba0c17bcdbfcafedf1eafdb5c61d61defda8af1d82bcbb3109fa0cbc3c4ec4cb81bc7bd1de3bd0d70c94d74c8a03c245,
  0x10003b7d7e0a106d382a117e0c8db85b83b78ad8c3ebf8c39c3cbf6c0f383a08c060719efbf3bc5c38c17afed86dbbda8acbb3106d9c8c37aca35c1add74ba413e0a1037176a10002c920719ef06d9c8177a0e10b78110d797c8db604594efc67,
  0x1ed1e93bc7b31dcfc4cdf5dced74c8a03c1ada13ac56d520b6d3d7d02d21122dd5edf4522443d5ddf3deeb18c79b19b16b17ba2decdebdeade9de8c98c40dd6dd1db4eaebc3ad639138838337e37a35c272c9c00834ea1230958b566b78c3ec3c,
  0x1382a11df4aebdf3ae9deeb17c793190feb18b19de9dec48555cba2debde8c40dd6eae176a1013fa06db3c37c5635d9f8ad5c52d8ab4ebadc1bbc5ba1bb6dacc91db1c1ac36c19c17df7c47df2df6a0c245a0fac9bcdafedf1eafdb5c61af5dd2,
  0x1b955d0bd2ca64afca59d60a15d2bb5bb4ca4bd5b8a3ae3aa30e2b3d8d1770a206d313a1c780d7d79610976bdf8ca2ca1ca0781d7d797bc3bc8c8a10810613da19c9723c20f22752945f52143bb27c9f41cc9eae578110d797c8db85452c9da12,
  0x19d6d8eaf4b93000b91b90b8fb8ed8d0a2cae46b52bcadc9722d522447b2151bcacad0442cabacfb74b7200042641eb8a31221220a1abace09fa209f5caa35331bca9ca858f578de2ba1c73c91ba0ca7c9b0003bab8fc8b248c2a06d0390a1a1e,
  0x132620cc7f003cb2c9723c20f22752945f52143bcb1319198dfbd7cdfadd8ba6df9c36b99b27c9fc86bba3bc3ba3b43b2bfa20cd8d0a1008003cb042951c21c41801b106b256d710b6d41096d2df831410e008003caf007d8fd90c36bffb990a0,
  0x1cb84c31cec2332346710d6d852bcadc9722dcb2dff522443c9ac06c96dfccb7cb1cb6dfebc5db1dfdbffc17caeed8eb0da8dd106d9c8c4cb31bc31afbdf20a1acd92b410a131ba289efc4d787bed376d74dfc47a52e24bd556d542a04aaf3bba,
  0x16d11076d0df810e008cbfb256d610b6d31096d120aa28dffdeecb1cb6dfeb99dfdbffdfbeb4eb3eb2dd8af3e01bc3b38c4ccbed92b410a131ba2a308c4bcbdbf2e00aca34e2b31ac17806b5bfa29142bf6cbcbf316f126c38c75cbbc74cbacb9,
  0x148a1194be99a31e45852623752322d00058f4bb3ba2b3cc2c89ace005211a38089b831409dad8b4b254e26fbd8d82143a36aca361e0334f34632d313e0252b4640ca03c6edaca36132d247143a366d9d556d8af3bba20cc7fcc06d6d5b6d3109,
  0x159acc649213dcc552e24a20ec97a38c6e3524e8de3b4bbca35a50bc29c8e45e0b2bdcbb8bb7bebbdacc4c0fbf3bf0d88af4ac9af0bcdc61ba6d7fe04eb5cbfcc3ca0bcbbc7d704bbbfbbdb346c8b24620ccc2ca1c89c8f005142a39576c73c71,
  0x120ca3d005b51bc713da19ca0e05d82bbbdf8e0334a10e10b108106246a3ca39e05e02347cc8540acbba1bbbc70cc3ca4ca60004bb3bab8f361e0334f32dc8b20ccc2ca1c89008005313a3b6ebde56ec2416ea23f6e9b5daca246cc73e9b4938e,
  0x1022ccfc10c1bc87ccedd7e0a027cccb22b1e313a3b360359cc4b1c35632c35031159c5b4c0fae8ccb58c56cda3e09c743843b1bf1ddddca5c05fce9fe08b94d64b6cd82af4b68df9e07d83cc0cbfacfea6aeeaefe0634f32d1accc2ca1c89008,
  0x1aefcd2ae1e0632d1aecd4cd3c82008106a40a3d34ea29befafbd99d72aefcd2e0632dcd4cd3ca109f00806ba3f6d7d5b6d41096d2df8ca1008cd2089b831409dac5603dcd1a360394cd554284246a3cca9cd0c91c904b618d4820f531643341a,
  0x1c9ea40dc9bf4ccabf3c74cabbf1dcbc72e0fb6cd97d87e0edd3d82b68d99dd1aeeeb7b2eeb6aefacfe0632d1ae1abcd3c820081aca4139cc87ba8ccedd7e0a027cccb22b1e313a1cd6da3fdc9e09da1d66da9db5ad3e8cdd1cc0e0bda8acfcbf,
  0x124bcdac7e00021220c20acd9005bb8cd8cd7bb7baebebbdabc7e05e0236035935031159c5b458c56cccfc10dd73843b15c05fccc435632ccaac0fccb34ea29583540e13ba1b4ec1bc70b4dc87ca4ca6e1248c122cce312a20e11c88b26e1041c,
  0x1217106a3e20ca43c7c327a44b7abe9b78b79c601aca41dc9cabccab74be8e17d9bb6ced0e0edb5ce1b68d61e16aeeeb7b2eeb6eb5d7bc4cce0cc3ae1e15cd3174b410a01aba451e6cdde14b4a06d9b7b49cc649213db48d7e1abcdbb29327a44,
  0x1cdbb29039ace141a4a9dab86b83bd9bdbbbece3b2b540c80ba1e184b2c84a37ca4aca3ae361e0334f32dc8bce2cdbb29313a47a3ab81142a13000bcfd7a03c246a46a3a142a13e02b77347cc8540c06ba1c6fc70e12ca6ca4e11312422c9f51a,
  0x13e938e59ab49b4bc6cbd35622b549213dcc5cd9b21d6cd6bb17c75bf6b4839138b31b312c8b24721220a1adcdb039ace06ba4ba43b21c7cb1ddc9c7adc8c78dc7c06b4a06d9b7b49b4bc6c35a50b45e0b3b483bc39138b31b312c8b21220a1ad,
  0x1a4dce6542e18eb8b5eb60b5ab5bd8ab45b4cd6da4b141a4a313a47360527e1ab79dccbe9b785682cab73dcabe8b72c15246a46b70c58c60e19a221aba45d97ea9e0ee8ddd6d85de0e04eb7e0beb6eb5d7bc51c4cbc3ae1e15cd3174b410a0a4c,
  0x1af1acbdbaaef0a0a4cc4ee1fe15cd3174b411ada503a6383563c4ac98c490003b7d7ec1334ea4f347ce835d512495145c5dcbae1ecb2c7ae1daecaeadeeb18b19c79dd1cbfc1449359bba2debdecc6538e38837e37c37a31b27d247c9cce706d,
  0x1c1a0a0a4ccae1ada50ed8dd6e8ceb7e0beb6eb5d7bc4caefe15d7aceeced587cb9cece20a49cc4c0f34ea4fdc2a4d37d3865b95dbc15cea246a46c58b4ab4edacc91ba1dc1c60ce9c1ac47df2ba0dbfed0e08d77eb1dd6af5dd2b65eaeea2c51,
  0x1c57c54c5dc55cc4cdd35331bccf3452dc3432d3caaca9b50ce8e2358f578e2258153957f530ca8de2b4fd6d5a1db3495145e21e1ecc0cb2dffdeeb4acb7c73c1b379370bc5cb5ba1cb4cb6c91cb1b4ece9bfdca7c195b55c9c17cb3df7df2b99,
  0x1ba7ba54800e7ad8bf8de9c40cbde2935d5194600bc1429ce2412b823f2865642bcb8055e2a7b7f55628bc93b1cc83ae8da3e09da2da1d9be28e9ada9ebae99e16d72e0cc510a1a2aeb5dbaceeb38c14e26eb906a03d1aca520b41429d1e24b55,
  0x1eb8b60b5bb7bb4cd80b5ae1ab7cde1b78b45da1d8ce95dc6ea4b31b9ec4e00027dbcfd58bbeb5206da549fce19a52affe2caf7d61e16d94af1dbac14e26eb906a03da53a33ad2cd210b02710901ce2b41d43ce2a319198cb5bacbabbaaba9ba8,
  0x13b03ac2b31ab10eb4600516fa5a819ad8bc6aca27ce8a141a57006bc616f819bb027da54e1ade1b78da1d8cafed7cb9ed61c93da8cf0acbd9ac4eacad92bb106a03c1ada56003d68affaf7d67d61b01d72c51dba376a27e970a4cf0ce6542e18,
  0x1cf00a564bce00a1a2acae1ada56c1503da53e9ee9debae99d82ea2df9e01cbfceec4cb38c14cdfeb906aa5b01cc23e1dcbf009464c7bcb1e2fe2ee2d48c11d10b02741d43c319198bacbaaba8ba5e2be2acb5babba9ba74800e7cc30003bc3b4,
  0x14514cbd8b4cdcddcc4ccfb6ce2227b33dcf127733ac1be23c87b4a554284cceb49c885622b5cc641c027cc5ccccd9cc0e2bb21b22e2ab1db1edfebab4b35d0ba9bb5ce8ba7bb4e302736f54951424800e8bb3d93a5adc9bf3e09bf0da1c93b70,
  0x1e08d77eb1ce1d61d82defd94e0106aa5bc4cceecc3e26eb91aba5d004d5ecc0cb2d5de31cb7c96bfddfecb6cb1ccab6ecb3bffc18b99c1daf4dd1bfccbfb93cc3c59bd53bc3b23b03ae31b1ab10eb880085cca5c50a45e0b3cf2b87cd8cd7b84,
  0x1c3b48f126b86b83b78c3ec3cc3a487102c0bc18afdd77e98acbd9aaca1add92bb1c13c1216fa5ea10b5135da49b7ab86c3fb83ceac15c3db78dacdc1c60c3bc3ec47ebb1aca2a48f126bfcad809f5f3bf8c3cbf6383a08390cf3a5cbd2d97d87,
  0x1416017c23e1d10b02710702541d43c004ad0cf532acf4277328279305ccbc4bc74bf2cb9c4acebc4927da4f319284dd13574f6c48c26cbfc14de4bd4c25000582b8a35434c34432931b2b327ee33ce210ec13ce713ba5fa10b5135da49e32c3d,
  0x1c1dc1c3915a1583540141a60e30495142bb3d93a5eceaad5b7bc0cdb2ba1dc1bc5dc0db0ba0dbfc17d66e9de8debccf0c15acbd9adf5c4c00031bce2d92b41c020a1a6181a27da4fc48453089aca3b72b31ad178171c13037141a602e3312421,
  0x1affe2caf7ad3d61af1af0acbbc3dbacc7df5e2624617ad7a1ada63a08bf3bf2bf0befdc4a61c60e19a221aba5d06aa5be9aebdeb2de0defd94e01ceec4cb38c14ae1e15d7a247a62ced587cb9cece209b927c7fd13ec2ba5fc1eb87b7db84b79,
  0x1bb5bb42736f5ce84951424800e8bb3e30d93a5ab1cc93ae8c92bf3e09bf2ddde0fdc4a2acf0bd2e28bcb1ada63cc7247a62ceeed8c61d85de0e04ea2df9e01cbfbc3c4cb38e2617ad7a31ba650ba140c2b0b713f0b9000bbe13c460a64a13c60,
  0x1d7baca32832331a30e1acd7406da66b539e50394ccc8e450081bdcac9bc7bcd03d519460a64ccfe22c1bc87ccee0a02713da19cccca0e2be2acddcc4b6c27733acb5bab27b33dcf1e23b4ab49cc6cc5cd9cc0b21b22ba9b1db1eba7cb44b35d0,
  0x131b3432d3caaca8ba1ba05b55c9cddb50ccf34e308ca9b6ce34de7487106b681769c8de258f57857f530e22cf1dfcad5b4fe23bf3cb7bc5c1bb4ec73c91b4abf2c38bfdc17c19c1aca7c9bce9c4abfccf6bd24bb1a2cbbce1dfbea9eaceb2ebc,
  0x1db3cbbe3941e02bc23cb2cb0cc0cafdeebf2cb7bc5e38cb6cb4c4abfdc17e37e36df65f2bd24bb1a2e28ed8ad3d85d99dd1d72e0cbc3b38dbad7031a17ad7a1aca67bea0b4b55e24c573452dc5815390374d3e35c55cc4ce8379370495145353,
  0x1cf027b306c4bbf2c4ab87c4927da4fb8434f4d3ad5ceabc5c0cb79ebec17c47c1debbbfcc593c4cfee3de3ce3be3acf7a56e94acbc15b31e35c4eaca31a247bcfd5803c5cca69106176a08bf5dc2a6632246852a241d5522c42603f523444dfc,
  0x1ebbdf65f3aca5563bac03bface2b8803c5bea6b4d3ceac0cb78ebec47c3eebbdf65f3c3c383a08390cf3a69afce90ea406aa56b31e35c4ec15aca31ace2d7403c176a6a328ccbc74cb9e204f6de4d567fd27600ae30cbc27930516fa5e141a57,
  0x1e35246a63e19a6731ba65ad3ae6c4cea3afce0ee8dd82ac4af5d99dd1ea2bc3b31bc1d70d74431a6d19a34c4ccc36450081b94bdcaf4bb8af0bb7ba6b86b85bb6b814524d7bff0005563b2bfa34f1adbbe0390a1a6c4d3ceac0cb78ebec47c3e,
  0x1bf21aca22dddbe8befbe61776c62476c5e91e0ee8daede8c10e9aad72431a6db38787bedd7409fa6ece6542e18eb8b5eb5ab7cb45b86b854524d7dc4a6c038b534d334e308b6cb65de7e34c93d00487106b64b68aee176a6a382cffa6bc15c60,
  0x1000d049e5c8e13ea10c56bc735d9f8c5203d4a3ac9b7cdb2b7bbb6c0cb76bfddb0e3ec47dbec4e1776c609fa6ebcbcc7249d03d02d01a22afeea9eaceb2dd8b31be62476c5aed10e9aa431a6d1afbdf178ad917aa6fa56c92e05acbb81ddfbe9,
  0x16cc1796c8be671e6c103a6af3c8d0ae45ed9d066bb7ba6bf1b0a220a35c23c4cfee3de3ce3bd0564c62769562364d62564e38e59e30e4123424a206e6b5be60066a91ad6cc71e6c103a6af7526c21af6ce62b67262166d61f66161d65661b651,
  0x1d1003cd132bb2460095645162416e14610b8c8db5fcd8cd72452b3c27b5abaeb5c5554cde49e48d0f34c34a32823e142b58a76003d68d67b01b003c8d0ee3ad76e4749947ad0da74a6fe46b33adc32c4990066a9360529b07ae3b3e1aea221ad,
  0x1451395388d0f35234ec5334232dd16d1503734ca7b324b4fcbdc93e0006ba29d06b2e06fe3f5bf38835534e1ac070178a7aa2320ca24deeec3ec2bfccf6dd1cbbbc3caebc1d14430057afed87ed2eb0e4acbe1070a4008328a796ed246a3a753,
  0x142541d415d0f35234ec53c63bbfd1a037005a7d70327200a27570427770527970627b70727d708b6b787d07070d1900a27370327570427770527970627b70727d708178a7ac83adc3605255682c8bcac27c263549f8b5dd0627fd18e4d5bf465,
  0x1cecc93cbd06ba29d19c83adc3605255682c7de52825544ca3574f634ca7bde4ae6009489b4ebf2e00bf4ccac74b4dbefe51c7242c04db70d62106a1b0a1610d79bb9e12cc3c28bc7cae03d519b87cc7d14b84e11249e50d1be4fe4eed9465451,
  0x1df44bb1a2df331b442d5ca7d328a794140113534e4457094e10c86c483474ae106a1b4640c5bd4c2544b06abb9c28d60c16cc3b87bcbcaeb84bc7d13d14acbe53d87eafec4ea4e5234a246bbfd1a03cce735aa7ed1c105173128dea48e58bc98,
  0x1b2b587c74cb94c31ce32346752bcadc9722d52244306d59ccafcecb4bc9acbfcbdc96e8bacf2b13e7b4aec3cc3c3ece9ec2caebfcc51d1409f5f3753d20e54e4ee44d1fd1ecfae42ed335b356d1d2461ac178ba40a40085bea7fc5fa2409f5f2,
  0x1e00382cffa7faf2e57d14753d1bd0ae45ed949935b35635235034e34a2461acba40a4008178a81d1cd22d21a74070c5c59cc5100941330f161caed14b4abd2ce9bfee9bedae55d575972782762461ac178ba410e06a0a1a80d1cd22d21a74070,
  0x15682c8bd0bca3579b9c294640c713ec2b0b045e50835aa7eae6e92c16cc3b87bcbcaeb84bc7d13d14d7fe58d66edae52246bbfd1a03cce734aa82d1c105173128dea48e58bc93c83bf4bf1c74c72dc4a80277304279329c9806ba29b4bceccbd,
  0x1c59b02c1cb003915a9d24494148d23afeaf7ea4e523420a4179a84078d566e4de527b44e4c05524c134aa822419f6c16b87bcbb84bc7d13c56d7fe58bd9c2ad1ac8f038a83a74d24d23178a813514dc3534e4559290457096adc36052534f4d3,
  0x1beeed6d2b07000809fa88198e0ac9ea3e20ca43c7ccb7bacd2abaad29ba8d28b1cc93cbfae806b586e8bacfe09c74cc3e17dcad27e5be9bda9e5ae59e3f1abc66008173a87a6fe46ec6ada47ba86d1cd22d21a74ec64cd499178d0da85003b04,
  0x1d1ee3bd9fd9ee60e5fe5ec2ad1ac8f35da8a2b3bcab612416e1c8db5ebc7cc7b5ab5ce49e48c2a13ab5835aa89a3ec7d20ca43c7bc7ccb1cb7e2fd2ae2ed29e2dd28c93d00d2fe5de5ca87b1ccbfae8e8bbf2acfe09cc3ddcda13c4c35dafc32,
  0x1a88e57d14d19ec8e9de27ec4ea4ec7d1a008070a8bd1c13b17313a493d31c5ca1eb4be613e735aa89038a83ca0dffdeeb4aec3ce9ec2df6a88071a85c51179a84ce0bcdae6c61d62dbcd60e57bcbd14d13249d03d02d20e54e4ecfcc31c30d1f,
  0x1ec5e62c2a1ab17909f07103cce7106a8fb560c813f0c713d0c613b0c5465526145e4836035c142039a8ea85c51ec64cdd0d008178a8cd1c13b17313a49359bde8c40cbde29db3e21e1ecb0cc0cb2cafdeecb7b4aec3bfdce9ec2cbfbfce8b09f,
  0x1bcbcaecc7d14d82e53d87edad04dced15c8f0a4a902c8bcac29c8e5695254640c713ed340b145e50835a13e49259fb4ab49cc6cc5dc9acfca03619a6499a74ae6cd9d24ac4cd2cbfae4c16e8bbcbccad33cabbc7cc3cc7b72da1b5de63d88d7c,
  0x10081aba9106ad5609d13d09c44a4ae4584ed3460e435412347e54548c584dd5ca6312a20b4eb4de12e11004ad0466cabb26e10106a8fb74b70b04b02b00d8ba8e3619a6499a74d24178a8cbc7070a8b35da8ace0bcdae6c61ac4cbfe65d79e64,
  0x1e99e4aad1cbed35a6fd5a4999af1ab74dae2b07d19ae3b3e47ba933c8d0ebe3c2ded630f1ac1afa94a7c178a6fb3ee467bbd09e4d1af47ba93a6fe46b33c51d19b3e1aea221aba91b07ac60a4a90e9fedae55bc8d15c8fa92160ad3e64d704af,
  0x1b5ab5bbebc54d13145d36d02d1056435db5903ca98993bcd23ea9203da96bcbcc7d3503bd02d1054ad0f1ac246a970b913eb560904544e213d0b113b0b04615193519d9e24145e48d0f14203da969c7bc20a5754ae4af2e571afa94b69e9ae90,
  0x1ecadaab94e27ec4ea4e68e55ae1cbed2ba9b50f45f0b403ca7800035a326143a9a0b4142a96e2403ca98b50c5d246a97cdd27cd3a345c0fc11cdce13ec9e6627fc41e3f54a39138e38838635d3283262721ac070175a995164610b8c8dd80b60,
  0x1beaa9aca9ccfcdd27cd3a345e6fcd0c10ecbe6dd27e6ce6ba99db3e21e1ecb0cb2cc0cafdeecb5cb7cb6e4bcb3ad5c1be6ac73b4ebc5bfdc19ce9e69ca7e3ec1ac17df6a8835ca8b071a85ce0d14ae6c61bd2ac4cbfe654afa91c51e8bd35cc3,
  0x1d3f0c8140acc0c713d0c613b0c54655255682cad8ba8e3619a6246a92499a74d2435da84ac9bcdc61bcbd1303d753e70e65d79e64bd24afa91d23178a9bd35acbe583abd05b2dd09d17e5ecd4a9c99323ea76bcdbeb03da96c54c5d246a97447,
  0x147b0cee74d3de73e72e71d88afad61ea2e62bde173aa0001bce039a8ebcb361208d13b11ac8b0703d755b0bac6eccd973abd05b2de4747a0700a5a9f156d40adfec6178498a9e9afc51b07ae3d19b3e47ba931aea22d351aba9c3c8d0ae45ed9,
  0x1d4303a424464c23ea0c1faf2321322d4171f6c7cf4c39c0fc11e13bf3b4ec38c1a0a0be7a9f47b0cfec9e79d2ee5caa0e74d19e78b6daf5ebcec7070d42004e77ea0e76c1faf23172f5d4171f6c7cf4c39e6fcd0ecbbf3e6ac38e750a0be7a9f,
  0x1d2fe5dd3fecaeb4e8ded7bba35cca20a1c04175aa59f52479f9beb249d03d02d10352c5334423e03cd446e1b62b7fc8db86b805564d3b852472a6b83b7ee49e48bdb32223e14213ec12aa304ec23cb2ae9d5c47ccd9e1dcbfe8bbba329326008,
  0x1bfeaf1d3fecad78da9e8debcec7ca20a1c0471eaa6aa3b51e325c7ced58759332a323466d5c460b26c9fd43d45321322d41b78cf4c3ec39c3cc0fc3ac11e14d44cd6ac9bf3b4ae7ab4ec5bc0cb76c38ce9e36c1ac5ac47bfed42c37af1ec9e79,
  0x1c41e3f34e27ad46173aa7563bf2c4ac4934faa358b30632346631b442d5c43cb26cd5c86d43b513192fed45d41b7acf4c3fc39c3de6fc10c3becbe6decee6baa5bf3d44ad5ac9c38c1bb4ae7bdc1c0cbc5b76d19d42c37c19ce9e69dbfc47c17,
  0x13e9d28ce9c93bfcc990a574ec40e29cf6b6c5cc3f4c37ec9d2fd3fd88af5ed7c6538635c27a272070175aa9002cd6d00e5de5caa7bf2b4ec4ad19c1ac49d3f3bdc32beeed627ad4634eaa8a4fb6ccf1ecbe6ae75d3de73e72e71b6ed77e5adb8,
  0x1c3dc0fc10c3becbc1be6abf3af1d42c19e75c38c37c14e6de7decee78da0df0af4ea2e62247d46037173aab00ac39e6fecbe6dd27d3be6baa9ad527b6c7bc571eaa6c17db3e6ac73d19c37e75ca7d3fd88afcafaaf7ebcec71420a1c04246aaa,
  0x1aa9c7331a28a556a6bc3cc3acdce13e79d2fe5de5caabca7b4ec1adb3af1e7faaad42d44ac9c0cb4aebeb76c47e7edbfdbee74d19d3fe53df1d65e8dea4ec7142c040a4aacad046600543cb26c86d433192fed45d41cf4c39cf13222a6b7ee32,
  0x1aadbcbecc3abd05d76e47d47d485574830f6e7be690a0be774ee295cc3f43905a8495147e74d23e78afaea4e62179aae208b07360a8ebebbceac8ac60a4aacbcbeccaffaf7dd8e62d47070aadae7460003442e10d43d41321322c0fc11d4527a,
  0x1bebd00ce3ddeb7addcb74b70d48d4cd19d13d4be80e583c3dafc32d4ac2ecf8d9edb8d18e5fe5e486446278276e330a4c04343ab2d49a86498a9ec4d787d07178d0dab0a8ebebbce361408ac8b03ac7ac6b010a4d49a86498a9e179aaec4d070,
  0x1d48bcbb72da1e80e58e95dc6ed7d5749348d486278276e33142c0409fab302b41f44ac23ea0c1f00899e30e260d60c1ec14e8123f25c31a30627ad4d2e5ca8dd5eb8d80b60b5ab5b564a98d8ad2ae2fd29e2ed28e2de66e5c10454a4a1e34c93,
  0x1006002107ab4442d5c460cd5c9fd4300941331a30630f26127ad4d2e5ca8dd5e1caf1ce43212a0c1e3272b5c14c8de81b60b5bb5e55d4f1564a98b7be2fe2ee2de3454b4a023fd4eab2b5fb5ab5cb7cd2ad29d28c93d00bf2befe1ab78d33b7a,
  0x15c13b1c5bc3a38556bc1e564a98ac9c5acdce8bc06c1406d59bc55c0cb7be84b4ac0bda6c47b99e835cbd50c07b97b96b95ab3ec9e79e6648910ed2dd33e82e80e53ea9e0edf0d6fdfaed7bccc04175ab543cb1c00943741b020c86000318316,
  0x1617ecfd66af5dd8e5227a173d510375c6ab8004e85e77c1fe76008aa2107ab4319284c2631727d5534c2ae845008144e07a32232ad4527ad4d32cbdcb85141090b8731a28accbb834544dbb84556a6bc74cb9e20a49b78c3ebe94bc600d44c3c,
  0x127aab8c3dc3bcd0af2c06c14d3ec55c0cb7be84e7bda6c47b99e83c9be36dbed3309fab9e82e7ce71753e87d53c45d52ea1cf8d9ee59e3f173142106070c12aba1a434fa49b72b7ab74ecfd7cdd8e5214203709fab9aa834fa49e32bfce8609f,
  0x1106abc002d3e06b586d26d3bc74d54cb9175ab5ceb071ab03579b9179a84bdcd33b5fcd7bb8d4fb5abaebb7d48e84e7bda6d13bebe83e69da5d3fd82ec83b5ea1d05ed603c0360a1abb004e85e77c1fe76008aa2d45cdcc1eb4ace9b7d3172f5,
  0x109fabd004e77e85e76c1f008aa23272b5b5caf231727dc14e81328a76cd723f27fbae5554cdc0dbadb7cc0bbacd2a4b75e2baad295ba391ba8d2837e553d6d586c74c72b70beb0a1abb037abad33e82ecee88ec8df00a3d9ee59e3f173142c04,
  0x1b5acd723f27fb7cd2ac0dbae5554cdbadbacd29b51bebc0b4b75e259258bbaaba8d2842c04dc9fc86b7ab74037ab95ba39137e553d6d586c74c72dd1bc3bc1d48b26430057e80e58da0d8ed64e5adb8c41e3f49348e485483276e33142107c04,
  0x1ab5071ab0d33e82d3f753d20e54e4ed52ea1e3aed6d47178abe581b4e590320b4d27800ac6bc6a27d2e555c2a0ca832045fba152823cc70cdae1cdf420f227ce427b32adf352143bcbfc8d323466002ab431928431727d009489b5fe81328a76,
  0x1d23d48178abed13e783abe3ad76e47e894663222a6002ab4b7e3192fe3172f5b7a27aab8c3fc3dc3bcd0c10e6ec55af1bc3c0cb7bb7cc1bbadc91e7abc1c47b99bfdc19c36c9be36036abbb26430057b764afb96b95abd106abce6de7decee6b,
  0x132d9fb30f0614474a4d621429d9be9b79be8b73ea7ac0e8bc140a5755e89ecfaffe2c3abe3ab2de47247ac199e30e9fbae6e920099cde7f7401429d1b550a5755e89d3f753d1bd0ee3ad6ee5e006342ac0632ea7a84c1cd333915a9d4f494148,
  0x19d9be9b79be8b73ea7acdbea740247ac10a5755e89ecfe2c3abe3ab2de47ac39ab0099cd
]

def certLeftp6 : ℕ := 0xed5ed3ed2ecdebfec5ec1ebfeb1eaae95e63e6ce55e58e6ed88e67da0e62e4de56d96e4be3ee42d76e3fdc1d64d83dbfd6fd7ae1bdd9e0cdd1d65d91d85d63dbbdf0de6d64d64dd4dd1daadc5dc3d81d62d72d88db4daedadd66da0da9d74da0d78d61d72d58d8fd87d83d82d79d78d6fd6ad65d63d61d60d58abfb6ac35d4fc21badc36d48a89acb246c186f7d26c0bbb66faafe021437c9bc37273d27d3fac4c0fd3ed3cd3bd1cc91c18ad7d37d2ead3cc3d06d322b1d09b3ab30d2dd2cd25b3db3bd06caead7d04c34afebd9b73d11cfec45d07cb5cb4d04d12d10d07d0bcfdcfbcfabe3be1d08d07bffcfcc2fcf9be1cb8cb1b99bff28a567272c3fc9a6f660f3c8580cc901b42a3f1caeb9fcdf17a50f59c55dcba357ae1c23cd2ce5c8dce31acc6db73ad3cdec06cd61c4460cd5befafbb66cbfb2eccdcabcc9b2e4bbcc7ad3351a37b313a4cafcb4cb3a27afeaf5af3ca3bffb95b8124e482c9bb6dafab2ec96b175805535675a6c99b67aeebbd0a2297554b7aacbb79b78b73b7218fb66b64af00feb68c70bdaaf9ad3af1c51bc3bc8b42c74bf0c72ae8b1bc75af9b32c5fbc4c5cc5bc47c5abfcb67af3b2ec4cc36c42b3ab66af7b32c38c0bb99c18c33c2ec20c0bb0fafcb94b32ad4b76bfebf5bf3bf0b74afdbe2b3db2cadabd2b31bbbb53afeaf6b2ebbbba3bb2af9b9cb9ab94b89b70b57b7bb73b6eb6daf7af5b6cb6bb6ab65b5eacbb47b25afbb38b41af2afcafab3cb3aad9af4af0b31b30af8b2cb2bb1cb1bb0cb08b04b02afdafbaf9af7ae4af4af1ad6aebae9ae7ae5adfaddad9ad4accac5a6f3bd3b50704b71f234327d5bf1633af47baaf03c07033daa4aa2aa1345a6fa9d5536f96f80f227b6fd6fc6fb03ba9513d63935c06a51713b12010517317862a3e959b13a1280fb0d2a7c17347a3c43b13af34a1753c80a4a7c17b7872401ac72ba7814575300035a3ab0710cf0ce3c417b06f000a71628a7003b7531ac5625be3be3bb3b63b33ad3ab0a306a63132200a5cc00533ba55247a5138b32c1d09f962c5a600837a4b106ba491ad16020632d17a33f59a09f008a4308107f58002a1ab177a3e14355230019841c0045871ef677583a3a1e547c3476ca177357a33a321ac7350061ef48161b04e1e518d1821775daa251c4a24a23a2220e0041ce2e52f75426081771aa0e3000142106a1b03910634e10e5e40005a2308211a0d5171ad002a083915e20086e300500927d10e06b43c5eb0250043465bb09fa0354200824a03947c46013d12259a5765405863d23bd6176065d09b831b2e51e71c64f11bb17929e070391a002462439fd9fc0a14ae2bb06d16e5c86329fa9f90019f85123469f59f349871f9f29ad9f05635f71a44d26074af3bb3b83af27f06f34761b5f73d23a65865623476361f15ec3c33be3bd3b63b53b33af3ab62830e13b23e6e49e52814cb07f24600405004f04d4892bb6363f339c6115ed5e35c049c6ed6c506b03757f55b5a227a4c41bb18f4bf4b94b74b300241303c3b203c26b4b25d15bf62b0033b23ac1771421025a15624093f33a66446325f36280009ca0011431af5fb0a56ca3b63ab1b10a36281af0000099db00534f9da35d9d99d79d63c508650c5c32b328917a49c9d21429d10097532469d081a3653426aa49b05b07023e1422450386c171e00506b4b117937b5410df1741429ca13b4cc19a5eb5d939c38655c54a6c20f914016f54137b5d26609c81c21bf1951736104b34af0a009f66b6bb3c93bf3b73ae3aa1ae9c73c53b71ac0a20b80890865114d21616cc2a42894f75121e71c61d01f11a42071631a76166315f264300337669668300a6ba6b24137027006ff6fe7016e10092b209b0b30b26b450c4f050b3540390391414a39bc03703a9b93245813c860f9b833f3e962a3c21ad06d9b775417a17410e0090069a92b27bb06f7871789b441771f0001769af6b86b60009b29b17bb78706b2b306e0086d003e10d02223701721743345842142200012a1190f50e31451063f43a73f13a41f21a500716a1691686395fa5d55cc64b0036445c04093655bb5336a669b68967d67166565a6556506bf6be6a86ae6ad6ac6c36c69ad6ad02a04e4424819ac0059ab10b9aa72b7299a71561551541539a61711761720066b97869a000099e00499d0031a200644713f6b375299316274e5c320f980
def certRightp6 : ℕ := 0xeaded4e95dbbd76eb2e44ec0eafd72affd3fe7cd83d3fcdce58d39e53dc517bdbbd6fe4cdfde43e41e40c0be0edbbc18e27e25e1ce0dd83bbbd87df0d63d91d85d65de7d65da9bebdb4da0d83dc4dbdae6d61affd72c30c22affd97daada7afed97d96af4b43d90d88b2eb5dd62afed77b0ed66d64af6af317a03cd3fd20d33c22b7cbfdd4f246d3fc14ce9273d27c91c0b273d3f10941ace9cf6d3c6f7d3bae6cf1c06d3dd25172b4ac9bb6bd38d2fae4af1acbd04cbdb3cd08d30d2e174d26628b3cb6acc3af0b32c35d06d04bf1d12d0ac33d17cb6cb1af0249d11b2cd0ccfecfcc2fcf9be2d09b3ab99cfdcfbcfacf8cbacb5cb3c1855758a274b7acaf2754c15c4388afe1074192b1ce1afaae1cef45e597589cbbcebb81cb8cc0c68ce4bebc4ec70b72acbcdfcdcc064c0320c9fb74cc9b65b32aee318ccaafcaf1ad6bd8b6acc1247af12b1cb0cb5c18071caeaf7bbb71fba00a0c4e20d530c18b6eb94ad3c9ab1848d483486494c93b66b6424245b55a587b79af4bf3bf2bf0bef4b6b68b67af4484b6cba1c83b94af4af3b31bcbae1bcfb7ab73b74b1cb17bf6afbad709ec5e06abb6b99bffbfeb64ad3af4b31c47b3cc41b67af9b6bbf3badbfdc36c34c2fc21c0cb81b6dafbaf0c05bb6bffbf6bf4bf1b73b6ebe3be1b3cb43b70b6aaf4bbcaffaf7b6aaf0170b39b9fb9db9bb6d1b0b72036b7cb74afeafdafbaf6af4af0acbb66b5fb5d2b310aafdb31b42af3afdafbb3db3bb39af6b2eb32517af9b2d06cb1dae8b0db09b05b03afeafcafaaf8ac4af5af2ae1aecaea00210cae0adeada41313a21017269667d14262c4c899300a0a14ae671a7435c1420a13270361060093281741ac06d27727548200a2792772756b30090050a500059aa7049248c487a6f1ab4c75ca38e49248f48447b0700cf0cea71665660352a6fa711ac1796ba6b924623e1af1436b46b3a7135d6a60a41751736a66c36b9a707536507876b46b26cc06b3a669b68967d67165a6556506a809f9ac27a3f314027907131b1773d25934c30365cb59803737b34644a0372474af4cc00031b35b59717721052e13f13b06d41f1ac17820d9d958734d4b843c10a5923283b82e51434c632635c71f1ab35d10d20b00027c1704c93295c642d3273173153134b510b32110720d1aa24042232234734b5835c34b216047e6aa24610e13b4240254d21775bb00206b58b0080056cc24606c06b37f5bb03c24113c2422b314209f3185bd41c10617907110e34a06d20a20f10752f42532732149348b47f48e38a3875c65c35b706d58e5824c64c03544be4b255c09f00017634200954b03d0035bf5650023454b109f39003c03624603734a0394989af9ad0a517700958a5be4bb34f4bf5c068367d66b6c36ba5994c24ba5c75bf38b38327d5cc4c94b969b69668968367166b66565a6bf9b400524624313f24355545024810810d10b10742d3284c85cd3815c55bd4b75b334314371f0a103c59158959824355335334b6106075ec5e306a4130703b706b24154f4b34af4c70a03ba3ae1ad17116f4944863943903825d05cc5be6716b627c0389d13504bc0031ab6776716506bf6be6b69b407006d13e35703700003d4981ac00045335a0a55625571ad0373430004472446b400014117137716371f32d10f1722401440099ca75300013a13d44b3475b637a47e17617214008145134d4b94b55bc5b838037c78748414200647f37b5b73b10a11a91a31a71a54c15ec5d15bf0033b57bb0003c53ba3b23ac1b01ac3c93bf1ae0a413d14113b4604521ab75324324555e56435b35535635c34e3603430074c24c84ba4cc09e3653c33bd27c27f03b30e27b27727527327913d24024313b14113f24956345945f35a03c00100544603d00103c13f3555913895c54c159638f5cb00027d09f4c71ab00017817206d1760716a89b16c36b817a1af0176ad6c66c647a06f7879a74992b26a86c30023aa07020e20b42700410b21110920d41b52741751b00432231f31731332831a3913835cd5bf35d34f1ac1a91a71a54c94bb4b24b04cd0a409f0a15d15b23953763c83c43be3bb3b63b33af3ad3ab1b10a362821310f0077bb71f07171e10710941e42c00300032c0044300a42af51717517317116f49800617817416e17b00027399d30f10c41300031a0084a300514500023f3422b04ae008534

def expandp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2756 then sym :: acc else
      let shift := 12 * (sym - 2756)
      let a := (certLeftp6 >>> shift) &&& 4095
      let b := (certRightp6 >>> shift) &&& 4095
      expandp6 steps a (expandp6 steps b acc)

def unpackp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp6 5 (w &&& 4095) (unpackp6 steps (w >>> 12) acc)

def certTokensp6 : List ℕ :=
  List.foldr (unpackp6 64) [] packedp6

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp6 : ¬ FormulaSat formulap6 :=
  check_sound formulap6 ((List.range formulap6.length).map Nat.succ) certTokensp6 (by decide +kernel)

theorem lowerp6 : ∀ s, HasCircuitSize 4 fp6 s → 5 ≤ s :=
  size_of_unsat2 4 4 fp6 rowsp6 rowBoundp6 unsatp6

def fp5 (x : Fin 5 → Bool) : Bool := (4277992448 : ℕ).testBit (tableIndex x)

def permp5 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

def permutedp5 (x : Fin 5 → Bool) : Bool := fp5 (x ∘ permp5)

theorem depp5 : ∃ x : Fin 5 → Bool,
    permutedp5 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp5 x :=
  ⟨wordInput 4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp5_false : (fun y : Fin 4 → Bool => permutedp5 (Fin.snoc y false)) = fp6 := by
  funext y
  revert y
  decide +kernel

theorem lowerp5 (s : ℕ) (h : HasCircuitSize 5 fp5 s) : 6 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 5 fp5 5 :=
    widen h (by omega)
  have rotated : HasCircuitSize 5 permutedp5 5 :=
    Rename.relabel_size permp5 fp5 5 enlarged
  have nonconstant : ∃ y y' : Fin 4 → Bool,
      permutedp5 (Fin.snoc y false) ≠ permutedp5 (Fin.snoc y' false) :=
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp5 false 4
    depp5 nonconstant rotated
  rw [eqp5_false] at reduced
  have := lowerp6 4 reduced
  omega

def fp2 (x : Fin 6 → Bool) : Bool := (18445336634114179072 : ℕ).testBit (tableIndex x)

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
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp8 (x : Fin 5 → Bool) : Bool := (4278102016 : ℕ).testBit (tableIndex x)

def permp8 : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]

def permutedp8 (x : Fin 5 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 5 → Bool,
    permutedp8 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp8 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_true : (fun y : Fin 4 → Bool => permutedp8 (Fin.snoc y true)) = fp4 := by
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
      permutedp8 (Fin.snoc y true) ≠ permutedp8 (Fin.snoc y' true) :=
    ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp8 true 4
    depp8 nonconstant rotated
  rw [eqp8_true] at reduced
  have := lowerp4 4 reduced
  omega

def fp10 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 4 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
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

def certLeftp10 : ℕ := 0xc82c80c80c76c73c6bc42c63c43c58c4bc48b26b18c28afcc06c0cc0bc05c04c02bf3befbe6be4bdbb9abd1bc7bc0bbdbaeb8eb05b97b96b94b6cb78b81b45b7cb18b79b24b74b57b6cb5fb24b57b4cb52b4fb4bb42b2db03b3db3cb39b2db32b25b22b1db18b18ae9ae8b03af3ae8af0aedae98709a099fa9986f89dacca15ad6ad4ad0991283a6a8adace7f6a4fa43ac5ac285b87d0a27db7e959125836521ea6b8b37b47d5a9590b7d2471aa8290aa28d49838d797198988fa9885012d899a93a90a8da91a8c86786b95ea007af7ad8859be97f0a187c9c595ea7da00a03a779c32b2a719919db9e779b8df9ed9c00a9176a4ea67a658b787ba543239f2a5723ea54a58a4d87b5b30d09e79929892789faa4188888388099f85688e32595a95495294fa32a309a8a1d971a2ba26a0c972a2534f0c43369d7a2296aa2047127608aa1e05c870056008950a019fe01b9599f89f38729ca8c11fd3299e39de8c58eb9ad2969c38828708c78de8da89889c84e9bc9a29a088190029c8fe9ae8828830a19aa91227d9a41099678c38ad8ac99f83c8b78cc86a8d28b786f99b95d9998749988b68df85e8ab97199132498a86f8f48cc96d94c96a95f1f18878882729781c98ee96a8f185e85c9639458bf8c70c13399600a695d95b95938f8e916e72194290d93e85088e8ff8c19376c231b8ee92c92b9298b335888d8b292391a91830b9169140cd8c391290f1b79088b58818588d385485283d8908f52e68f02d48998cc8ee8ec8e68cb8e18dd8d886c8d586b86284f8cf8408cb8ca8c732085d8548628a88538978911e787689188d88688087b17834203986f86d23e5b286886685120c20b86185d85b85785585385184f2a884a8444553bb3b63b53b13ab6282b38224af3804b83f427d14714212e1383f709f14c7eb8034237fd51d3c30012b31ad2c53200704223ba7f201320d7e535227735b4247df03923f03d7db3c909f3bc3b63ab1b10007d420a4c135500441910710a7ce0a07cb75620d4c14bb2b200051652600d00c7ad3c84227bc74027a1501463f12773f63f31321ae0037b47400ae0a10047ac1435c34be38878f03d37537e3873c33552b329777d3ba38f36179e79a79914206d38317814200800a0065b94b434816535b09f06c28010d45803b21300718b2e12d834f14035b3551420fc77d77c3530e677a34a0db77932014134e2b376527b38920e1aa17676f13b76531975a0020091781d07680b832d11c11106a0631415c538913f16e1753861ad13a7651b913a29c3950a21ad75c37c75a1a91a71a51a34ae3ba75735a36c35b10d00924903d41d38375048c5230002d22c83c945923e36537f37636d0033660fa2972683c33b43950a27472cf17a1782c527559048d16f38b3862b374574410606d1734922dc2d345b13a1cb1c71c63201c138931f0377400713150a102a4000052b91c30971ac08c0821a21bf3043032fa2fb3162081fd1ac73d73b4ae20e73a1ad09f27c5be62817b06f14521310f00700020e24345731541f42041e4212f50c53820c54552011f534635534c1734422b31ae1cb2ca2b85bf3831760a10703b73b00a113b2d32331b930a2126bb17145318017e2ae1aa0a26bb04e51b4ff1cb31c3ee1062b31b01ad14231c3142123093433da41c09f3b739421109e06b00e03422833831b4b44cd20e0a731b2283710960933093bd38328b00602f0b000432402723337a4be3bf17410c06b1777200ce2f51ae71f42700a42342442613e45306d00071b1713881762ee3e507c14213b4521780073770020a510910741224d0040030000a80a531e06b06e00627c27700207b0780950942ee06d0f34752683d76c01a61a24224250007066e547014212711111c37a38c09f12f3c05d010b10917a18000940700506a05e05d17d1852dc2ca2cb00171e3573527026ff02602a2792741431040fa1251ab3e921e05004f0662bb2d61121070f137d3743623b93b24743eb0053e13e03cd3cb00010d10920a00910927b00027d3cc27f3f814d14871e6c103d47b1753d86de1ab27400031a4b95b94b55222181f43672b30cd1ad1b000445600020c10e6d30ee0076c36ca6c12414086c000129d03a6bd3aa2472793d12a46b23d975200500a1060f00d00e60db0fc37134235434b3660037523ba3b43aa09e14100934c03917113f2a40370093d33d22a33550cf3461f20cc0cb0ca0c90a40a135b3a67865b20070e10d50d40f84b54bf0a00a53453c53ac3a039a3943de3c77ba13d04905104e2b23481423df4454444474464493e27866a200869f
def certRightp10 : ℕ := 0xc7caeb855b07869006c66c64c48b6db3b855aebad2a63c25b18a9ab24c06a8ec03926aff9c4be58f3887a42bc884d981057b99b25b37005b95b8eb8db828bdae9b7aaeeb07228886b28b60854b584ae0c2b5023e84eae8b2d000910b3a88e917b268ef8efb1c8ccb05ae9870af4af2af1aeeaea8b78ab882a9a840898acfa13ad0ad3ad2ac2323ac48df89d1439c4991a54ac388594d98334f071a493144bf5c2a4127e17609e899aa535407151d42aa158d51b08d888198aa95a998515178958b3953a8ea92a8d868866a10a8035730f8df88d97e17787d9ad88aa01a148df2969c434ca52a75a74a561439ad87b83c48d471a4f37da668403b4a6348d9f38ed24835ba59a4a9f986a4aea20959a2541c88d8c786a9718ab88188384059298ba35a34958a33a3191c93a99fa2c99999897398a98932c49806a991a212b300927c16f38613b89d13d9f7a04a029ff1079fa9f99f40389dc8915b848e9e49df1068ef9c532c85e9a09129be8dc8dd8db89784f8a39a388299f85532d10c8a588088131f9ab88e3208cb0360352968ea9a29a083d84f91285c8d388e9128a397597a13c84a94485b88788088399238b95a8b798589194d93098297c5b388588627e8a359183f0a28f285b85d94e8c78c396117149900617195e95c3c395895194c4c19439418e583d84f88d8cc17a24670e86190f8fe92a2514b884e92692491b91948706a9151ab9138b791058b03c1ac8824bf9008d28538518eb8f65688f155e8eb86f0008ed8c38c18a38de8d98d78d68d48d285100284f8cc71f20e3228ac8558541aa86289886f27d03687000088788187c55a84813b8700002440008698678622ab2a900085e85c8588568548528502aa84b8451ae3b23ac3a63a039a3940004133433864be10b2b352952751752010d14052b20e03d7ce20b52641903c30f2ae35234f09f51d41914110b71e2770fc31e3b002645706d0016ca03771e1423b93b23a63943c70a520d1cb10610842200410c4183421791ac2b337d3743cb45551d75210910741271f51603d16e00352f52910900910d10b51c20d0a409f17416f17625131470221e3655d027c0014c24c64cc3c900034f00527d71e3aa3831413521791aa0703891aa17606d2740081fd34a0db5503831ad06e4247067653d33d13cd24156255e3551423613571ad4be3533435bd4b834d5b94b434948c2b87503aa13a00a3aa2ae1ad1aa0097651400711762680001ad27703d1714924c74c345f45b7653712284ff51b7403aa2b314045958b04e0093aa17827d48738006d0070cc0cb0ca0c90000a14ba4c05be0003f83946c027338614174014313e4594560002ca38e5c35ca5c65c409e0a14be32c00371e3ba3b00a407155c24724555b1c71c632074038f38931f13b27310c09f0b80b035b35706a06335427727559027b38b35203c48d00206d48a42724113c55635348727717317127527958948548158558f38137d1ae13f43036271e5d020a1751c32123de3c73d83d73d23cd3cc3cb5d000910948b27727927527b07149830932d2b22ab2a90a55bd5b90062af39420a5913554526bb2121ad0a209e3ba3b414200545a5c727d58a3825be55727a2472432b31ae14234e45313f13d27d5907874c132020a1ae17438958f5bf3835b37bb27948a3bd3aa2b30a107010b1075c559d3894b871e2b317348c3885c417516f4863bf5ca32717042b17310648e10b38a5c64cd3c317610e0a171b47b30f47a1b017907027c27527727b52324671b6c147b00638a17806b71f30e17805104e17a1ac38806c17800e00d00c0032740006c017516f48d00207017642700a06a17516f17317147a00238307131b06f03c1a81a427327942642330e0096c036035635a4c24cc0035173c271e00402731f32024624514013b13f13d24124345e45855c03675235b3550391af10910742400552632031f32c20a71f38713f13d14145345b35735534f4c34c14bb3be3bc03d7530007877532130073e900445620c10e00442500200510f00710d52a5280001421442f500617b27300731e00426836735434c5272ad2a75c334c30e0073aa10c10745720e20a0094bb1aa54a23f44700923f14303803703c13b3b700900a03b03d23f27f78613a27a35434e34334d3493534c04af4b94b54bf0a00003bd3b73b00a200524435200124500544600124224914503b7523424ae3771a91a71a51a334600309f3b67ba5be1ae1a71a51a31a935434b3660030a33c83bb3b53b13ab1b162800000513f14113b45134c1442b52a92a72ad2ab2b17bb0002b2210534

def expandp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2108 then sym :: acc else
      let shift := 12 * (sym - 2108)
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

def fp9 (x : Fin 5 → Bool) : Bool := (4294900736 : ℕ).testBit (tableIndex x)

def permp9 : Fin 5 → Fin 5 := ![0, 4, 1, 2, 3]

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
    ⟨wordInput 6, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp9 false 4
    depp9 nonconstant rotated
  rw [eqp9_false] at reduced
  have := lowerp10 4 reduced
  omega

def fp7 (x : Fin 6 → Bool) : Bool := (18446462585560629248 : ℕ).testBit (tableIndex x)

def permp7 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp7 (x : Fin 6 → Bool) : Bool := fp7 (x ∘ permp7)

theorem depp7 : ∃ x : Fin 6 → Bool,
    permutedp7 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp7 x :=
  ⟨wordInput 10, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_false : (fun y : Fin 5 → Bool => permutedp7 (Fin.snoc y false)) = fp8 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_true : (fun y : Fin 5 → Bool => permutedp7 (Fin.snoc y true)) = fp9 := by
  funext y
  revert y
  decide +kernel

theorem lowerp7 (s : ℕ) (h : HasCircuitSize 6 fp7 s) : 8 ≤ s := by
  have rotated : HasCircuitSize 6 permutedp7 s :=
    Rename.relabel_size permp7 fp7 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 5 → Bool,
      permutedp7 (Fin.snoc y b) ≠ permutedp7 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 11, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 10, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp7 s depp7 nonconstant rotated
  cases b
  · rw [eqp7_false] at reduced
    have := lowerp8 k reduced
    omega
  · rw [eqp7_true] at reduced
    have := lowerp9 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282365415603373939694484546935324672 : ℕ).testBit (tableIndex x)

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
theorem eqp1_true : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y true)) = fp7 := by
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
    · exact ⟨wordInput 21, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 21, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp7 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_108248__k10

theorem PEqualNP.Outside.V_meta_108248__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603373939694484546935324672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603373939694484546935324672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108248__k10.upper, PEqualNP.Outside.V_meta_108248__k10.lowerp1⟩
