import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107628__k10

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

def fp4 (x : Fin 4 → Bool) : Bool := (60544 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 13, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x14c603c00185f00055835186124424286614403a03614270d30f86586486313d0468624512fb44d2f200055835186186085f00b85e2b14b12af4b02ad4af2ab4ae2a94ad2a74ac85d1ae4bd85c0a585b17c21085a17b20d17a20b179000212859,
  0x127a00a1784bc8752b125c27d1f885c7525c45902782762742721ac35571e00187487387287100035d34887086f040ace4c613d03f13b03e4462ed00034224423e14486d7160e434322586c86b0005b23aa1ad0a5714005acd13f047868867141,
  0x148187585c88907088888748e27748c27948d27548b27348a178006875886c2588288188000037627c17a17607172a291acf28c41387c51687687e00f87d10f01010b00e10900d10700c00041387c87b87a8798780008774c04bd8761ab72248e,
  0x14462ed03c47489889724147124347224547323f47089634230e89547c89489317347e85c88a89227372e55c27689155d89088f1435be27347b87513f5831415a013d567ad188c88b2ae8892741aa88a07016f72d48427800a277483275482273,
  0x17338b001dad641f2aa8ad8ac31518a8ab8aa8a9ad58a70718a645f3278a589cad403932988c5621b471f44c8a300052f5298a28a13482478a010e10c03c0057321a63202bdad331c19e89e89dad289b89a00087735489924787087613b731042,
  0x1acd86786803c00185f03730b55919d24473389587e8bfadc88cae003b2ec20fc278b68b58b4ad72478b123e73470d03730b24319c24119b8c231d2b1ade73213b73103d71689587e8c08bfaddadcadbc2603b2ecad88b58b4ad724723e8b1244,
  0x189c897ad40392f324318789689924614203c55173703f8ca13b03e4462ed14104813f0478670008b28608c92ed03c46644703e13a86e46c13f46913d46723e73489587e8bfadc7538c88c78c6c2744c0008b58b4ad78b124773586e04813f05c,
  0x185dae5ae1ae4ae38d6c288d51ad10e8d48d30098d2ae255d3175552fc5512f300035486124824623e8cf0548ca45330313f46b5561958ce8a68cbae18a589d8968a12468668a08cd73800924146a23f46913e8cc0468628a68cb44d2f18a589d,
  0x146a13d46888d8961428f88f74eb2448f64e92414e88f58f489710b5071094f288cad88f38f210c8cd13b73b18e8ce8f18cb8f089d13ac2a8d023f1855517372477358c98958efaee8ec8ebaed4bc3c38e8aecaeb8e38e28e1aeac29ae7ae68bf,
  0x190290130eaf300373f006886c2c88190507000290489306b36506d37188258d1ec5901f688090388b90290132131caf317673e1958ab8ec8e6af23e28fd8dd8fcae68a98fb85d8ca3492f0c2b14146e13f46b5511878968faaf124373d46daf0,
  0x1ae023f467afa35d32e8d3c28af98728d59002422401adaf803700813d741212917916af790c06d34c875880913c2d90f90e85c39137c37635c31530e17774090d37006b36490c48c0b690b47b90a73e3202bb8bdaf5c2888031d2b1000909425,
  0x156727d1d306d3565962089045841d293290317774093131429832693087f73f42402592f41801110692e50010b50892d92c8ed92b92ab009289279268e7925924aff9228e292109f3e2afeaeaae8ae7afd91d91cc2f8c08bf8be91ac2e8fc8bc,
  0x146c13f46923e94174213d7418f724373d13b73b8c0ae1af58d7c288d68d5900b03b0203774393f3dc93e93db0135a327ae645e07193c85d93b35130bad114146f5621b255919d8961ad93aaf124574200693993893793649493593493372a16f,
  0x195094fc2c489746943904893b0688c90388b39138e38b385949af317674700694e94d16f09694c48535589394b88207136c93794a94988a06e06a489746006b0593893794694594400039138b385b0494346caf046913d46788d8968a094286e,
  0x1b0d95f95e95d95cb0c9599589579560a13af87193d9559218ca35a32934c2fc920b0bb0aae814146e13f46b5621b155418eafd91d91cc2f8be8ceb09b08952ae0b07c30c28037743af98d3000951900244b03b0213a74893339006d3824940cf,
  0x18b98b720d170c2d96190e96885c52f52439538e90235b35532d87617774a4e82408f64e91068b05071094f28f413a7488c0af589720fc27967966951900b03b0224474900096587b3270c8964936c31383963b0f962c2d96190e176747b0e92c,
  0x132821097559838d974973b14894b1390489396e88e96588c8ba9393211f632720896d16f0b18d696c96b59738396a00052f52939138e38827b17610e10c96974b00087b87a9643210b694448d36fb123835901f89639168bd9148bc9628bbb11,
  0x114374d97b0cfc2c97a90507090d74b94390490317774a92cb1c35a3295621b292bb0d95f979b0c959b1b3ca97835431755c1a4244749b1a743921b19b18b17afd91d91cc2f8c0addb16b08ae0b158d320fc27967966951900976b0214274c2d4,
  0x1147988b2103c74c9548dbc3314374dad1753966951c32246750736aed8e48e30003b03aa98586d9848fe3e39839829813913909804940cf47b0878fd94f8d8c2c7bb442905b1d3852b397e97d97c74e4712408f647224547323f470897896246,
  0x113a992991596990b2217158489627c27924788a89213f75548f27c89148d27348a27548b27748c87527b48e85c07098f0af90598eb1d38535198d17698c98b06b45b324af005cacd86800098a86098986e08013f07f13d07e13b07d46533f360,
  0x1b09c38b2c9ad8892722479769ac9ab9aa2747580f09a99a89a78ca9a69a59a489499113f755b26b25b2bb2ac37b16c369a39a288a8928a09922797579779a19a099f99e86e5a2b26b258ecc35998c348d899785d996c2b9958962b399499313e,
  0x19ae47f274758989b30b2fb2427372eb23b2e9b1b2d88885dc38b2c9ad27a2479769ac9ab9aa27c75a56713c86e5a013f58388d89627c1788a09b10f09a99a89a78ca9a69b09a54809af9ae480276891757989b30b2fb24b23b2e16f72db2d888,
  0x100035a3578709bf0019be9bd9bc45205593b86fb329989a99979a79969a69bb9a40009ba9b99b886014013a9928709b79b632803730a45e07286500035a3518709b59b438395c96393d9b3b3199235b75b0f09a99a89a78ca9a69b09a54809af,
  0x18be85d8749504890abae58bb87294fc287539c644e8ca9b70008773bc9ba3859b92b327b2479c588a17216e86013e13a9928708761407609c434d95d9c39589a88ca9bf1419c275b9899b33b09b99c19858a099203a9c09b63289be45e0719bc,
  0x18bdc2baf5ae3c2888b9cb2ae2479768a09ce9cd76238292c95095c94f93db3335a9cc7609919b19c0989b30b2fb24b18b17ae9b28b16c365299cb2b327b9a288a8a099287613e7611b45633298a38ee89f9ca87b8e09c931c1ec8d89529c89c7,
  0x1b38b0bb0ab2eb3fb3eb3d8d88beb09b08ad1ae4c26b2c9cb9d29a28ff9ce00813a7649b438195c96393d0004933c2b319d135b763006b3cb3bb1c1715849cf13e76127a75a9b19c0c3b98992db309608ef95bb2b95ab38b18c3a91fb36b35c78,
  0x135585c38894935534d06d768745915b39953b20c3985c39138b3859c19d51767669d43640714cd90b94a31c27a06e06c17776532e87289c8ca0393299bf1419c27639d35621b48a3ad3964c3175fb0f962b40af696117676298995fc3c959b2b,
  0x19589559dc9569dbb479dab469d89d776498995f92d99c9608ef95995b99a95a999b19b23c3db44b36b3d8d88bdb09b08ad1ae4c26b2c9cb9d29a28ff8d409f76900a911b43b429d698f96d94e27d1dd07135994d16f096b4196a94c589356485,
  0x130cb4a30e8a389f55819f87b00052f8b535024786087087631d76b1ee9169de91491587590c880b49b4891385c9dd35030e06c17776a0b63202bd48d36f89f5901f887b91631c765af7962961b49b4817676606d76892b92892a97995d95e978,
  0x191598fb0688c88b3853823502ae27a2471aa9ac06c07076e0a089448735d17347f58a1e027400a27776c27372e98fb4185c3828892789e19df16e76d1e19e09bb89498f89317348085c3821768929df27776c32745e072af005c5621b4acd455,
  0x1c2f8bf8be85db418bcad1ae4c267539c68b6951c3214277136558d1ec91527a76e9e417776a9538dac3e88288088b90238290135031c30e9ad2478ff9d57700b748c37498eb1d90235498d17698c9e455b27472d13a75916e76db4b9379de944,
  0x100032dc325247721ee9169c791490b912b489d698f96d2751e094e07135994d16f09696a58b35f94c48535506c77031d76b3517358ee92b8edb518eb928b008e992a9e6c3fb4f8e5b4eb4d924af27699218d3246750920aea8ddae8ae7b3fb4c,
  0x17762a952215d9ea2111635242b1002b53ae09e9b5241801288b31d31a31420a0081097754578f510d45d10b45a109458ad88b19e83eb9574cd1470a139d36133f4ae0e503c47434273046408224674d142771954ae7ae68bf85dae5c408d6c28,
  0x1ade2e132d7728598c0ae08d69f4b55b1e9f32b231d7759f21089f101641d2a0315296ade2a210d45f10b45c9f09ef51d15320e9ee8c72d18d69e800032631a31820c8b19ed29751c152002b534180118f5b549ec0079eb8b631410e10800820d,
  0x14509fa75f98914377b99d8eb36014799cb2f9f99884c29f8b563b0916954c41ae8914ae6962b40af6b09394394c2b9f69618d738035500048532d2b39f591896977c33f46408203c47424674d89636132d14377b8b003b10903a1070394312df,
  0x1c42c2d90e85db11c30b598d748f0bea0191300032d32231d31930e9b810e8d417778027e9273913898fc5992120003c5b31a009ff0019be8739da89a9fe3488709fd9d437607136cb58b5700048e4893bf3b92b306e06c09f77d9779fb2fb9da,
  0x1b5f99096d94e96a94c000388949b0416e06d782369489746b5e36594a94988ab5da0731d55f1ac89c898039316a06a05458064b078649fd9bf99c4c23d586fb5c9ff38b376916af78c990c895aeeb008e9b5b4b5a04a03b5a77d06d77c8fdc43,
  0x19b535078386fb65b64b63aebb62ae8b1fb07c3635d3192b3a088a0a0a0a17840059a59b089494d485354932b61937c317829b1b4ba0798f9e48ed92b9219e7b0e8e7925a099e5b60b17ae9c44c39ad193c8963192b3a0893a8f90a1350783355,
  0x113d88b35dc46b671427873db93d9c935a75c9c88ef95099994fb019b1b33991c45b158638d745104f88b9ad994a0f8a0b66141786006b3cb3bb1c9cf93b9b79b39ba9b92b39c588a16e860a0c9928701407851918f1246a0b9b62fb45004e93b,
  0x156332955d3179f9aee9f69ca4c13c93803569c95c425e9329c8388370a1095048c0b494f95299187413f047872ad57859b79b198f1417869c098b06c766b0db25921b0cb249fcb1b784c49c48c47afdb3dae68937bb443b07c301b11408d74c8,
  0x1b469fa787a1294c9285b978bc3b92db6fb2592195bb6eb249fcafeb17b6d8da91dafdb6cc78a11b15b2cc46a0a09f78c7879fdb308eab2b9a9b1b3a7b23b6bb1fa11b15b2cc46a0a5b978b74d24747489603ca111918985552fc2431b18d28eb,
  0x19b59fd9bfa11145a162ec89635a8a18b232203c357791006886c2588100038e380376b0407178f35948509ca1585c38034ca1478292b92a925924b7098f8d8071350a12b1694c85c37c2b31760a1a1378292a92b95e9799559789db9dcb479da,
  0x1a1c8e7b79affb18b17ae8b72b16b78ae1b77a1b88b3223192b3b680a1a183567931fea10b76a1d960a1ca1b3577918ee8efb32b754bc3c3b748e38e0c4ab72a1a85d38536488e4890ab8963229b8a19a181757921aca1755e31dad28718cab71,
  0x19288e99299268e8b4f924aebb7f923b7eb18c29b7dafdb7cc78a11ad1b7709f78c88b322c46a0a794009247191ae28d28f18aa89ead28f489bb7b89086f99da1f982a1e9a59b097317097b792b76b0507178fa1d946a1492c9608edb7ab00926,
  0x100052a52552143142141d30ec320037971474cca2293f39d954c334ae0e588e36177b34273089632d30e1ad0a4a2113ca1f8fb9828caa1e9a597389494d485354932b619b1b4ba07c4b7919fd9bf356793175792b8178fb8092c8eeb5192ab64,
  0x12b332c2e1acf797920c3a43003942702ab8892fb44b4cb85ae68f585987e85d10b45c10d45fae0ad1af9a24b879ef000b861080a485a798751b25b24b2103c7941777803182a0a21920c3a32c2dfb44b4cb85ae685985d8bbad1af931c2b2b84,
  0x1b2c42641d3159878ff9ce9cd79c782a1292a92b94c95e97992895597895d9db9dc95895298f34877e9be98bb8a0a53c68ef99ab89953c3dc33b22b779da89b8f088b322a26b68a25a0d13b79b751b25b24b2103c7941777803232c7a2193131c,
  0x1b09c2d90e9a685c4812b39f5144a2503a06d79d1d2a27a1092894f95d99195813f06a9a845a06913c7859b71417869b19c013b79b3232c296e94b0052a194331978c98f98998b99d92d99cb58b2f95b99a95ab89c49c4db44b4cb85c3ec4c8ba,
  0x14b50ef8829687534500005234263b638b34f3483159b8a2806e06c87627d7a12f355018a95289803730ab8cb8b86589689931586603c1417a0055453304b479bc9fe34e87013f79f77e98913a75fc3c8eac359a9916c4eb2e9148d80713519a7,
  0x18763487a223d38035495eb909559dbb479bc45004eace7a0b0786f9fd989a01a2193132c2e1acf2c2b8f946b814cdb8e5851d392f8f587e9ec51714da2bc3c9f320f798c350a53aa8fdb29ae8a2a8d88599e81ab0ee85db8dad410d02d10902b,
  0x1421008a2c87f2b20052b331d0ad90507048927a00a27d7a106d79d34e79face7a0b7186f9fdb6fb8ab2fc4f524161c34a2b8d8b889e8b49b4885db118f5b8dc2b21117220f15897190f96810d02d10902b89652e52352042a426a269f5a2503c,
  0x18d8914912b48b92b11c36489481a2d9f50700a17a98a779f9fd00034e34886014013c8703577a836658c1ef8ef4bc3c3a1a0004893b9b31a003847a70039838e1981a1a98038536c00048947a3b93aa2b30a497c7a62b2ade2b30072b6000525,
  0x19b80a48761777ab9d434b06d34d92895d584a30a2f7a28db9168d8914b43b94c5090fa1189652e52352042a426a269f5a0e87603c7aab93377a1c593200a1b3577a886f9b58c9895a2e9de3847a79ffb1234c8eeb32928b75b74b7fc4ec4d916,
  0x153041d3573159b89ac0a18763507ad2e1acf2df0072e3000535431008a318c12e10032df32d79614275103c7aab254c29f8b567a90717a6b29c5143003985985d8f5b8dad197110d02d10902bb5991390f96889652e52352042a42631d31530e,
  0x13191dbb96b5f99094ea325841d2b619b1b079fd42702a9378f5b4b9449eca07915a2b07174eb8020f7989f38ed9219e78ec8ebb0e1ab0ee8ea0a53d88e7a09b95b79b4e9e6c53c52a2aae69e8c2eb8dc3071f43010d0191090174c212793c896,
  0x13563483158faa0a13d7af18aa178aab0789ca35873a34ad57a89b53507adb65b97b749e6b62b37b1fc3653052342641d3159b89ac0a18763577ae31d55f1ac89c898039316b8b458064a3386f99da1f9823913895992103232c23292d5ade2a1,
  0x1798c498dcb37b4cb99c2f859c2e8bbb98ad4af99f39e8b55b1ea372c2ade2bc3211f659136f48c0b492b9258df8d8a1085d88e3227928964264259a3a369df94097b7b01ab91a24718a24373d55f31e45a0698aab0789ca35873b8ca34871896,
  0x14809af97b7b0b05b76946a1db8178f13d7af960a1ca1b3577aeb8092c8ebb0eb009e69268e5b60affaf279c1777ab52f17052215c521157a21a31a2c43003942b02f42702a424025b8892f8f587e9ecb5431477651714d53117552416120c85a,
  0x10a1a391767b300586313b04c9a54512fa89489c88898f8930392fcad155419188c03b2fe88f88b382861319315a38a0f17216e93a070a1827a7b287f2d50052a13281ba31919156432f8f1ad2b7b8909b099da1f88f982b8ea1e58534b9a5973,
  0x1953c52b1fb118a33182a288e89fb9ca1b8d700329688b52f52151c35631d30e9ad97693aa199403157b400694e9d0a329365841d259620827a7b2b05b76946a1d915a1392cb9b926b9a8e0b73b2dc5488c88b38b3568613273193159ad1aa93a,
  0x1b158baa119754180128d7a1b88b52f52a52151c31d30e2ae20a97613c109a3b9403567b69d437606d35e48f0bea3a00038b38232231bb5d1777b537759320091591606d35e90eb9fb9ea3a1767b3b9db52a379609e7b640a5714a1c9e58e5aff,
  0x1b7ec43c52c79c54ae1b7709f78c88b357b6893aa0a3197b997732f03930599d5651baa40a1f88f98227b1e4a1e9e09739bb17097b792b05946915a131777b5a3fb84002b5331a7753157b49608ecb9ba1c4bba3ea3da3c8fe3d0c58b73c79c55,
  0x1c79898c55b8bc30863b078d745104f88b35732231d31b3142ae9769ac8f9a391417ba1dbb96b5f990937b339b19449e327a76e915a079e4898921b07a0986293cb8b44d048a1435175ca33a138ed92bb7a8eeb518ea9288e7925b798e8b4fba2,
  0x11730a11710a027d1e6a4358b35fba3b1b3b89208ddc79ba0b228d7a4188b31b2ae97697d9aa34f7bc0069d0b339b199196c9c0b3a92c92196099d92d8ef95c9fc95a99b95b4bcb563b893da4135a32834e305b1a31d55f1ac45e072c59c4aa40,
  0x1a399cd7bf74592196092d9fc95a95b9579150a13dc06d7bc93d34e79f9cface7ba920c4191eb7cba4b34c45c4cb2c35732231d31b314b6893a0a4a3913a7be32f5651bab4a305a4000035d34e32831b8702477bd72d16e00688827b1e42751e0,
  0x13507c274592196092d9fc95a95b9579150a13a606d7bc95834e305956952a409be2464f245ba449d77be31529631a7773272cbb84ade2a242b0303197b9c58b2eb4cb99c2fc55b15b9c21116d9e9b2c52a52352151c35731d2ae97693a1090a4,
  0x18bab52b2c52f52a5233579c19f593a109a3b94006b7c475ca33b65b97b749b39ba98a98593a8700a17c377531b0a4a48a4394cb5e365921b9ba09b9aba5a47a378deb73916a2aae690eb9fb9ec501ab10f9e8af99644bda464892b39f5918a45,
  0x152215d9efb4cb99c2f9ea85db119e99f28bbb98ad4ba8a119e8af9ba713cb020707c524838235da42ba6a4134e305952a409be2464f29da8909b59bf35b763a3a9d3b9d32693087f2c3b8f94696095ab1b7c3b0ab73916ae690eb9fb9eb09c2b,
  0x1a4b0e534208a8e31780068e2177088c258e147a7a6937a1a48836b0003b93aaa2d9c50a497c3847c79c434d95d9c3958956b1aa4aa449d775f99d99bb1b7c3b5e7c43507c2b0fb59910b439111767bf3567b651d153ba9c59b73a2452e171b87,
  0x1baa92c1a91181a70f692a1a50ea1a30e99280a53a19268e7b798e4b7f8e0b70b37a4db2dc549e8a35c5aa3490388b52142c3913853502b3af313da199cd7c908a8818e99298e3923ba5b8275398e1770ad9053847c7a4c3b93aa31da2d9c598c,
  0x145405bad57c59e7bae9219e69e5b4ea09ba5a21a4bc58c4dba9c7aa249f09efa31b09afb9ea859c2bc5b9759f2c409e8ba88d64bda46c32a502088a3bab89fa4f52e1710032d49909ea3282109389379e99b1917945944ba89e3915a4ea07a13,
  0x1a348a9ad57c59169e69148ecbaea21a4b8e6b4eba9c58c4da249f0c7aa319eab40b94b09afb859c5b9f2c2bae0a37bb0a508d7968ba717710e8d40a17cb77531b0a4a48a4394cb5e77fb0f910b439111767c924719f55930cbaf89c8fc8738fb,
  0x1a3294692891595d06d75f9c3958a359a8a3413c7c5b26bb199bb91b1b7cbb0fa21a4bc59c3aba9c7aa24b87a31b40b94b09afb9ea859c2bc5b9f2418012c40a37bb0a5071fa51c321777cc775a488ac94ca178ab94bb0789c06b77fa358738fb,
  0x194ca2731b7bc9289919b134e30495d9c095295894b8749a894392db6fb8aa2c95bb6ebb29f0c49b2e9eab69c5d8d89e99f2c55a37bb0a508cab78ad4b8d13f07813b0768d714105688b52352146045341fb68a3b94009f7cdb530032c3a48b8f,
  0x127d77fa1792791589c8fca138738fbb65928aedb635b9a53a52b5a7cdb71a35872a348a9ad57c598fa4ba2c52215d9efb521777ccc59c4aae7c7aa24b87c2e9eaa11b15ae09e99759f28d7a508d69e8ba8b55b1e03c7ce00688894eb8e314775,
  0x199ab211434d8a4c3b93b03aa98598c009a553d0a1b957357751984a21a5003c7ce87ea249eaa31c5ba379f39538dbc33859ad1c408d69e8ba7918a5479199c4c23d55c7b9337648f0bc99088827b210a3fb84ade2aa8ac8ab9389179459b192d,
  0x17469964880aa995990888b8e27d1d494ea12a55943a2794c92dbb1a54921928c5e0a53c6b8995dc34c44c45c4ca298d795888ba26b68a259aa0393497d20058a613f06a13b0688a545a31c89c00035d98a31c14493a8700387d17518ef99c999,
  0x1000a57b68b6600910b7d497ba560a11710a096ca43bb395ca4293da419cf34e7a893b9b11417a08f79c094286244d2f23497d20387d1c3cb2bb2ac5fb28ba0c38a11b2c31ca26b68b6613c7d39fa7564512fb13f79f8eb8ec9f99989f6997380,
  0x1488369380781b8abb2953b6d8d8c55a12b15a1194c89658c31c9a3a0817013eb6637c7d51ec9c7a104890ab94f94e94c9289b199195d9c095813f078a359a8872a3413c7d331429c419013b30bb4b2bb89b18c37ba0c3831d2b8a118d7420022,
  0x17bd13f79f3292dc3262d234f7bc42c03442b02f31a2ae41f01b31d2b8b8810692e01710b7d410d01941c2a531978cc3bbb7bb1a11bb4bb6b91a559fcb38c41c47c5dc3ec4cbb5ad8b869ce1767d69779fb2fb9da4509fa7568eb9909f99379f6,
  0x1b2fb91a559fcb38b18c3ac7ab09c4cbb5000b869ce7d823295d37c34d9589c3956b1aa4aa449d775f9899b3a5b98aa5a985a2503a06d7d771713c7a8349a59a589c47d593849438d27d1ef9b58ee9ca5ca9b438359620859921058d1ec903247,
  0x141f01e41d019bb90221090211070208d64212b88eea11b51b97a55b4f8e4b7ec4ec4dc7ab09c4cbb509f7d8000b869d531d7d937648f0be3232ca42602dbb90221090211070204212b831c765b127d727c887a5c4d9c601767d699dbb1a11921,
  0x186f9ff8ec8ee8ea8e68e88e40003c53c23bf3b99ba9b8860a0087027d7db252385365a09a474bda463b9b31a003507da252385365a09a47b8275ca3399c4c23d55c7b937b586f9ff91606aa5da5c4d9c601767943232ca31a2ae3182a542602d,
  0x113ac2a8d023f1855517372477dd249a5ea162fea1189635434e86131c30f03c3517de70d24319c24119b24518154a18394286986803c00185f03730b7534368c200035186131c30f86003a2477dd3d55c7b93377a1b5932003577a89b53507da,
  0x11ec9e227d7db9449deb817e0c4b7dea11a5571f4300072b631d7d9a149e78ec92ab648ed9e5bbaaeb8e7b7e8fdc43c5291dbadb3ec78c3030e293bb509f7d841387cb869d57e14d917674eb1d3852b397e98c0090717e018e8ce8f18cb8f089d,
  0x1bb902c10702a10903542c2db4202b74262c90003283228790097e308947b34330e293a5417678d9299289235b9a3c8fe7d806c7e192091dbadb3eb37c6188e8d7a60ba79187e276e8988d2ae289e8f18aaad28f4b469d89d775916e76dbbb27b,
  0x139438a38437797eb5d0060087ec08c17a006177088886c2500030e178a6314d20c85a14e21114f21315020b14c000a621181a80071a70f61a50ea1a30e98e7aeb0003bc3b43b01b01ae1ac1aa0a17e803cbb903b10903a10703900010ea61023,
  0x109a31409148c36d484352480349a2971fa5138938137d17700906b7ef08794f88588388447a340b127ed00038a38437797eb5dbbe0bd94fc2cbbcbbd00038a384b0406d7ed0da4993949d6c2c1750bdbbdbbcb5e340a6387ea31517a64535431,
  0x17ef38811d0087ecbc4c62968bbe3851133800fc37c0f1179a744dd39113f38b1293760e639514a4cd3f3bc3a734c03cea724b83b34b4bc23c8a71a70bc1a6dbc0a6aa69a68bbf4550000a5a650284252c1bb901841d2a6ad641929d3200b5318,
  0x13f73422ec37634662342003a43606e43c6293f83aa3a03262d100643071e44875244978644a0a244262b41062140b61f40061d3fa61b3f9000a79007c6386b8daa4d8d8a650001ac1aa0a57ba7f17e33290d13230bf31d0ad49538bbbcbbdb5e,
  0x1a801789e1a7f1371a40071a71221a31201a910d4c8a7e9f8b567e8b23c3da4d8d9bc8a7d1aa0a41ac7f40071a51371a71221a31201a910dc359570a57f10a17e81af4551ab4511ad45371e448752449b23c3da4d0a3a7cbc7a7a3f46253f6627,
  0x195e97992895597895d9db9dc9589523487a89be13d0629dab469fa75627748027547f27347ea1248108f9b59bfb659ca99827d7d70713879c9997c3cad49c8996c358d7bcf27fa89bcebcdbc1a85bccbcbbcaa82a25a0d1737f60aa990af4bc9,
  0x1bd498998bad4bb7bb1bb48d75cca93a92a91a90a8fa8ebbfbd3bd2a8da6bc6431d2b327a1ad9ac9ce7f85a1a3386fb329989a927d7d79979a7c3cad49969a6c358d79bb9a43c4bcdbd0a8abcbbcaa82a25a0d1717f700a90e91417678292a92b,
  0x127b44e24744c14344b0064301ac7f4a961ab45117744dc653bebc1bd5bc0c64a95a941a491aae289e8f18aa8f489bad2b8cb7b89635486124603c13b7f92f28ea9529a99be9a79da89a9a613a75948008d16e0068881717f727d7d71737f694b,
  0x11ecb619e2a5f9de94491590c921a63a0931d10f9e7929a9893c9e5b4dbd6ae93aba6aa69bca994a978920a106c3507fb76d9379b1944b4b915a079e4c4bc2ab0713b7f9b8092b8ed9e78ec92a8ebbae9e6b50b95bd7b4eaf27f831c2b6ae1b77,
  0x11ac4bc944bd99e3915a94a07a13baa2b1250b0e0a53a15c0253924b7fbd68dcb37bc894a35031c2b317816ea191767fd1639ed52473520d776a178f7109775942a119e8a99879bd94b50ef4bc11188b8a2ad732631a3181adbd88cd0083517fc,
  0x186f45a31c8a5c3cb2bb2ab29c663489858a087003709f7ff1ee9c791690b06c765911b40b421767fd31d10fc4b7fc8eb8e990ca63a9ea98a9da9ca9bbdaaee8ec929a29a2ab5bbdeb4db11bddc48b72bdcbdba8216eaf10a17fe7fbbdaa2a937,
  0x11ad860a0c8700390a18028a707114106445f328459316aeeb5bba593c8e0b450a3a7cbc798593a8f90393508017dbb1234c27c75948008d16e7fe90ca63928929a989225b3a03b5a7ffad4bdaa11a2abd9c68c4ac67bdba82af18008a706a8a6,
  0x1c5fc67a628968999b8a97a0c9ce03c14080500a914c60875787a8027c0701778040a448735d176745b1235f9e792db58a4298f95bb57a41ba6c69bdfbd0a9fbc735134f34831b9b88608f9a0e03a27d80307193b45f3289b58ee8e88e0c66351,
  0x11ad8071f627a7f896bc3b92db5895bb57c69bdfbe3c6438835132131d2b38fa9ce176806aa00a0b3ca4396cb3a9b117780427d80331a103ba3a4134e7a892ca4b95c87e93dbe29cfa6193bb9c92dbb1be1a11ad4be071f45198895bc4fc65b0b,
  0x1452a5a247aa39d103934f8089d438106d3829639d3aa2176806320119be69789dc92c32612fb1c45806435a9cc805a4b87ebe2be04cca2293f8028794bc11135080113d04644d2f2b1a800a11ad4bdabe5b9ca2aafbbe4c43c67a62bdb178b67,
  0x19997534508659548dec6a899a5a8661aba28a1814180b23d38035495ea01be93181905542fdb903b5aa4bc7450a5a247aa39d103934d80a12f3270c8936be88e0c66597be79d14c7809248a4238235d4ba104a3a31a197556306ba63b7a9fbc7,
  0x19ea8b78b800021221052480d00096587b8be9f400032631d876aa700096587b8be525aa6aa57761097758ac3191915573055552fc34f80834d80a3157a0898b8b45305645104fa9b4c78099e8963be235a75c952a61be0879b8c03730ab9c988,
  0x117520c85a80eaa7a9b4c7809b909dbb479bc45004e9639cface80b86f9e8aaa356200be2917a1da61b07ad4be0bedbecc6ba1175345098895bb6eb24954b23b6dc6a899a5aaa313aa1809f80f2cf52e171acf2c3a2300032632387620f80e162,
  0x1350be79d54bc814252a09385765ab1ab0c6dbf0befa99a984c7aafaaeaadaaca52b5a80fb9caf7bd6aeaae9c44c6c899a5aaa313a9d503c070811776a2910945988b314008aab23d38035495ea01be993192f89f8f50032d5b549ec109459531,
  0x1008726954c67517a644311ab0a4006ab2777aa7aaba9bbefa99b63aeb8e28e1a1a385365a47915aa20717a6b598794bc814b9ca9ea63919bddae9c44c6c3502b3a971779d530e815365a47915aa290c913921929a98a09b4dba5bd63b8aa1c64,
  0x1818aa2a9e071390ab2bf3a61bedb9cbb68fd8d8bdcbdba9713a9ce03c1778192329a695d90fab5314810a2baa720f80e3278179e8aa8c6bb24c37beaab4a289698182749c895c9d3ab38e0c66be79923278173eb4cd145b1b39d32d2e54ae0e3,
  0x1b9c9998c0bf2bf48dfae9c6a3142b3a979e117299200821181c80c9eda9ba9c9ca9989c99979c8996bcf99094ea9d9f99f6380746943b0d879a12384367937b0c99994cc69bd3bd2bd5aa4bc74892b320c1ab88a10e992876ab681135081506d,
  0x1531175a1294c928aa995db9c99bab5314810893bf6b70b28beaab488a99200820d820004ad68adacf2c310d45f10b45ca239ea9e8c62aab88b3238bc31481e0a0a4389416f0b196aba34ba104b9d41e01d10a004ad68ad89f92b87b979879bf5,
  0x19a99a7ab6c6fbe8ab3bf720d820b3a07174e1778199e8a9ebf892dbec921c6b95bc4fc7bc3ac6ebdba97b6709f82285a80eaa70072d100032331d21220c20a008bf7782be64c011a3202bc92a95ebe993192facf2d54240258f5b549ec109459,
  0x1ab731c13c8f835a824c2a247735bfe58b35fbfd59738334d1dd5893563431cba2e9c73551f8aa290b96b17678d57f34492bbb3b0e929b07a11b8c925bfcb60923a7aaea8ddae8b72bfb9cb34831c2b31ac13a10e0a1a3996982381e21181ca99,
  0x1abaab9a5ea16abc450aaaa2ebc9a805c459958d38e38838034831c1ac1789e117013aa1827d82646b93b8a68ce8cb8a524719eb07a11ae189d000ab731ca0c8cd82500924719e8cb89db4a32845e07124346b93b9b5241abbabaab9a5ea16ab8,
  0x1878bb3a9c92ac07c06c3fbfcbbac05affaf2822a63c041aa7f41ad807a11be5b9cc0306fa66bd3abea6ea85bccc02c01c003481aeb6717882770c8c22467393551f859136f48c0b134d1dd589bff096b1a82516e00693993696335a82486f23f,
  0x148e481093a15178827b71c0cc72c5ac03893be4c53b37c6ea7db6734882986e08013f07f13d07e465339b4a33b0003603551448a087056982876d16fac08269e227b210a07938bbb917494935b10823c7fc09c08ab18c0ab08bec6d90ca9b92b,
  0x11c22469411c02431bf2411be23f1bd00032d248c0d0092471c22451c02431bf56982835476fbe6bf5bf2a3121081ea9ea99aa8ab21aa7f41ad13c1774cd3610dc35d0d349939997a95f92d9219a99595cca93a7ea90a8fb563a75b89c435027b,
  0x18c087a881bf092b878c0fc3f923c73a613488298e288cb9c8bebf2baa09f82b893bf6c43b20c6cc0e8f31ab176b6707182d332b1a2e75641b954b18100035c34387024582c0dc49939998e95f9219599fc893be43bebe3c64c0e97d07109f82b,
  0x1c101ad0f0929b8db5bb9aaff71f451c7bb45b73b72bfb87747a35b35534fac1a978760a18301a355c31845906393b86a14104845530d44c2f4b1a2f055118724294182c35d0d334208ab7197ac7d35476f351753b14921b13a0996e1787ebab1,
  0x18f31abb67071833390bf3bedbb6957983981376ac290a82dbf8b9ca15bf6c51beac0e8f31abb6717983227e927a1eabf973a3f894975a121730a1bbb974a3248735d944b14915b1306d34dc09ba69c3c12ab0c08c1190c21080da9bab1878b9b,
  0x18345901f821080da9ebf89c3c62914aa2919bddb45b6bc6c877ac3ab4a3b17783536f48c0b6be63202bdad3915bf58798ba06d818999bd6b45c6a591877be7a4509f834390bf3bed17682bbb6957983981980a63179832bf8b9c8fdc51beac0e,
  0x19379eda32944aaba2e9159c3a9ea07a13c11ab2921c13bb3a9c92ac07c101ad0f0a99a61a09b5b926b95bd7b4eb9c8e28a471f45193eafbbf6aeac29c6e896355ac12461ab88a8f9a394bc836765921ab0a0906d34da9bab1928b5b5b9a3c8fe,
  0x192c95bb5795c957ab30a13ca32680cbf58794bc836177835179a74833360828c0da31c04c0cc728b8c5abf2afbbf6c43b6bc6c355ac12111abb672468379779a19a099f99e824bfdbfebab9e0bcf990938aaa945917c7f96e87a8c0ab0adda12,
  0x183e048af006313d06244c2f445831855d1a5b1a2f0551189878a998e78e48df3b1a83bc7ac32471ab1448a08700a183d390bf3bedbb6957983981980070835913bf8b9c8fdc51bea877ac3ab40a417783c3a59a7ab5ab631481cc6fb3a92db58,
  0x1c7bc37beaab4a0e9cd8407e2a2a1ac7f4a29a947bba7ba95ac63a59a7ab5ab631481cc6fbe894bab394332680c98fb0dbe107182b5ccac5ac4a8fb5683d17783c8b8360828246837c0da31c04c0cc72c5abf2c65c41b6bc6c355ac1211b671ab,
  0x1b4a2fb8f09fe34c87013b843a589c434b9c3915aa290fab5bd63b1a83bc7ac1aa3a0e06c3158420018a49be87388c9da89aa9413a8299fe1ae178a0a34884181c21081ea999a99a7ab6c6fbe8ab3bf720d820b3a9e892dbec921c6b98f95bc4f,
  0x1babbe88c0525aa681e9d3ab3bf7aab31584234884198914377b35620036021ba1d59c392350815aaa917b1281895fbec879aa217684095995ab249e8a31c04c7292dc5a95bac6c0398f06fa66ac7a71a87bd2bd5aa4a69c00a95a0e84431c9da,
  0x198e36182ba318971770d197a07084492d95baa999b9219fcc04c72c5aac6c0317bbcec15c14c01c00a95ac80018749bd8728a98ca13b843bfe9e0ba3a3a34d1ddb9692a95ea014ba104b9dbe993141e01d41c01810a004ad68ad9bf9b5ad3bfd,
  0x1829c7fc09c08ab1ab0c12c6dbf092bc1692ac07a99c0fc3fbbac05aff8a4a618e288cb9cac8ac6c03c7bb45c52c6ea7da0a13a84776f177088881bf49533abc64902901a2d0a4071846080af007f13d07e13b07d465339b4a33bc0da1103d4da,
  0x1849354b5fb90990a129dba32b1a2f09c3c111ad0f08a4c10bf48965b85504b44519491789e1170a1834984832eb4a9a099f99e824bfdbfebab9e0bcfa2e990a07a12938aaabbba32945917c3134d9c3c11179a74846bb335583ebfcc101ada2f,
  0x1bfb5c15585545504c33912b313b0a40a103c17684a4bc9e32b125035130b1ad126ad2357841349848937944938945b7b915a0790ca63c0f923a618e2b9cac8c178a4928baa921bd6c51bfb5c15b85585504c34b43913802b317613b9d503c178,
  0x12464f242602b52a16d9258a413a847a11c7fc09c08ab1ab0c12c6dbf0c16c07a99c0f8e8aecc05affa618e288cb9cac6ac8c03c68b45c52c6ea7da0a84b9b630d0372f935175334c78ea1517884945405aa13b0e8a4924b4e921bf49538dcc42,
  0x103d87614384d0491427368673491d43431cba4894ca2757f34406c765aa291488dbd689638537c37631c30e07003d17784c71e35473196b1ad111a2e9c7c603491d4a2706c765aa291490c90b47b90a84a4c21258c25551905511893222c492b,
  0x1b72bdc89687739131c30eab40a103d00607084f00586a14107913f07813b076868461336a2eaaa00059958d14486d27d84e83035a32c35431a34e3083482f645f07345906545305744d049a9bc16a99b5bb74aea8ddb28bfb87747a2b3a970a1,
  0x1addc18c13befaabc06b5bbdeaffa9e8e2ab288cac6ac803c84ba61b9cc03893bf6aea3b7bccc02c01c000a41ae8507363432253492302b04bc27d84e917915a13a0717784c1ad74f92114384da09b0ea6388dab1b60929a9e8e792398fbd6c3d,
  0x1c19bc9bdfbe3c741780090718537260079eb4510094db30e0e2c198dabc8517a64aca00b2a74ac2a94ad2ab4ae2ad4af2af4b02b14b12b34b21ae85085e7bba7bac90889d68841750cf1730ce16f0cc1794da88197a07084fc7f96e87aab08c0,
  0x15c425cc205bc23b5b82305b271486c35d13dc1f35411bc1e34c0fa3480efc80bc34c03ce4b83b3c24c19c69bdfbc1a6dbc0c7410e0091788544d99d6938b0593749438f48e37d48836b39127fc23c225cd27cc21c2086c35d13dc1fc1ec80bc3,
  0x14c63e0c24c19bc9bd3bd2a8da6bc74071856094481351a1537c2315b823086c3480efc77c76c24c19a7a3b1a6bc741798557e33290d13230bf31d0ad49538bbbcbbdb5e7efbbe07185339127fc2338825dc2238023c37c2313762265cd27cc21,
  0x14cd3f3c19afbbe43bebe3c74858821aab9e83270c8b8f964a48b8d9689d6938b0593748135149338700985349438f48e37d48836b17985539127f38e273c23c2237c2315cd27c5ca272c21c205b823086c35d13d35a131c1fc1e3480efc80bc3,
  0x17ecbc4009854c62968bbe07185617985539528ac23c223762265d1287c21c205b271486c361148c1fc1ec80
]

def certLeftp4 : ℕ := 0xc7ec7cc75c71c70c68c56c56c39bc6c1cc1bbc7ad4bc4c0ab13bf9bdcbf1beeb9cbeabbfb18bc8bc7bd6bc7bc5b9cb1fb9fae9b91ba1badbacb9cb18b23b99ae6afbb06b45b37ae6b06b89b0ab37ad4b82b73b0ab6ab69b68b16b20b45ae6b29ae3b50b16ae8b25b39b37afbad4b28b27b24ae9b1fb1eb10ad4ae6afbaf6af4ad4aefae8ad9adfad9ad03aa269253266250127111acaa65a73acbac99eda94a9ca8ba8c8788be4bc230ab22b382a897a3f97496e87a928929922ab2a96a8ca6987c4841e620a9e58969d096ca618218fd722a7a0d19f4aaba9ba9d88baa9aa88bb88b0f995caa397988c954aa12e5879145a708e58e0a60a9a7e2a2913a8e5a7aa8498fa87a8ba7ca85995a88a86a6ca692b3a81a79a7ba77a75a613ea86ba6ea6ba667ee3673799379248b090e99d99ba548ef9e79fc99c9f39278ea91c03a3814b2a2ca379761e693e91ba4292285e85d9109112aa8ba92892291f88e8e83548e691138b85d99a1dd0be1d2a298a4a069219990209f098685e2c3a09a20933a138e38e291b91d89a92a92488e8d72008e88e48db8d88f78dc96095a8dc91b8d98dc91da0fa0aa0d8ec8ea8e68dd76d9220989d406e2688e78fe0ad9219fc93f98745e29801c9e78e79e58e48e391c9e29b69129109be9d98de91f90e91489391291d91b85e93992c94398b9208da91e91c8d95a18ea9b299c99b8db98f88b99a8fd8de8d889699d8ef99995388e9848d985d8d497f93d93f9779548e08df8938a497196f90d91990d91492896095a8fd9538758bc94288e94788a8ff9408de9299238fd91e85e9198978d79189149108bb9068ff8fe8cd8a78cf8ed8e98e68e48df8dd8db87e8d888e8bb8d78d088d8ba8c38c18bd8bc8bb8b98b78b68b28ae8a88a487b87388d88387f86e8691b16288528518453c883f5c65c034947b2b327d13a3bd41375323f14324900035181b0ee1ab13081672280c4c14bb4b94b581021213a12480c21020d6281778043ab1716282930f91041302b30ee0e31784bd0a47fa4c85c64c25c04bc17b3b10a33b83b117b3c43c33be3b73b56281787870007f54c21ae6280007f37f20e10e00df0de0713d83c63c43be3bd3b83b53b13ab6287bb17b06f7877f00007eb7ea7e47250ac14527b07135d27d4b55b82b31737d07cf4b54af0007ca0c50074463bf7c845b2ae0921ee00000844c35e3b71061982d45bf5b90a00700a403c27c7b10a10610627a834b7ac4b43481ee2b37a50084aa43409f34d2b309f14e16c09e7963513e73883773d512625207003c73803b75478e78d08d78872b17607003c13a03603c3c317678146e46f5b34af0a009b06b77f35777e3bf03913a3ae4bc09e23d17716377902110716215821377745b71f00845977424874f3b976f1ee1eb17435d06b3653763162fb06845044c13a00606c06b0c82ae06b0c675e09f1761403853db27438236971f17a37c1d435b2b375f75e31c30406a0a03b03571ad75d03975c38e3c21ad7595841701732ae14209f06d3a571723234c5a108e27c1ad03946145213c13c1263e23d03be3b724835e0a11ad14206d75600675474e17a0a27533517513eb1ad10e14474f39e27e2273473aa1780a40711753903c911c0371aa0350040cd0250312bb2cd0000b438237137006d44d7530002cf0ac20a3990da2682893ae3a53db3e33d13ec0f00032f20fb42d41c00132d0c600608e09834c00238537c0bc0ba3763883647457442450080a13be13211000513c0c50cd0ab38148806a0711db2a100401610927e27425e23d2272323e73dd3cb3b039e3a725200b4a74a64a84a94ab00943f0a438900a00248908848548648709248806d3470ac1765240aa0a90a836c48e4bb38535424614209f42813c7171420a403c73c24300446621110e2fa04c11013211c1060fb0f00e53dc3ca3b83af3a639d0033bf42341640f40a4043fe3f844542f45343152400873a1a418e18673900903713d19d00573621300720f20d20b71f19e00546014f17216800843543316216116000035a35134c34200810b0120112981983032f105413c13f05d30a4392cf35434e13a00031530b00106104534800943b75273000644016e2790054bb44943a44871e17627a72b27b08708608508443c3473460037260040002b12bd10e11a52400644132e2f207704603a71714103d4d53a105b05a3122f623e05d00504e04534814270c44744a78670a20f707
def certRightp4 : ℕ := 0xc1dbafc63bafc71893c5cc57b34c1dbc5c1cc1ac0cad4c0bb14bfaae6bf2bc8beb8d817bbd6b20628893bd1bc68bbb34bb8b0a95bbadb699e9adb920920b35ba1ba0b16b23b6a8dab09b918fdae9b06b83b29afeb45b37319b2dae8b0ab37b188bb8e8ae6b4599db3ab29b1fb22b29ad199bb23b20987488afaafc85d91290888e738ae98b98c5ada8854b438b3855c75c1357351a4e85ba72acc86b9f4ac6878a70aa1a9b8c027c2b1929361568a11abf975921a09a9da998e5a9ea94a6ba7cabd35434f35b926a79a7f939ab2326a7a4c08934948bd9eda9ea9ca6092d960879a794b892c2b392ba61a7aa8b00992132ca888e6a7aa7988b1aa88c1ab924919a85943a88a86a8ca8ba4fa81a87a84a83a7b17b8d8a69a78a768594c93aaa6fa6ca6717648948fa5f8e610c91192d95b8d792192c99a9609e892d92891f4305971af87e9f3a4958a8e291f9e78e491e98f91291431aa299e79e591d8ba8ea5899e591026891195a58832227b8bb897a0599c9fc420a2398791d3239214bd06aa149229208da91c8f08eb8e5a118a427d8e98e68dd8da9428df99d99b8de91c8db8dd91b98713aa0e8ee8eb8e88e027a92448406c0705c78e8a0248896095a9f700010d8c141e8ec9258e692292391e9e303691190e9524588df91b91291087590e91f91e91c9d096c94b98f9998db91d91b85e1718ec2b399d8ef8de8d88d799b9999538db8a498999c99a8fd8939578da8d898600095c09e0389208fd95385d88e97297006a87593491692a92d95b9548e085d9198f791994817a1ad9188e08ea8e492091f91b89388e8d68ff9159118bc9079000a08f914089c8ee8ea8e78e58e08de8dc8da8d98bc8a48ba8d18978bb8c40028be88d88c8ba8b871f8b38af44c88d89f89c88e88400413e86a3f84461ab0a409f7f31aa3e33d13553473497594c94237f243973c74478843975237c4b42b34c630f4bd31d3dc3ca3b83af20d35c3283222111637774041ab27c40f00640a00931931b32734831530f1ab2b21ae71f3e33e23d13d03bf3be40f3f841c40a4417f342842340f40a3fe1ad4407f34883e20004457f27877bb1a91a71a51a37544c34bd42d42841c41640f4043fe3f842f44a44043f1af7ea47b51743041317743b0024893b02b30f03a571e0c603d0083a73a644d3504921ac1b100007131c00031558d1100700684875bf4ba5563293b83b93a70a44860702ae1081ad13b45914048132c1d40f035030e31c20c2af10f17758531514251752b3eb1431104c83915925c64c35c10a106b24643a07017906d16f14327a1aa09f06d13c7380a45c01ad58c2432453a639e39d4840a135c00013b5c031c04c4b93d03be5bc1ad52521142000452452000821010b43320e20d20b38303d5bf07127d27917658b07058c38535434c45b06104c0451760a400249232d09f17535a0a400875c5244c75ca38e58c4531ad23258475c35127d13f03703945b4863b635d2b317100114127400027d16f13f08e0062b317613a0704b53485b837c1414802b324732e30407705435c3564c84c24bc4bb5be38248627c17809f1731721791782b30a407135703d4cc2ae1aa1ad0a10a15cd5b23763bf17a1760a20064955c54c00011ad42d10849510710b42542b00217549359148d00871f43145300531c59607149838a3945bd5b95cb5cc5c65d04b409e3484b83c83be03852449217417117348106c00038017316f48e49448806b23f00903c00309f4c64bd13e1421731711754933883640025883182cf41c00439038f38938137737d5cc5cb5c55bd5b35b93842b22a92a72ab2ad2b124406f10e59827c06a27b47b27327527748027900207148908871e17317116f48917927a3883762ae1aa0033c44c935d1ad13a13a24100910623f24614255545035035b35534f34d3493434c74c14bb4b94b54af0a009f3c33bd3b83b73b53b13ab0a362875371f0000a45c024524324103924203c00524513c03d44843543316216116055900010d51752e52821021300720f20d20b43152435434e34810e00410910741931b55755145204600514145403b32635a35114200455d55803645844c35124624900014317017b17400a13a24678714575300017827c17500a17517317116f78747a06f00030f10c72500300531c32152900827f03703946144c03c13d0051422b04ae13d13b45544c24045514013f13b34c1440392b57bb0002b2008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2137 then sym :: acc else
      let shift := 12 * (sym - 2137)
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

def fp3 (x : Fin 5 → Bool) : Bool := (3974930560 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 5, by decide +kernel⟩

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
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 false 4
    depp3 nonconstant rotated
  rw [eqp3_false] at reduced
  have := lowerp4 4 reduced
  omega

def fp6 (x : Fin 4 → Bool) : Bool := (65272 : ℕ).testBit (tableIndex x)

def rowsp6 : List ℕ := [0, 1, 2, 3, 4, 8, 9, 10, 15]

theorem rowBoundp6 : ∀ r ∈ rowsp6, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp6] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap6 : List (List ℕ) := enc2 4 4 (rowFun 4 fp6) rowsp6

def packedp6 : List ℕ := [
  0x182e00582d13d04882382c44b2b282000035281f14482b82a2bd55117182924400982882782624340282582434924624023e03c13f6af005823a9913d04882044c2bd44b2b200055034981f81e0396a315721081d15620d15520b15400021281c,
  0x106583c00035783b81f24781e10e10c0030396e900582283a13f06c83983883783600083534981e83440b83324340924540a24140823f40782782403c83203f14483103c13f03b13d03a13b03900014283007414082f07313d07213b07100081e,
  0x103985084f83b81f03c84e40224200983c24517f84d84c832a9c84b84a84982435281f24603c84840624400984724118424318c84613f06ca9c844a9b83282483524613c13a03c0376eb004842a9a42628b83f32218e83e55e2e183d45b06c459,
  0x110e85d00617b080bb217707c00030e1788588574252794242754222774232734211784532b14488568558540007ba78675227c1aa1a81a61a41a21ac6fc8532ef06d33a57f19e59c1e700085236134207006e27d6f16eb83983a836837851826,
  0x10c53210b33230bc176bf348f33048d32749933948130c47a2f3aa12ef38b11f3891144c33864c137daa0868867866a9f57f19e85d86386286186085f5354cc4b64b44af46534227d24810e0a50370061af70103710c85e036109035107034000,
  0x13aa27d2481b010e03c03a0060a57047011ae8750cf86f85dbb387085f5354cc4b64b44af46544627d2481b010e0a500603770386c29886b32d1260094720005354cc4310a500686f00486e842a9a86d42629242428900886c29886b31509832d,
  0x126600886c29886b32d0c549933831208e310085176bf347e30047c2f7bb533a833bb48823426f159c1e7386108867861860881880862aa487587e87d87c7034be37386fbb3a9f85d87b4b736b87a87987887785f5354654463c93ba8763ae3ac,
  0x120d12d20b12c0008942f006a89346489289100057f37630f27a06e1777064492b200b2af4472a94442a74432ad4462ab4452b53de2b14480007ba0a48901ba88f58530b88e88d31426e41901d88c88b42328131e0a948a31b88a88941525d417,
  0x1aacaab32c70f8a781caaaaa98a38a247b8a18a089f39537734217730e71029889e86b00729a00053543100832c70f46d0a47051ae45486685f89d89c24c005251bb689989800e10a89700f10f01010900d10700c00089612e20e89512f213130,
  0x1aba3438c7aa0bb98c2ab7ab6ab5bb885dbb7ab18bf8a28be8bd8bc46f8bb8240098ba00410f01fab00001081068b82085b735337a3048b78b60003aeaaf8b13477121fd8b58b45801a88b30003acaaf8b18b019e8af57e2f38aeaae4980c5aad,
  0x14461ad8bd8e015e8d58df82435281f34230f8de7192338dd3893258dc8db0003bdaaf8da8d900984dabe84a8d634771284c8498b024715e8ad8d506b3368298d48af4990c48348308ae32d29c8ba8d3abd7108d1abcabb4af3415d08cc8cb8ca,
  0x113c03c23f71c8f032e8ef8ee8ed3576ed2471955682e6ac77193601274cc38c8ebac68d94bf8e88e78e68e53885d12493953364990c4ac5ac4ac3ac257f7068afab732d29c8e28aeaacaadbba85d06d2f1ac08e18a48928bfabf8d330e8a089f,
  0x140624400923f71c8fe8fd13f06583a2431852411848fc48e3328378448ad85106b32e8d48fb8fa8d18ee8ef8f98f88af8f78ae09f37eacbab88f5ab78988a8aadbbb8e1ab1bb78e0abfac98ed8f4246ac803835671d4031408f13fd84582482b,
  0x114106613b0634562d14592db00083b81e90382f05e13d05d14106613b0634562d14592db03c71e35671d14590290183bac803824671f6eb83983a83683785182682483524603803c71e89c28b0052589004148ff8974b410b49e10948913a831,
  0x18f6ab78f5aadaacbba898913912accbbc9113492b88bc8bf91044f05844d05100035290f8bd03700814172200820b3f190e88c90d8a48b890c88b90b88988a20d13790a42327c90990890751b262906bb631e31531231021290505e13e90405d,
  0x192a8a590c92f90a30f24c20f14c211143929a9a52828351e27183fad332131710e92e00492d10b3f192c92b92a929ad251e271927ad19259248fe9239229214823178fc92048091f85330aad0bbf91a919bbe5871c29168f78af9158ae8e3bbd,
  0x1ad9920aa132e91e8fbbbf91a8efbbead83638ed8ee9135871c23572dc91145b06a44f05513a83172283e24671fad713f06583aacbad6ac28378448f5ab78518988aaaacad5ac19038e1aa9ad4ab28e0abf8bf8308f4ac803835272400492d92b,
  0x18be8bd00893728752914c9368a520d3f042502b9313219359349330048a492c92b93110c10a00820b7293f320e9323f220b3f18a593121000893081d3f320b3f188c20d13788a88b90b88951b26290742327c909908ada9249258fe923482317,
  0x110773100894292952a29094190041b02094093320b72988b42327c93090b909ada8fd92493f92393e93d93c48b31d06a88731f91c8fbadc58e1cc5c336e5c637fadb8af9388ae0a136f8f6bc08f5ab7898aacaadbba8e1aa9ad4abf8bf4be107,
  0x135437a3048b78b60003aeaaf94506d94a06c45a2e183c94984524685084f3523443221428de3467363838f794809f37e9478ed8ee9463bfaaf94506d9443f620e9323f58a593193510d73200894292952a29094190041b020943317212935005,
  0x1ae08a2943312bc10a121073b3f095194252a28c950842aa993094e42628b93132321092a94f7322113f793192a94e73694a94486a8c58afab78ae937adfadebba8f68e08a703d2ad94d830add82094c000344ac894b3227383539385b62080a1,
  0x18dc8db3556e9ae395421073b3562e055e18f3227388699539528af868ae28ae8a9adead5ac193794e8f694dab1ae18e003d2adabf8bf83082084a00081fbc194b0a173c29090052b15194093688920d13790851b26289e94f9308e010d732aa9,
  0x18a9adead5ac18f68e0bb795d94dbbcac9abf95c95b95a95909f74072888c90b88988a9099089079239258fe920ad9bbfbbe8e3ac2868ab4ae5ae495810c06d9340a173f34b8f78b309f7110003acaaf94506d95732995693b3211888dd55d2d7,
  0x1bc0ab88af8688ae94e8a8aeabbb8f68e08a7ab295d94dab1ac9abf95cbc19641c296391e91a9130004823b3aaf96234a74172189e9530036e984b937314172952961833abe84c84d8d6ae9ae88cfabb8d4ae795e8e48b0aa0ae68af8688ae94e,
  0x196483037796b96a96981fbc10a174423e8ef38b32e8ed8ee0003bfaaf8da35674383105896844e2c134a74113f06c83983694494c967aec4830a0a9a31772383f93f48c329aeb8dc8db355724ac773c8eb92696600573fad87409578d49658e4,
  0x1ac4aefaee8f5aed898ab482e8e08e1bb78a4ae08bc8bf8a296495cbc134474572888c90b88a88990990790800489c6e995396195284bae903872484e3567438d98d48af8eb8d18e28ae9668f8acbac38c38f5aed8988a8aeabbb8e08e1ae1ab1,
  0x100510874716c31272195300055a54e31531021200524774696e72890d88c8b888988a90890795296183389e84cabe84d92e8498d684a93f92492282993caf283403d2ed8cf93b8cead08cd36012796093a95faf195e4cc387af07448e29658f6,
  0x1ada93f9249228fe93caf247d2f993bad08fa93aaf18b4af034b8b35801a83447458e29648af9658ae869acdab88f68688f58abaf4bbb898accab100997296b96a971970bc134674800493094e92892f8a490d9068a28b8af396f95b95a1060a4,
  0x1ada9248fd93e38a97337f93f92292593caf247f30293bad091b93aaf15b7353af03548e28b706d7378b63467488af9658aeaa0acdaf58f68688f58abaf4bbb898accbbc00997296b96a971970ac820a74914394121072a41b02110874788a907,
  0x18cd8e296c95e89193857e19f9778af4ae0d08ae9768f644703d8f58988bb00971514274a8bc9658c6af7aadaf6bb8ad471f9759018bd97400493092b8e092892d92c51c13b20a749ae48308be8bd14274a14394121073141b020106747889908,
  0x174d3140ee98598432211a983afcafbae7afaaa0acdaf9af894e8a6aa997993197d10a93409f74e02110897c02097b8a490cab090a41826c90651f14351d13ebb697a00521174d3ee9409309288a492d92c51c13b93100897905392297896d91d,
  0x18bb8a744703d8f592fb049069748a2af39581430a400510a75009731505317600697886716f0b7993992071311b0393e93c98f96dbf4bc2aa098b8681ab0d9afe31025898a9899880004b03b1987afd9861438da03d00510774f731940933211,
  0x1906af39581430a400575399b0eeafbafc95e97e000876314afd99f05397892299296d98fbc499c99b0e431226141601710897c74f8e227c4538f699ab072b11f099806d73f4bf8e88e799799699599474e8e3bb917907fb06aed97689db05979,
  0x12b11f0998bc68f799f965bfcb05ae597417907f8a248109700047a3438bd3147542129199a398c8e298b8f61ab105b0db0c06d73fbc68f799f48109731e27d31526c95451d96e72841901d10a750965bfcb0594e8a79798a68f592f97471f3e2,
  0x1ae5b1097471f3e20008bd14375699b11a1a71184c29a68f032d8e289157e19f27c45317907f8f699ab072b11f0998bc686ab0fbc7ab4b0e82448e47a34332227827627427297d0a175599b0ee97f9a59a49a38e289157e19f27c4538f699ab07,
  0x174e89e00929c32c12592e984985983afcafb4cc38795fafa8c7869acdaf9af8aaaab193131597d9ae99b0f9afcafb4b69adaba7559ac94c9ab9aa951ad292731475400286c7539659763b2b119a703d8f5890af9979898adeadf8668bb009715,
  0x19bdb179ba9b99b88ad93b06b32d8dd8fb9b79568ef3212839b694c52914b9aa951ad28af9278ae9268f69799058f592f91cb16acf9b39b2b15b0baceb149a0bc9bc8aadaf6bb8ae1b13b109b189696fb129af1ab75813e90d21072841901d10a,
  0x132e59032598f8e288c06d2f11090308924272931074559c500875a10d732ad7aadaf6854827ab27873d3b048e18308a2ad338b3899c49c337632321095a07000420a75b0008c094f93132393500400875a2d485155d1879c284e903b189bf9be,
  0x1aa838b3899c49c337631595a00975d01b41926f94092d92c10b45720f9c713b8a400874c9313159c6009abe84d8d684a9c158330247e08f31226584c8499be5812f947c08631025c41701841501324715e8d5829ac557f7068349bf9bd992592,
  0x1071311bf4bc298b99ab1e999b1db1cb1bb1ab19bc9ab9bc78abaf4bbbb0eab29c68a6b1088d8a21ab75896fb129af00475e14d52914c20e45721075b10a8970321090304272938fd93e8e210745506d2f19c68a48920052518e18a28d330e8a0,
  0x194e71f9759c89c334932332127d20a95a06b03693421076000924716584cabe84d8498d684a00034981f31124881e03975f2dd94985184e9c2903b189bf9be9bdb179ba9b99b88ad95606b32d32128394c52914b9aa951ad292792600975dad7,
  0x11a803871e3446ed90384571f9759c841937835783b34927d24695a06b00534676104314082f04213b04e4482ad13d04f97803c8ec75f9c158330247e08f31226251a13795194252a2909be5812f947c086310258900988940933930aa9827ab2,
  0x19cb9ca99c99b75891cb0d91bb25b24b23b22b219aeaa0bcbbca8aaaf68abbb8bb79c68a6ae497414375688dbb68bd3157636af24140182434924623e03c13f7626af9c913e8f148910871388a9078fe84d13d04882d47d2f984a44b2b282c580,
  0x12f947c08631025898894088990892547f3028b634676124517f82d24718182c84b8299039c058f31d48a0aa8b941826c31e27d95451d96e7608349bd5903259929bfad793f8fd98f59232e93c93e06a88773f94e92f90600475e071311bf44c3,
  0x12a362739371e3df03a3cd3762f46293947523e006e3d33aa3457863e10a23d97ba3dd1b00071a31161ab11a1a711862b3a56213a061f39f61d39a61b39500032297d9864c376418524200983d2413ff45906413c82f76284c8238208499be581,
  0x1a99a9bb288519c29bfb1827c8571dbb179baaa132d94c38a9739ce7648f631576391cb0d91bb27b24b23b2686ab0faf78aaaf68abbb89678f5bb79268988a60079cc969426349344b129af03c00400876539162239030e2526253920063c7342,
  0x1837bcc821827b2882435534931414203c0377680ee983855866ae590c9d3afb00031497d1a41a24b57672f18928ad8d39d291d91998c98bb0db0c1ab0ce966b1ab26b20bcdb09b05ae58a230e8a089f480b120a10097663ffb299d1846839bcc,
  0x19d68ad8f68f594e9798980097669d2bc476799a91c99991bb25b1c9189a2aceb0a8f799f4810978aaaf68ab9744479d5756315763965869bfcac1b0eb13ab18a29589d46a35511728458df82435234981f3141428de769184b2923f71c84483a,
  0x15841ba85627c6fc86f1ad0f1bf687a879878b2e8c6bcdb2db0eb2cb2bab18a29d495834976b99b10f1a710d9d99d89d795632128242502b10885e03184242676500286c73f8db355768ac77698d49be9c08e49c199227c8571b79b99bb95d9bc,
  0x137b37931427d17707000976d0489d18234492ae44b2b73441a75802f83461b058230100037b37927d81e14013e03d06b76c26641601710897c9da25d31208e31008547e30047c2f7ab086d31509848130babd6ffbb530d867880881862863860,
  0x1b2cb2bae49d49d30003141771ac76e0bc322292aec8404242893210b348f33048d32738b11f3891144c33864c137daa176ca9985644c2bf1ad473bb303c704b2eaa0bcfbc781cb31b05aa91ab4728babb7ab09d38a234976b9d49db86d00037e,
  0x1bf687ab2eaeeb2dae1b138a231476f9d495827c770bd0b31832b349dc1ac76eb33b32b2dae1b138a29d495831476f0c532c70f4993398ad8a385889800976d37f0fe4b736b86788088186286186327c6fc85686fbf6879878b2e914bcdb2db0e,
  0x130c880881860a9944c2bf88d878879867862aa487547303c77181cbbc8a21ab0efbb387a877ab9bc7b05ae19db27c77031476f34976b9d40009e1704b36acdbcdb2db31bb783282453527d10e0a500603c771bd0b31832b349dc1ac6fc1ab0ef,
  0x19e99e80b7993b0393e93c96dbf48f7915bc2b373bf3bd3b12b39e394506b1a7775bf3bb53399e2867862861aa487547303c77186fb2cbb3b33b32af9afeb0eaa99db90cb379e79e60c39e51730c21710c116f0c0b379e39e276c8baabd6ffbb5,
  0x1afa4af341af0343b38914aee8c2890868ab4b0e9db8a393149947a27d0a49ee00397709f3874ae0d04cd1270003c93aa3603439451ad780715abd03d1426bb8240069ed4719ec7879eb3e69ea03d17977e1039668f79154b50ed0003ba3b1945,
  0x1966b3fb3e9189e9b219aebc9bb9832890af98d4ab4870b3d9c69ed90cb3c94648c4809f01ac06d89903778a6e29bf9bd9929ba9b89d6bf486ab3b868ab4ae19dbbc294648c48027d1429620371a7789757b3a1ad0d034219e57e2f3bd1afc9ef,
  0x19e98e4b2195d9aeb42bb99eeb06b41bd28588a5ac08989c69ed90cb3c9e196f9f106d8991ac78b71e9bd24718e9b88439c293b9bf8dd9ba9b78fb3212838ef52914b9b69519aaad2927ad19c19be9c09b3b16b409bb98391b999b1d91c1a7789,
  0x1ad837e0a3a05a04a03a02b469ff9fe9fdb459fb9e48b21789594c278c99b11a1a71189fa9489478ee3577369aa92851c9f986c74696184aae2849b4478abd39f59c19f49be9f39c09f29bc9219b98fc9bb92083291b999b1d91c8d4b3fb3e918,
  0x14c278c8a58981ac78b9dbb489e196f9f106d8990a179235f8c69a4bd437d30e9db9169120004808b296234879137a8699d8bd49d79db8db8dc00048c8b296235478f96e73a9279c690c926943315899a0611d9449f89f5b479f3920ad9bbfbbe,
  0x1ab28e18f69edb487539c847a3769f089906a79436e8e3b4bbd438631f9db58e1cc4be1070008b28b1a08746a06961322736ae9ae2b44a0778f348791b439f5b479f3832920ad98d4b4aacf94a9578e4b24ace96595dbd69eeb41bd28cf858bd5,
  0x11ad79935f8c69a4bd437d30a8bf9169120008b28da348798a0909d16f09cb03af2ad0af1b378762b39e306b09f797746a06961322736ae9ae2ae8abb95f95ea08af07928cf4c278c95794a1ac78b8329658d4869bb98e486895dab48ad867b3d,
  0x1ad29b6927a0aad19b3b161aa875799b07966b1a8f71a777509f79706a7949e9bd8bf7867bd2b3d9c690cb3c8f6b3747a9f089937679a746a06961322736ae9ae2ae8348798356743b4ebd78d9b0bb14bc9bc8ab48a5bd590c7539019f08da899,
  0x19c39e306d7a47a2965af5b2dae51a4767a121ad0f090c98195e9d397e000876348314a1109f7a30f64b6a108c83544b20e0a0f3ae945a0e15d83324915fbb400030eb50a0d09f17109d93d37ea0ca0b0f91730b916f0b79ac93e9ab8fb9518ef,
  0x1a0e0a3a20bdab55a1da1ca1b9ff9fe9fdb549eb9fb9e4a18a17b53a0da16a1546116f460a140708877a406b30a91c91dacfb15919917b19b20bc8bd92751b42731b38a79169128bf9e1a139f10a1b520069f3990b478fc48030eb51b375849c4,
  0x11ad0f097f896a139f10064b57a8bf3a14070002a211a699b0efb0cb0ab528f7b57915965bc0bf5afeb0eb537539fb9e4a18a1706c4b47a7a0da16a1546116f460a140708877a42751b42731b306b30a916bc4767b1eb25b15aceb0ab52ad87a3,
  0x11a699b0ce9c500879a832bd347b07a8d49f58e49be9f3b18b4795d9b98fcb17b5106c7a7b53bbfb0cb1bbdcb528f79154b57a8a0eb59bfcafe9edac0b3c9e1896a139e71787a979a85892f9b298398ab58b26b57b219aebcfbdbbd4b539dbb48,
  0x12e03550b53570be48d32cab048f335aeb98d86db5b98e98b315173a221ab0ce83330e79cbb45512bc8828299df1ad0d0b5aa1498ab58b268f7b57915bd8bf79ecab48a403d77e9edab3826b481787a99dba139e74b47aa1738df5512bcb44789,
  0x17ab1787a91ad0f097f4b47aaa0eb59bcfb1fb2db49b487539c89e7a272a2829b509df9b2b5a983a1498ab58b26bc79ec2b29fea26a25a243e603d77e00044627d1aea231a61a41790a17ab28942502b95084242629232118832318f55d2d755f,
  0x1a2a462172a0d46317146116f460b372782762742729e30717af79c8829b28299839df1ad0d0b5aa1497fb0c9a59a1b26ad835b5b9a2931148009ab57b5cbf79ec2b29fea26a25a243e603d77e00044634927d0a4a287679813157574b6a108c8,
  0x1a2e5811a72791b65841ba91cbde06b7b2918bdd965832aa0bd68d4868870bd9b5eae19e6a278bf9eaa2d0060377b38f032e8ef8ee8ed3576e28d9aa06289ff9fea26b5d9c83498b29af03706b7b208b921a2b9f39f28fc920b373869c39e3172,
  0x18da0089e87b814351e271ae395400031e317899a3179a858009a3015e8df8d5314769b447b3b4eb4db64b63b1ab268e3bc8ab4a28b49b62a278bf8969ea0a10061ad7b42339d78dd8db8dc3556e2944b61a2f06c8937af2751ab2771b55831b0,
  0x1b0398398a90c96d1a7775b374be4b24b03bf3bd87637d2b3afd9869e39450a189906b7b901790895088a90789e94f32211a4c29a68f032d48f0b79309b3a319a19858c4a34aeda33866b65a329899b148309c0003bf3b331e3122b397d1ab986,
  0x192f90a8969ea0a130e7bc14c20e93214b52828300286c7ba9798a590c0003213108992107bb01194093090793394eb659313213102109347ba011940907933ada930a319849859d9a349d8a33389324a32b67b6694e1709e87b89b49b59b3b65,
  0x1967aeca9a83fae39542107bb9849d99d89d78db9b39b5983bcca993557681a7789b28ac7769b4e9c19bebd38e49c0b40a2f95d9bbaa17b9bc47678f631579a85894eb1e98ab68b57966918b239a1b19bd8bf7bd9b65b5ebb71ad7b4b48a279db,
  0x19e71ad7c21728df8d6ae8832ac5b6994a95d8b0a081ac7678ad981ae706b7974b69adaba7bc31579aa0e965acbaefbb99ee890b41a35bd9a28bd5b48a279db8980009e70087c108017abf3b37178a353ff9d1b298398468368439bf9bab5b9b6,
  0x1965aa0bcfbc7bd99edac09db90c8969eaa36757b3aa0e9658c5af7af8981a128a6afa931876afd09f7c315e8df8d5ae8832ac595d9ee94a8b0a08aaeb698d0ae706b7979efaf07b4965ac4aefbb9b41a35bd99c5a28bd50087c1a27b488bfad3,
  0x1890b1eb1db27b1bb3eb26b5cbbdb6eaf9b6db6cbd9a38ac0a35a36b6b1ac17806a0a17c515e8df54ba3787c789832ac59beb18bd395d9b9b17a2f8ada211a699b0ce9c50087c18f6a35a28a27b1e98ab68b1bb3eb26ad87c31ad7c2b6a8909e6,
  0x19db1787be9eaa3b15f248009bb400024654b7ca007bb38770a47c60003ba8763ae3aa1b01ac1aa0a20a01ae7c70f51a200797fafab6a9380003ba8763aeafd1aa0a20a00a47c61cc3526ec9c19be829ac5037789bd3b6fb4095d8ad98b8f6b6a,
  0x17b28518488d4bd7b0bb143487a5ad8797b5cbbdb6e867868b6c8f6bd2a383772eeac0b708bf9eaa3d06b7cd7c5a2186798b8f6b0cb0ab6a0a07c7965aa0bcfbc7b6dbd2b71b70b6b1ae0a41ac7cc7ca882038a3c77e9dfb5a830b6ca38826a36,
  0x1387bd1b6906b7979efae7af07ce965ac4aefbb982eb41b6cbd9a38ae1a368bf9eaa3d1787cf3ffb299d1846839a9b944abea99b283487a59f8a2faa17cd851848b73b4abdeb72bf8965b42ac2b6e868b6cbd9a38bb7b707539018b2a170a17ce,
  0x17d1000a3fbd09dcb341ac7c7b31b6da39a38a3697787787b0a47d0965b36acdaf5af9af8ab2b6b1ae7d17ad348a3eaba3438c23762f59ec1787cf1ac7cc9658c6b6e868a39ab4b71b70b6b1ae0a47d06ec03871e03d2ed360127a088b094a4cc,
  0x1aa47c71ab7d4bf68c7bcfaf9977a4187796527da401ac0a53aa7d570c00947230e0cd8c09b10004af0a51ab7d43398ad8a38618620004cc4af49947a07006e1af7d34261787734993398ad8a3861862b33863b320a4705868afeb0e9dba3b1ae,
  0x171e3df2b53de1b1a49a48a05a47a46bdabe0a40a443906253926273936233913422a33762f430e25203a3cd06e3d30063c771e3df7523e07863e17ba3c662b3a56213a061f39f61d39a61b395000a437d39e247ba423e67526fca9f9892b246d,
  0x1b7abe21b1a49a48a05a47a46bdab55be11aca170701aa7d800ab77a4db76b758ada21854a9f9898f6b1eb682b200b2ab43398b2ad2232a92002a71f498a5c3a4ca4ba4a9979967c78902af3e92b13ebb6a0a57d51ad3ea47ba423e6b6d27b3e5,
  0x1918b84b83b14919b828a7b81b20be4ad327b1ab1789624b47d9721a0692fb1031f1ca3131afb7f30f19da573221db3141b7a569ba9d6be39f6b7db6fb4095d8ada21b5b98ebc499c6fc387a55a54a53a52a51a4ca4ba4a9979967c7b7cb6ab7b,
  0x1b3a4b47d9a56be3a4db76b7592f91c9b591b9b48fa9b398a9b2b10918b84b83b149b12b2b85b45a59a04a03b55be197d1ab1a41780a107006d7da23e9475c6a581db9b6a0a9053141b79d69f89f6a2f92fb1091c9b591b9b48fa9b39b291d9b1,
  0x11730b98dd9ac93e9b79ab8fb3217bb9518efad29b6927a0aad1b3a16f7b84b4a5da297b906a8877da97998ab6a92fb169b39b2b0bb14ad87c3b109b1b7c1aa7d8b7b89dbe2855a41bf9be5ad3a5c0a40701787db23e9475c6a581db9b6a0a905,
  0x1b169b392f9b28f6b1eb689c6b10bf89b1be8b8cb0eb81ac3b8bbe789696f0a1b89a0d09f16f09c9931730b993d93c93ea5e865b79b3738b38937f06b7dd42127200a27542227742327942427b425bfaa5e09f9e593d99391e93c91a93b4b70f9,
  0x13131af31f1caa57a56a4d8d49bcb7595dbd78ad1ac7d8b90acfb27b89bf8830b8fb7abe9aa0b0fbe789694648c3152762742729af06a7df1db9baa56be3a4db76b75aa17dd37ea0ca0b0f99ac9ab951aeb9b790eb5b9b63217bb928927a0aad1,
  0x19a49d89a338932406a7df8d4bd71ac7d8a4f8f6b27830966b1ab26b89143557a4e273415bd3b8fb7abeaaa0b20be4b920a11737e071e8ce9d99d89d75911d23217bb92824718e8438519c29278cf9fa9489475931dbb9192f905b10b7f30f19d,
  0x105544e2c1a67a34a33a328e2a2a8f6b1eb68b1bb19141538b66be8bedb96b8bbe78be17282b0a10371717ea9e851a17151b179a66bfb174172a6441b27800abebbfa27a0701757e885752e27952d8df83cae88cf4c29a68f032d8cd8ce9a59d9,
  0x183153713d4fea5eb98b97914b8a8be82b8da03716f7ed0fb911a3444f055a33a68a3214153713d4fe48309c16ea097ea8518d482a830a39a648e21757e8a2a8f6b4abdeb7227b3e5bf8a38a35beebeaad6ac2be58be1720a10077ec00596813b,
  0x1be9b42ab9be789696fa6b00596813b05544e2c1a67a34822a33a328388cd9a59a49a3b99a6a174a097ea16f7ed85182ab4e447a697ec8e2a2a8f6b4abdeb72bf8b8fbefab2b96acdbe49e18be1720a113e7ee09c93d91e91a91391144f05513a,
  0x1b9b0a0a6c7e827b1db59232eb5b8ed3572e1949a0a00574692f96130f15eb108498d5b9a9108292467628288cd9a58d49a48309a3143558a6a1747e99c945b06c825bd713e7ee1ac7d88e2a2a1737e0b8991b917b908fab27918b0bbdcb8fb82,
  0x1be98c7bc0ae6b8ab9d17513f09f7f47803612ed0a54739760a3a6fa74b9b4654461ad03d7f302210a89703210903010745541b27842729394397a20a10e0097f1bd0b318329dcb341ac7d5b330a48e5797179a73a729fca2ca71a24b9ca6eb11,
  0x1a310097f132218e55e2e145b06c83e83d45906595384b8eb3161c04bf36ea56b4b2791b69c6ab138631e9639d69108ad2467628298ac03d2c9828a6c8d0b6991ea6791d8cd9c944e057825beb48a0a8b99a6aa6b9efae793997e96c95ebf0b8c,
  0x113d7f805884796813b055b9700082ba766e28cfabbae795e9389cd4af0cf870830b97b4fb3bb808be1420a0a75bd0b34b330a48e57f403d7f3b31a6b143558a5eab2b9eb32b8ab9d17513f7f534a5b41fd8b38b53442aa5801a654c1653107bb,
  0x197a27b1ad14214013e06d54a7f92aa54c1658e94b134a5b41fd8b55801a63107bb83ea3192f95330f15e246a78178ba1a7682144c04fb4e2431853432a283d9edba08c0b9fa5745906489dab3a44aef8c4a43ad355a54a97a27b24023ea7794b,
  0x11af54e7463127218a5a06b7f0097f19b995332218e8fa8338b424318c8b355e2e1ba345b06aba213a9047f824517824117623f175ba18cfa679604b6a10a7a38f4cc87e87da3c7f39c6ab1a75b31a76a57a6b89dbb7b9eac43b2a79b55b9b55a,
  0x179c3422a154a7f982d82c3161c084b8eb4bf36eb4b38631e13f7f527aa7d1bf963bd191e9ef93909ea7a38f4cc87e87da3c7f3a75464a7c9d555848a0a8a6ca6bbebb99ba4b7aa9fbeab38ad68c3b8ab9da7b2085b735337a3048b73462b3582,
  0x18cd9efae7afaa6c57e19dba4b82be93c8a7fa47a7eb11b9b27b1ad0a009f30f7fc0644582d813c83140583945a2e155f18c55d185242a7817824117623f175ba1a76827b9700083534b24614203913e7fb1f23762f25b334157e19d4ae0d030e,
  0x13522ceb4b38631f58e1ca31e180b98b96628a6d27b247a7794b55b7fe76224752e038a3c2c99c944e0578281727e9825a5e03ba24b8734b34927b17413f7fd40023e76213e7fb24715e8d5829a75b4e8d14af3419ed8c0a578c23762f2bf1ba0,
  0x124717417207013d8037f9316179ba1a7683255b7fe8d48ad3432a28ac13f7fdb508d0a6730f7fc9efba5a129ed4b40f1a808c088fa6ca7b91088ea6bbf0be2b38acdb8096f90f03927b800539172a0953816f537179a66bfb174a8036e4be107,
  0x1bd1adcba7adbba6a129ed4b40f18c0a8088fa6c910a7b88e27b800a6bbf0b8cb0eb97b38aefae6be5af396f90f0390058061b627800a9d6b772734159f6bfa37d27a07006d173805413272a8150f2795102754141709e84fea5e27fa5abfb27a,
  0x1ac4acdbe596f90f0398097f100878e00097a20a10e0060043238087f714305944e2c655317900034b24713e039316807a811d02791bf9b8963275414b67b66a2ba2e9f39b98fc8fa8b48b3ba3ba2a68143a83a822a2b50906a6413d803173805,
  0x1557179a66bfb174a847f303c001a7583082e845b8e8be0a003814280a9e855517155614200583945a2e194932380831680713d803a64173805bf1a6791dba897eba6a124b40f188f9c68c000580688e8a491027b800a6ca80a6ba7bbf0bedb9e,
  0x171e7c3938a6bb7c0a57d5b7b1ad80ca5ea441b1a49a48a20bdaa89b74a40a887fd8cd95e27a8051727e913e7fb247809bf1ba091dba8b9f5b8a87a7a38f4cc128a86a8582ea84a7ba6ca6bba4befb97b38aa0acdb80b9d80c55516ea09556173,
  0x1bc6ba9447a69a8ea8da42a73b85b54b5da8ca8ba1eb55bf213f0a103981052e27aa7d52d273415b77a5ebfa24713f07003917380f7db3431f08f69985b39968e57c3b7c0a57d5b7b90c9d3a88be8b79855a419653b2b11b74a40a8a3e81aa7c7,
  0x1a42a73a72b54a25a24a8ca8b9a8bf20a113f81200aa4d27b1b79bb9d68ad9d2beba6aa8827fa8fa199ebb879c407017581100aa4d27b1b79bb9d68ad9d2beba6a9e517380f91d9199123496a35511728df832b73b4aac6b7217151b16f51a918,
  0x11727ee8eab64b6313f8129a2b0aba98a49ed90c007a8ea8da42baba60a92a91a71a24a59a47a46a8ba1eb55be19628131b79d627a8058ad9d2481a90a0d81191d9199123492b8ac781017151b16f51a8258f6baab729189a0ba9447a69a8ea8d,
  0x18469d1839a9b8cf9fa9489475931db967aeca9a83fae3bcc10d3f79549cf2107bb009a3019d31f1ca3201d29b8aeb8dc355768348a3ea5da2930eb7f5851b7a56a4d9bb91cbe3a8017509f48209e918a2e9b98fa8f995d85182a832b438f6bac,
  0x19a8b9ba962e882e9dea8583287b9dcbadb978c7628a6da950f03497688ce9d99a58515c5a943249a49a382a9f78e28f6832bac481a907ee8ea998b6313f81206d8139a28e9b0aba99ed9d3a88be8864bea3bca46a8ba1eb55b9ba930092413ff,
  0x1bb1bad498a97a73b85b54b5db9ca7fa47a7ea98a01bf227a8181b7a56beb2791bf963b999d6174a0909416f093a96bd191eba7af1bafbaea88498a97a73b85b549ebb9ca6eb11bf2bb080527b1b79d69f6bd1ba796cbafbaea88bf0be2b383b0,
  0x195fba5bb1bad9d3a88498a97a73a72b54b5db9ca7fa47a7ea98a01be11718191bf27800a9632771d0275414b669b8b67a2b9f3a2e8fc9b98fa8b48b3ba3ba213a9048032467fba85a64a84a80991bb0a96bf193b8ce91ea67ba893a95f939ba5,
  0x1a85a64a84a80991bb0a968cfba0960b9fbafbada5e8658a7b97b4faef3abbf281b1fd8b58b45801a68b33107bbba33201d2ba29b813a904511b67a3192f95330f7fc55b7fe27a8183168072467fba85a64a84a80991bb0a96bf193bba0ba893a,
  0x18f14f513d4fe16ea0981927a8182467fb
]

def certLeftp6 : ℕ := 0xbf5becbe6bbdbdcbcabcebc5bc3bb2b94abcb8db0ea9fae1b94b93b8eb8eb8db8ab87b86b80b7eb79b78b74b3fb5fb22b26b06b56a9fac3b4cab8ab2af8b43afeb39b35ab9b2fb2aabeac2af9ac3af7af9b0ab09b08b00affac8ad6acfaceac2ab1ac1ac1ab8aabab2aa8aa7aa5aa2a9da6c817a95a93a8a8eba5b91ca8a9609ef938938a5e2a90402c6a6797e9651ada6fa6d84b09f8a7a448e3a5f9e4a6196f92691ca5ea4489d8658c5a3f7de9eba409e1a5a9178f986586aa431a69f8a2e448453854a4489fa4ea2f9b9a458d48d18a7a3b9bb8303e8a399eaa0e8ce9980af09d8a49989669e69f78ea8e99ed9028e38ef07e9659a19e9a1ea01a197a67a592179c86a8d48ea8d12298eb8a790c9f4a009eb87c9f68e39e29b99a28f98a79db8c67678d08c79e48e39df9dd8778c383087287b8c786685d8a58550098389cd8f898a9669179a19658c689091b8fa9669179a19a09c09bb9b49188f88a69b09a88c08c58a79999989a29a089d99d98a8558648a499093b8ef91998c86597d98197f95e8688a78688a98c38a889496d96c8c89148c394e9408dd8ab84a83495f8c48a68a29558df8458308a98aa8bc91e93992e8fc8e58ae91489d8a789f90e90591d8fa8f98c68a786a89d8bf8f28ec8e98e486a8e38c48548268a28d78d28cf8cd8c88c58c38688a98ab8668278268c08b98b28ac8aa8a88648a68a489a88788588387f87387185386986485b8598458368408213ad17981681538981424914517206f31547b3bb3b080e3ab80d09e2e880a80b03d3432777ff3be3b22794477fa0a53af24509f7f77f63ab2b217b03b0a33c83b20007f07ef0960070050fb17b1777e941a41941878727d7dc5b91ac27f17b3be5933e500a37b3791a33775c34134174161c85b75b54b17bb0a33bc3bb27d7d77d61793d90007d24b40a403d7cb3e33e23ca0387c47be36821d3127b730f7b11a10a11450067b137d7ad7ac78703b7531a870c7753bb3b23af1af1b162806f78727d0a41731712f53483621ae09e3b37a21755ba4b778e17179335478e3be3bb3af3ad3ab6282b27bb17b7871773830020b90b009500608b0810a817827d38878577f42675327d77616f0067740060001787737722e829d1280cf4733e741537a23332930e14376a26d3090051722b94c334671f4c14b540000051c75c25337d3787361b11cc1dd1a81d430431f3322fb32910f11a1050e40d90ce3e81770a17574b427114173a3b03ab4475c735f21230935434b3437525b84b51a61ab1030e01f25b30a00a309f0af1b909609530a11810d0ec0070d43ed01127d1a40f910f0070f60f50ed0ec3631ac10727531574c2c03422a475374b5c637744700031521030935b75371f00005628b36f34574231706d16537e37535a2f23461ad14206d17773e0b227d14818116c00800473a7392f10bb03973718e23e33248e0a27353231512750040b232d31232423337636400372b00820a00572a20d71e7282537233f43ef3ee00814113e26800008f0a00aa09730331e06c21d21222920836835f3703551b935a3ac0fb0f02c13e31ad13d26c3c714825227d26125825172113d72075300002f1060860bb2fa23e1fd34c3420032f507c3551770a413b38b3831dd11c0391070e60db4b34b10a009f19f3b20022f471a6ec03937a1111d406b7181711706a32a12a447030e0d024911c1110f04c24c04b409e0a13c43a439e3993941f23dc3ca3ea1ad0a47166bf71501d7130e61b12fb34a0db1ad06d71100a42000233e41e41c41f41d3e03df3cc3cb2ee3e400941300000070e00351700000670c10d70b21170a07107d2f27052bc17309800402801101706a06d15c15b15a1592a20e70dc1ae36003803738f36235834f3463b11ad0cc0cb0ca0c929d70201e26e0052963bf3b83c64263e13d73d64740d112a0f378610b70007b07a0790786ff27b0073dd3d806b3770010003576ed1681602ce2b32aa6ec00518a3d12d42dd02f02c02b2821872d86b035206406a2b82d32dc3556e20096bf1416bb13f6b405f2cd13e6b00012b83d23d00507520400510502a934414220f69e
def certRightp6 : ℕ := 0xad69fc27fbd8bdfbbd874bb9b02006b74aae9e2b82b8da9fb95a63ae1b0ea35ab8b88b80ac2a4fa9fb74b55b24b60b3fb22ab8a1fab4b4fb4db0fb49b099f889d8ad001ad6b30ac29d0b20b1f86aac2ab8b0bb0637cb0198e20aaa091c918acd8a5aca89dab9ab4ab341347aaa6aa3a9ea95480938a6ca938d4a738d48f89ef91d96c97e9e23444485528ce95fa4496fa70a0084a48389d845a449eba65a62a3fa0a8f6a35826a5e854914a431aba60a5fa3fa5b9669a289da448c3311a4ea4d1af2b089d8a7a50a4fa2e9bba008f6998a38a36a2f8c31aba3a9db9e98cf8fa48d4839798e98d18269f891b8faa28a2c9658fb3429e9998a0e9a9a02a1a3141ad92054b9658328eb8e95c291c9ed9e69f2a019fc0389f786a8689bc9179a18a59e68693148ac9651778c79e09de87b8c782e87387187786881c8a68c32409cf9989a08fa9189a28f98f78e38c391c98a9989189a28f99c19bc9b59989a18261ae9a98a58e386499a98a9669a186899e9998908668a69918fb91d8dd98d8661b098298097e8558668c38a88c58aa89693d93909e8698c686890093b8aa8498299608c68a78a492684b8a78c08ab8a88bf93b93a89e9210a08af8e38ab8c041392892691e91b9179148e18f68a98308f30368ea8d48c78698c58668a78bc8d80088d08ce8c98c68c48c18aa8a889d8a78458a486e2b38ad8ab8a985485d8a589b88888688407187487206c86a86585c85a8278438418223ac7731730a52330a13e03d20953d826d80d7d73b21ac39e31535b3600381436bf2a400a1413c43b800a6b41750033ac0091ad44f0373c47dc70e3d17d73453c47d606b0a148177f13a34a7dc7d213f2772752733d87d717935f34270e3d87d738371f27a2292081fd0d41f27d227727527937035534c3dd3d93bf3b87d67536287be7bb7d227d0f01ad00147b24714371e2a100647b4b65bb37f2112531722731ad3e017006d2121793483e13e03d01ac00806b3453b23a43947053dd3d73d634817807b07a47a0000a51b03630001a500621d3683230063536e20043453bf3b239e3993943c670e3e13d73e74c226848f48d48117217116f17527d3155d03774470703e00001a900627d0a517477217a49817703903736134203d7530114c05c53895846bb0a400706b13c2475503830a53ca11810d23f3e713d20b30e38637a03934735335634535458358f5925815904c14c331f31331130f71f1ac14209f36331751f3233ac3a43943834b45b937d4b34b15b309f21235f0ec0071a91a537734b3430033451713481751735844c34c14b51a61a37874142b31a83163201aa1a51a31a91a74b61ae00441a31720b44d0a13423e41ad23e71a3e46bb00013e4805b87163ea3e413d3234bf0a306d5860a13114c24c04b457f00020a1770a400034548d00552631f31320c10800310d47b48f06d34755f5c738b0000a435600020f51e10632048e48248c3885c45ba09e35320e21000810900800010b00900310d10910720a20d21151c00231331631f31447f48b30e37e37c38737b5ba5b85c35b758509f3b24b74b534b71f24720f51c71f21100752741741530f00500503d3d13ea42701131132247d38a3795b54af0a007147b0001ad14200523e5c65934c300135334734536f35434b0033433bb06a06f00924603c5c44c15910a135424524355054b03d07170c34339435635434838837e37535a0033c83b03af3ad3ab5b20a300775300017737703c14310b4194b25823785b54b027d09f34527c27b06c07127727327927578775321310f06b71f07c25370b0042b200070b70a00830f00441300851700247a06d1af34855048010a10d1071092ee00224524324123f54a37a3784741282e80014cd4b54b24b04ae3b30071a91a71a51a33431ab10d4180000033be3bc6281797bb17b06f07137639537d00000443017517317116f47b00a1ae1b127f0023940366ec75224624123f55b54f54d03914023f14555c55e10710b10942432055c13e35513d13b44c45845a35703724614300544700546414145714203903803724903b44d00013b14113f449346144008534

def expandp6 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2076 then sym :: acc else
      let shift := 12 * (sym - 2076)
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

def fp5 (x : Fin 5 → Bool) : Bool := (4294770560 : ℕ).testBit (tableIndex x)

def permp5 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp5 (x : Fin 5 → Bool) : Bool := fp5 (x ∘ permp5)

theorem depp5 : ∃ x : Fin 5 → Bool,
    permutedp5 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp5 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp5_true : (fun y : Fin 4 → Bool => permutedp5 (Fin.snoc y true)) = fp6 := by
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
      permutedp5 (Fin.snoc y true) ≠ permutedp5 (Fin.snoc y' true) :=
    ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp5 true 4
    depp5 nonconstant rotated
  rw [eqp5_true] at reduced
  have := lowerp6 4 reduced
  omega

def fp2 (x : Fin 6 → Bool) : Bool := (18373840890516774912 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 8, by decide +kernel⟩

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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp2 s depp2 nonconstant rotated
  cases b
  · rw [eqp2_false] at reduced
    have := lowerp3 k reduced
    omega
  · rw [eqp2_true] at reduced
    have := lowerp5 k reduced
    omega

def fp9 (x : Fin 4 → Bool) : Bool := (61120 : ℕ).testBit (tableIndex x)

def rowsp9 : List ℕ := [0, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp9 : ∀ r ∈ rowsp9, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp9] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap9 : List (List ℕ) := enc2 4 3 (rowFun 4 fp9) rowsp9

def packedp9 : List ℕ := [
  0x10620012d5f108d7c2f7dee6aa0c4002995180e01b5ed0ce412f6065ce00013c906bd003068003bce33d5cb222c03355c0004b593804bf35587f80420155b792f19fc3f47e0fb06cbc435ef09971ac6546a9931a8000cd5e0,
  0x13c77b802993bd0025f9df14e62930660b26c017056092661f49887325e1c89a8a2c1181f0360571a7d5cfa22bc581036a30c079cb38e54bf394f29651ca11b201bf6c9c019d2bf706a4100210706e40c1a1010663fc190fd,
  0x100e71d479c952072d489cd5257e70983ac2456b2c19c4b41b53c8ad012b28004097d4e91c386d00c4ddfc00420aa3c80a881fea18e3007c20714775f0bdb0a0dee0f8b4824e690f396434e490cc1d0ecf12672eb7bf06837,
  0x126ce91ff5ec0cb9c1b99e3cb46870a6125181bc1dacb5562bf0b9377f18583661545a4d4559331544c45492f150e95fbe03cb37f32a653ca102601bf67d59380346c7fa0dc835ec068404198ff0643f418800209851471c4,
  0x10e6e7d1160571a7d4002d6c3c4e89c13625c1a600884c3b96cfab8c0e400165ac4c3986d559fc7e47ed551f95527dd545e30d986857e19400b1c363f23faaacfdaaa3f2aa4fbaa8c2e4d4559331544c45492f1517eef1c6d,
  0x12110d4ed9cc5ed968e2e220015e95229f4e641067e211ff010100d000633d5cb3530b79c66ab80009b72700980623c990052622389a887c418772dc01c3786836a30748ffb3961fce3952f1c6d26d0085113400a4cc3e931,
  0x1c217b714df051a6870a5ef000a7d4ce5cc420da03e2a09f842f6e29be0a34d0e5f80a3fe0265e3fb974b732c02b8500057a590a914fa994e789712067c4201467c0607e3f2f605e202105b69da6be6d8002a452d9701bc05,
  0x180784801975c67008693f71877a2f0a661118331926c12383efc661cc1875d2228c5d8822d2050018b56ead6c5987955a0132d8ac9b8678121788162a0badb4ed0fd070d6cd683680e0015229f532a4b126211fd0231504f,
  0x1bdf8e2fcdf7c61849339757ee30ce3a8638aa171b800c5ab4d4ca924026649b8d019c1a41d0031ff02b0c1c5c7188b1b8fe811988fa38c0ee980b2b2801f8d467c0654a53a33a211960619717973c29139193c683453f009,
  0x1c7919d11c553ed81f034593ff99204936804aab1d3fd804349fb8c3ce4b4927e1fce2fac5a5e0c117eafce53bc39cf0d66332d8ac3640b134e690da6f30d18ca2337044a84e7e3919abb2188fe39001ce68f23963c6141bd,
  0x174a8c30b06c81778700e67bf799b30e2fce98f9449c800e71d44100009840e68f23963c4e28eebdb7c2141bdcbf0147fc0ac1f169048cf053839339756766472c1931a29f9398a4012fcdcfa22c257baf8aa529d8f705e09,
  0x126e01b202127322453697ecb05bd32880c0a002303fc7eab456413701001834c0f5718d6f3800329794680ce013036f6065ce0dccf1e5a343853056125181bd002c7076b2f0b93558a4cd621315864bd6167726efe1f58b4,
  0x1bf394f0a5df4cf5ed38e13812ff9fe3f55bab4d68e4157d89711e1c0100181b4123d17a01d407c198671960f7488a32162e8b48172d9fecba5bc004097eab7568e41c4b9730e03806c01608bf874a8c30b000812fa96eabe,
  0x154a53b2f1ff8ce88c006464039701b869826a28e2007396a37228fd5c07347c9c91ee71c7b10109f0b8e30ccc8804d9696d19e9eb21e3e326314ca8cbc537bef7632c129944046081f81b02e6441ae6448a6d2fd96208e30,
  0x1202104e48e96be6da139b7cbc7f72e96f66860b19e34bd000cbf60cc329b048ba445190b1065b8260da093ff199902fede0bf59ab39e437fa31dfa0bdc9177d338cf4f400316add5acb4d68e41c8e65c9be230d40220a405,
  0x1c76810349ecc1ce18372672f8968b032e034c8c058ce81a0220a2d249f8230d602c8195f3b667c87922fd673c7d9d31193782aa34e5007c8a734729c71c2714700fd07108cd735b35b988fa38c0ee980b2b2801d8e46681e,
  0x1c3786b0206d82f80f3b93782b9cb38e49ca994f0a6741fc4120c1a1cbe78d4606fc1480163e16c7e0ed65ddf4dd85ed6a6126ab1499ac4262b0c97ac2000dcdaa2dd57c7f0fd1f83ec4e89b0380db05c32e45ce000312649,
  0x15864bd6103a7f79dc9bc100d906b00dfcca994204bea00d929143a51589e5fa3733d04da01619c8596e0ce08c3586f2ce6dcd99af3303a7f79408286c8346a304df1c0d82c9b401c0e0016b61ec8e4e89c12e0761a60cc01,
  0x121a724861c750d8321d9e2bde0ee0c9c550ae9116e0ac71988fb604bf37df1be03c26dcd6ead6c3d91c9d13826e4b87fe1c8d907600e04c3778836c17c079cb38e52ca39531fde36e6d501c64b00a4e56593558a4cd62131,
  0x1cdd7932a64abbe9bb29de0b5a9b739e437fa31dfa0bdc906553c9934f0002bd26032e33e0f80b6445806740d01103e3093b53e716f7e38cc47db05e07000ff1fab666b6b470f647c564dc690d0c4201834c1e21e730039cb,
  0x154e7e5521fb54a7f5531f754790325e6ec95923005fbc7d96737e6cccf79333661cc19d21027a0125f19701a4cc2230ee5b83d8cd5563a83b9330d9ff54f788fcaa43f6a94feaa63eea8f20602c458df25e57c3f9c47f418,
  0x11a29ef2064bcdd929f58b1cb387f33e66cc39833199384203c6664401cca4b2e3401303467c1f0065f93087771a7d22a1215246b72d1c5c649b048e2ec4196e0f6335558ea0ee1bbc588b1b8fe83190dfe8c77e82f7261ff,
  0x18466b9ad9adbf184d4b2924c24101d0378467fb32204c1c99cbe65d2e4cb80cb2d0298d6f3dfebf577d33800596af8c91371a43406761c01308906e5b3d8e6448b860dc9b4c2a5a2c00213ab3403ac8c04e3919e9e066a76,
  0x1cbc7f71ee4d8aa7d13216ec66e303ba602cd8d001974c338cb07a6611190b1745a40b87724e53c26fc59732d5bb8b30f62520802003067848a34e5007c8a72474901082734729c71c2714700ff0723f41c5f984e6ddaf9b6,
  0x10eee34fae64848cbc0c32c026ca00763919a9df261f75467e5521fb54a7f5531ff54e02611640c979bb25601cdf9b068a7c19e9e5f80b77d62caf0602bf97e8ca42032708739e53bc96b536de3af5094276291fd01f2fc23,
  0x14b457e5ea3300c96d461a797e8d2bd26d0709855f1efb589b835267bbd09a60a449729025ba3b96a8da59a350010a1fa37383994ed6a74c999df0a27833c7fd391374e2415378064b75ea12de4bc7098000032c8014b3261,
  0x28ca5d231
]

def certLeftp9 : ℕ := 0xceb95b34665cc195f2ae4fbff852ffdfdbf77e2fa63fbc17e315e3bc5b8db18e2fc5189f13623c2b86300e11c017fafe5fabef7d6f9df2bd37944000883906e0b0b3402b20020cb4fa8a5644108050309092a0cf1b0019ad073154018003d04ed3025f4bc83abd2cb324404e28378b29909b9041fc1381c20d492b110206a800ffcab03500a7c034bfcb58fec02849264220000ac0dc55c8c2b63d87b4ff0024527bd2c2554868f91ca344d6969332654c854ca91512a16b1fb1bc0026a1fa9030c818c313f456e6506926cbbcfc8033eb
def certRightp9 : ℕ := 0xbed87f34de3c6380b2b5ebc3f927005febf97e6fadf3bf97eb16868bc6a4efbe30068a5dc81060cc0db01002c037fefedfbbf17dafa000bd5799c820026c415b93eb57cb58810031a31b16586d8da65949a97004558650376b448466004076a78cd8d300f182d62d1328011b300125420100906208d9c1d3985a0b21c906c25e4e555001270e180135500041400103530e4c012784b6aad46a0070f13dc88680ce1ad6e2d7594b2562abf2772f8e79070727f4fd9f93ef779aab600680ec7e8042023fc7eb72196658c92030004e4cc408

def expandp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp9 >>> shift) &&& 2047
      let b := (certRightp9 >>> shift) &&& 2047
      expandp9 steps a (expandp9 steps b acc)

def unpackp9 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp9 4 (w &&& 2047) (unpackp9 steps (w >>> 11) acc)

def certTokensp9 : List ℕ :=
  List.foldr (unpackp9 64) [] packedp9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp9 : ¬ FormulaSat formulap9 :=
  check_sound formulap9 ((List.range formulap9.length).map Nat.succ) certTokensp9 (by decide +kernel)

theorem lowerp9 : ∀ s, HasCircuitSize 4 fp9 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp9 rowsp9 rowBoundp9 unsatp9

def fp10 (x : Fin 4 → Bool) : Bool := (61128 : ℕ).testBit (tableIndex x)

def rowsp10 : List ℕ := [0, 2, 3, 5, 6, 9, 10, 12, 15]

theorem rowBoundp10 : ∀ r ∈ rowsp10, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp10] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap10 : List (List ℕ) := enc2 4 3 (rowFun 4 fp10) rowsp10

def packedp10 : List ℕ := [
  0x10b040c2a8fd0a40009b06d6c311c068d2bc80306780b19a0286580900178c39de22061c4808701fe1bc7e86e0009e48337288202101ab63febd900af7001778fe1fa3f07d8365e11e3780cb8f032a3bcc98ee00066a04435,
  0x15b27256d5efbc440c1c8fd06cd50ea5e6be2002d628d2003f81d03589001ef81c55b071d6c9c95b57bef11010703fc1bb543a80d0008373f6a645028c0f60ed8a938ccae4d28deabd37a2f3cbe54977d5c5e607379556107,
  0x139801ce59193924447e84438e408e29016ce81217a058527f1ad9e98467aafb835890a7c54a99140a4c4703b62ae652d3934a2a303db8d47f7ab222c4c86a92efab839f7cef95e557a000800fe0da4e624807be07156c1c7,
  0x13132f53c00654aa30ed4bf4f35e95b838556af915dac5701a958dde56a4eb32cb350930541cb94ff2dd3f4b54f40009c13670f12e249010a83fc29b6188e4e332deabd179e5f2a4bbeae00028d26c1b6d644a0b97e082adc,
  0x1c0219d1c45528d7f3005ffbd17e6ff5fd0041a53386746ee785bb8d11591f236454007f83613589a9da5da7797a9e12d189518768032a5070aaebd2b7b58ae2ef2a4966a1260a839729fe5ba7e96a9e8005f94ef2e93b25a,
  0x1c1380433c5026b13436a2c70f12cffabc402af89cabd26eaeebd2b7bcf923002c3c119170380526228c97899266225cc252724927035e7c91913236452704d89a0678a05d3026010ce8e22a947c8f7fef45f9bfd80ca7e02,
  0x14e49912f19ac220eaf11030724041c0ff06e3f41b107c218392d60f00f7c2f7de21fa12c7f83e38e3ec8186a2021a4e490a38a421af9f26b2782109e16da85a139f3bee73ef9df2bcb839522965200d01d45200b92705e0a,
  0x1bc18472c62ecaf8af15629cad95712623ca988733e04ccd7f701e01bcd81f26e4759586b0ce18cc2718e2196329854c9455007928c900632e35dfa9a2c2432c0c195198334079991d95ed53b2d342fbcc832731f00ce3000,
  0x10038c7180373c18472c62ec2595f14e56cab89311e54c4399f335fdc07805b385a6b00fb1be64cb580161e61c2a3fe2b10384479ce463622672c89635cb316927454478e4c4eb8d11699cd426132d8c9fb8dd7e234f18e30,
  0x1cab89311e54c4399f02666bfb80c7fc56c037c703e4dc8eb2b0d619c31984cb6153291615fe38c2592866ac00015e8041938ae00f250cd58032d5f9928aa71d681c559e65c709951c0ff0d8a6c14ce612bc612caa7d00834,
  0x17dc332f3607bf7913002c3cc28049b8fe0d26562c84620001082ad938d1547e85238a43c818476c07e31ab5a3cd9662d24e8a88f1c989d71a22d339a84c2659fb8dd7e234f195e0c6064e2be31c2396317657c578ab14e56,
  0x1bfb7c73265a5938670c661c2b168039cb22471487e35c691692739313a99cd39cd2347248c1c722f0b9016398c095d9781d73229b196384da6c7180cd5838c402990cb195468ac619eb0f09657c578ab14e5ccc5891fe8e0,
  0x14030b90163219800c6581865a683186338a88f31cc604aefd06be0f71a22dcc8a64c2659369b119eb1318e2f1a2b1dfe8e17e2348cb458c23894cac59c538bb2f628cbb89311621c558af16623bc399f026661ff15b00e03,
  0x138801ce3ad9392b6af7df0bcd6b70703a20b1702adf81fa14882adc39801ce591238a43c8085b1fe168e491838e45db01f8c6ad9900c2e40473ef9e10c1ca7d4ca930740d62d847bf03f5951050ba7348d35a3cc4042db66,
  0x1c7465561800af4984040cf8c20d06800319e0cc66832196c05a09d30009e4c90d2c7604d9499dc7192866ac001115f09000af49871d0d232c018c9c57af6a9df8196332375fb1a80126759419500099d3099a32800e2ead8,
  0x120b1701ac5b07689067c616e51071de2ecbd8e955180c739653c0c1c4898045c6c4dce9136c604a7169253924931511c606be38df03e3ebf7912ffe3d97d7e90099426e19ccb462334fc469e5f32b780cbac46520571762d,
  0x14a581b1f2d25337daffcbebf48049b86732918c355f82021a5b6a161facab150ff07c7347fb593c1084f0e2c8a68c1c50834bc63e33a6664c03dcf0b919800c6581d4e4719971accbf17468ac88043b1fb8dd4cc276f05f7,
  0x14a6e612945a494e4924c5447181b01dfd0cd16af35f1c6f9931f644c017ff1ede8bf37fa32027c7033411b3637ccd0da8d158effc7365f362ff4708cf8c29b857b9a4b665a3163bcbd8e9360a64f030712260116e9136b98,
  0x1342e2841df76580612f19020b1701ac5bc7197cd883b448345630cf58633560bfd1c0fb8663728838ef1d2aa3018e72c9948c7979360a64f03053008bc478932a1f92c04c4519f72ac4bc4c9351144cc44c6c4dce9136c60,
  0x14b41e49b46571a8fdd2a75bd41b23263e58990f25c670f6a3625138ccb7a836464cc8aff229368cab5efc1ca00e404268fd096724851c5210d7cf94273e63fc1f1cd1fe71c7de2b6b2782109e18b290b1639012b14d18264,
  0x139f0221ae403378fccd8033078913c8c2012c513088c
]

def certLeftp10 : ℕ := 0xcc798b30648ca393b25e41c798b713602bcf7db19e2fc5989f12de1c1b87f0f60ac1386f02df4c2d84f065fcbf77d6fd5e9be97b6f580000ea893e8038c117cb280355c734fc95c295148001db314aa9541422a85e09c8b912a20c3d2bb6000145b94d27899d19229450b25622c3646000332c5584aa62a5ad8a6000490900fe90d18abf8a28dd58a6889e910012885041b22722b53e00226004002a4d5fcbe20e0e557adc5b61e03b8760ea8b146a7956aac2d68d188c0121e006
def certRightp10 : ℕ := 0xca794002e5bca593f2664200984b13e04c0f7ef1a60fc5b8a313622c4183305e02c3b872f3e08c2f85306e05bf8b12fa5f6beb7baf6004554b716180001264d4f0ca07201e142985240d00103b01266c03a9152ea9546a734ca97d2dd7b4004d89a9f73f2e7e29c4f70ea3544282899118360d119e34c02aaf6ab1449992f262e45c5a7db5ae32efc673fb164342c9588000fd86b5af1325f10206cb4141279560abc839cd3964d49993125ee19652bf27673d570036464109c998

def expandp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 1504 then sym :: acc else
      let shift := 11 * (sym - 1504)
      let a := (certLeftp10 >>> shift) &&& 2047
      let b := (certRightp10 >>> shift) &&& 2047
      expandp10 steps a (expandp10 steps b acc)

def unpackp10 : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, w, acc =>
    if w = 1 then acc
    else expandp10 4 (w &&& 2047) (unpackp10 steps (w >>> 11) acc)

def certTokensp10 : List ℕ :=
  List.foldr (unpackp10 64) [] packedp10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsatp10 : ¬ FormulaSat formulap10 :=
  check_sound formulap10 ((List.range formulap10.length).map Nat.succ) certTokensp10 (by decide +kernel)

theorem lowerp10 : ∀ s, HasCircuitSize 4 fp10 s → 4 ≤ s :=
  size_of_unsat2 4 3 fp10 rowsp10 rowBoundp10 unsatp10

def fp8 (x : Fin 5 → Bool) : Bool := (4244435072 : ℕ).testBit (tableIndex x)

def permp8 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp8 (x : Fin 5 → Bool) : Bool := fp8 (x ∘ permp8)

theorem depp8 : ∃ x : Fin 5 → Bool,
    permutedp8 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp8 x :=
  ⟨wordInput 3, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_false : (fun y : Fin 4 → Bool => permutedp8 (Fin.snoc y false)) = fp9 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp8_true : (fun y : Fin 4 → Bool => permutedp8 (Fin.snoc y true)) = fp10 := by
  funext y
  revert y
  decide +kernel

theorem lowerp8 (s : ℕ) (h : HasCircuitSize 5 fp8 s) : 6 ≤ s := by
  have rotated : HasCircuitSize 5 permutedp8 s :=
    Rename.relabel_size permp8 fp8 s h
  have nonconstant : ∀ b : Bool, ∃ y y' : Fin 4 → Bool,
      permutedp8 (Fin.snoc y b) ≠ permutedp8 (Fin.snoc y' b) := by
    intro b
    cases b
    · exact ⟨wordInput 6, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 3, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 4 permutedp8 s depp8 nonconstant rotated
  cases b
  · rw [eqp8_false] at reduced
    have := lowerp9 k reduced
    omega
  · rw [eqp8_true] at reduced
    have := lowerp10 k reduced
    omega

def fp7 (x : Fin 6 → Bool) : Bool := (18445899584351543296 : ℕ).testBit (tableIndex x)

def permp7 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def permutedp7 (x : Fin 6 → Bool) : Bool := fp7 (x ∘ permp7)

theorem depp7 : ∃ x : Fin 6 → Bool,
    permutedp7 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp7 x :=
  ⟨wordInput 8, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_false : (fun y : Fin 5 → Bool => permutedp7 (Fin.snoc y false)) = fp8 := by
  funext y
  revert y
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp7_true : (fun y : Fin 5 → Bool => permutedp7 (Fin.snoc y true)) = fp5 := by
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
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 5 permutedp7 s depp7 nonconstant rotated
  cases b
  · rw [eqp7_false] at reduced
    have := lowerp8 k reduced
    omega
  · rw [eqp7_true] at reduced
    have := lowerp5 k reduced
    omega

def fp1 (x : Fin 7 → Bool) : Bool := (340277173435656277291969303980183388160 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 24, by decide +kernel⟩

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
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
    · exact ⟨wordInput 13, wordInput 0, by decide +kernel⟩
  obtain ⟨b, k, savings, reduced⟩ := gate_elim_two 6 permutedp1 s depp1 nonconstant rotated
  cases b
  · rw [eqp1_false] at reduced
    have := lowerp2 k reduced
    omega
  · rw [eqp1_true] at reduced
    have := lowerp7 k reduced
    omega

def witness : Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [7, 15]⟩], 16⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 10 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_107628__k10

theorem PEqualNP.Outside.V_meta_107628__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435656277291969303980183388160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435656277291969303980183388160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107628__k10.upper, PEqualNP.Outside.V_meta_107628__k10.lowerp1⟩
