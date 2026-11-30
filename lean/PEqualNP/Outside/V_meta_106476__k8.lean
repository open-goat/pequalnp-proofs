import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_106476__k8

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

def wordInput {n : ℕ} (mask : ℕ) (i : Fin n) : Bool := mask.testBit i.val

theorem widen {n k t : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasCircuitSize n f k) (hle : k ≤ t) : HasCircuitSize n f t := by
  obtain ⟨C, fan, size, computes⟩ := h
  exact ⟨C, fan, size.trans hle, computes⟩

def fp4 (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

def rowsp4 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem rowBoundp4 : ∀ r ∈ rowsp4, r < 2 ^ 4 := by
  intro r hr
  simp [rowsp4] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formulap4 : List (List ℕ) := enc2 4 4 (rowFun 4 fp4) rowsp4

def packedp4 : List ℕ := [
  0x100c00041382c82b82a8298280005295244c04bd8271ab6b98262a882544c04044703913a0050392aa1458242ac14340714140313f40013d3fe5501608233578228211f082081f4ae81e5b23aa1ad0a56ab155aad15621115720b15400021281c,
  0x184484382544703dc1782334230e83e41517283d41383c83883b83a8393d827e00a27941b27541927341827741a83883707083646583517507bc1683100037627c17a17683025100482f24c41382c51682782e00f82d10f01010b00e10900d107,
  0x185f85e85d35485c85b85a85944d6d02cc55c181c1831c8568551695552b185445805c45004700055952952485324824023e03782713b6cf85285103bab24462a400082284784e00684dab100084a8494886cc04113c84804000084784684540b,
  0x131b17331916c8805552b185787f87e86f82a87d86c86b87c87bc1ac19aba71f3e385d44c3518792471428780376d187701dab9874873ab331b17331516531c856855170557872ab86cf87086fab7854ab686b86a869c1a86503b2d0864c19860,
  0x131b2ae8ad1788ac1766d40098ab8aa8a987d87b85487a2476d18690368a86d244d6d0ac88a78a6ac7ac68a18a0ac5ac4ac3899c1cac0abfabe86babdc1babbc1985d88c88b88a6c988988888788600044c8531448856d2004884883882874881,
  0x101cacd8af8ae38237c8b935031d30e2ae8ad8ac0051096d61d48c48c38b38c28c106d2faacc8bf8beacbaca83838b37c8b98b81776d50068b78b68b58b48b317151b16f51a83027d1c258c1c1ac906d30d88f8b18688b08af8ae38237635031d,
  0x151b16f51a83027d1d45921d306d3048c75881af8b01776d532228652a14d3182618c541c0164180111068ca6d682eac989188f85786b10d4b6c1ac1d82a85d8ae3828c98b93502ae8ad8ac8c800831d6d76d48c78b01776d588f8c68c586841e,
  0x1ab58aa8a98d98abad1c1d85d8d08d88ac8d70388d66da6cc17507b8d58310708d46d88c7ac98d388f58d1c08688b08af8d28d131c8d08cf1766d90068ce8b78cb16f08a8cd4883178cc00058cad017a83b06d6d80068cb8b74853028b58b3171,
  0x134b8f68f53512c93482ad00045544c3b93b01ad8f48f31c28f28c38f18c28c18f08bf8efacbaca1766d931d6d710b4ad8ee8edada8ea8e98e8ad9ad88e409f375ad7c1e3512c28e182ead4ad3ad2abf5591788daabeacc24400986586babd88e,
  0x19066de6da90583e86934329dae39038f8ae21c08f28e48f382e8e3898ac1891ad4ad3ad2abf86bae1ab5ae0901adf44703b864c1f88d85d48831c2ae278add8d8adc06d6dd3538fd8fc3803040a13548fb8fa0003b4adb8f406d8f80038f70a1,
  0x1904ac7ac5aeb6df55c181903aeaad6917893ae9ae888aae785d48d45a45144c3219159148d706b8592476e091331d9129114c09102ce90f90e90d90c00055d48d45aae6adb06b90b09f6df33e90a909ae5343ae42f500049947a3c93aa2b30a4,
  0x12ae8d813f8d79206e236e91f8fc38831d0a135491191e8fa3542ce91d55c17f0386da24491c6e014306145905e91bc18af18b58ab8e48f38e3af0ac18e0c218dbabf87089086babdab5c1f8aa8a9c2088daec91927d8d8177adc06b6e18266d1,
  0x1ac992783858cad027d17606a0706e30a031d17a4883175592c39263516d18a589faeb3752466da8e183e8da34329dae38f8af66e1ae29246de8e48f38bf8e3af5c1cac08e0c21af4af3af28bd8bac2286bae0ab5c2044703b88dc1f922aec921,
  0x1ab5c20c1fabb85d92b92a13f8d79326e66ddc234890a2835afaaf98ce8cb1750a892e88d92d8cd8cc92c85d3888c935031c92b92aadc06d6e507e929175463831af86e32791d18d383caf79268388ae8c98b935435034c82217627d6e48d46d8,
  0x1aff8b48c49178b583838f8ae27c17606b6e751b937afe1790a28b78b44889358d46e531d17a83027d6e45592c33516d12466daafd8e18daae383e8a6934ac7adaac68ea8e48a09338f3ac5ad9ac48e58e3aeac1cac0c21afcabfabeac986bae0,
  0x18cb94b94a9498cc8ed8ec9489479468fa94591d90f8f190e06b6e794490d8ee8e494390c9428f38e38fcb02c1cc21afcabf86f890ac986bae0ab5aed87fadf88d0a16e6864c1f00091994092aadc0706e842593f83593eb01afe93b93a8b7b00,
  0x184906c0706eb3128b307146395400038527806e06c1756eac2594c0a384dab1af86e88a78e49518e38fc923b078dfb06b05c24afaad10a16e685d92b92aadc27c6e9004884883882874881ab33191af95094f8f294e48994d94c09116f08ab03,
  0x19569061796ed0a3929af86eb1756ea93a58c1c306d6dc27c6e991d90f90e8a794490d8ee95194390c942ae56e68f31776e28e48e3c27ac18dcaefb05af4c26ae0ad1c2000092192b95588b13f6ec00693eafe9398b48b3ac992783838f38b27d,
  0x113e0376f08a82cd95f95eb0f44d6d0ac88a68a5ac68a089fac4899b0eac0892abeb0dc1babbc1985d35134c1ad95b9326ef6de8bf92217694c6ed84dab18d595ab0b38595995817a9579066ee07e8318a28ea89cad88f7b0c0a3000488b0b2b3,
  0x1969b0f7533cd86e88903d2ad24316923f16703b2ac5512aa887b135552b396885b31c2481448856f21fd37c2fb9675841a88f50003b0adb966b129653e27523d214200524885518524118b23f18ab11c289625622dd961aba00096035131c144,
  0x197823fc2a6f30376f0973b18971b17b12ae56ef9038f88f28f1923b02ac18f08c3893ae9b16af28c2c22c2988ab1531d0a185d96f96e13e8d796d4886f4005b1485f96a44c2ad03c8a86f296885b31c24814413e03a0361426f31798445582c6,
  0x135114497c03d6f86ef8a489e896892b1e88d85d3511ad95b9326f722997b9338f189b8d38f7b1d00048db1c385adb8f407006e3506f60038f797a8f6b073512c9abf03c40b890b1b844abd3426c745405ac1782331d30e9561436f540b979844,
  0x1af28c28fab159682b396e14295b10c0a498200534d6fb1fd96737c2f98f55841a80004813b0adb09f06b3496fa2b455516b84496998198097f45104a90f97ec2995f13f057b1482335134d31897d4546f985207413d07213b0714652ed000361,
  0x113b6fd005b1196186503b2ac86084500096084784603c3486fc009854243185247165ab786996286ab203496fa8be8c5acd98384588388287b8814546f931908f03d6f848530297390d8b38ecb1f06d6dc947af5ac18fbabf8c3c22c298bd8ba,
  0x18c6b27c2bb244816fab236f13486fcb18b17b02b0e8c38928bcacab22c22abc91b91a78798798634c3212b396e14295b10cb210051406fe91331d9129114c09102cd90f90e90d90caea892ae8ae745b06345805c8af48d32191591410b09f984,
  0x1b2b9114c09102cd90f95f45898e98d6fe34d6fb03d6f8973971ae56f73506f61436f591bc18af14886f4b2aaf089187086f8c3abfb298bcacab22c22c1bc1fb15aec92195895b98c9206ff21338230b94858a1bab2890f98b98a452ab86fd989,
  0x18382b38499920a170253917283d53816f5371790a227d1c23516f789b8b591709f7008938b38e4890ac988ab1585d34c95884914195b98c99170100692793eafe27c6e79398b4b2eb2db02b2c890ac98383852b317699006c09f70092531d98f,
  0x127210e99900817370553917283d5381790ac92e27d1cc92c59131f3899989979102cd90f95f8a7951af08fcabf0a1702b32b3195e95d8239588491410a498506d70300a9319969958359948cbb30af994b8ccb2f8edada8e8ad9897ac1b04b00,
  0x1941897ac191709f700893b2c8e486cae8ac988aae785d95884997c8d7985991707005b11961b2084599f84784690b99e00488210b01d884881874ab33191af95094f93f2754168c086f88f86b994c1a99d58930293ac1db3399a52438238027c,
  0x1088b30c2c8f5348706b18b17ae57029a706c707941b36ac1abfabcb32ae785d2b39a69a595b98c8d670906345a2d3ae345004700035734c90b9a49a37051790bdb3593caffb349a099e14170127d1c28ed8a48ec8a33516f78e889e8e789d89b,
  0x184388eb41b4044703c82334330e03c14170d91838797a9afb3f9aeabf03c40b890844abdb1b3426c7978c17b3e9569ad852074b144652ed96a9738a7971951b3d1ad14497c03d09f70a00198bb3c98ab3b9a4ac7b3ab39b38380303b3317294c,
  0x194f27a9b26f18f292d8f18eb8f09679548f517470934870603d70ab189adb17b2ab02c1c89186f892b29ab5b42abc1776ff88ac1d78798798692195895b9b196d1407119526ee83195ab0b38537695995817a0a490670f2a254b15d90f8449b0,
  0x17138a82cd95f45898e98d7118a69b6b498f1c2d70903d70a8a79ad951b2aaf0891892b29ab5b42abc88ac1db151776ff85d96f9b48d79b307071200198bb3c98ab3bb46b45b44b4330d3803048b15881af8c6318261b2741c018c2bab33151a6,
  0x1c2d7091776ff07170f84e934ac68ea933ac45b39b891871313f6ec9ad82e89186bab48e48e3923af0ad58e0aefb4caf4c26ab5b4bb4aade00032d92b95588b524714c256ee070712b2ab07891abfb29b32ab5c1f91671f9b792195895b88b09f,
  0x11079bf82735a71a3f2aad3f38678af9bc0089be49113c84848924291c165ab69bd8c5b4eab720d3f0acd8af5502449bc1428469bb00510971882f28b00527c42b02f4240250003273208279ba3f410c8773f11093ef1073ee71f9b78789b9b4d,
  0x1025b509c284eb53ac6b52ac4aeac2e8c7890abc9c191642702a82335b2b39c01421079c382727b71c54d844843980b4082327c27b23e17817598414171b7163261dbb5027a9b21dd9389c28b398f9449349a1933b4f892b429c19a08382b39c0,
  0x189210d3f51093f0866b42abc864b15b5851712d9c79c08c89bf9c671f00190e904b5600035785384790b13f71eb553258e9af78e10003bfadb9c3b5700190e904b5613e70614171b82127d1d53569c537a5c7b553255931d2323282b5427c424,
  0x1934ac682e933ac410d3f651712e941af0ad59bd89220d71fab586cae8b5eb58864ae79b99c72109c010e9bf9bb13e7208a82cd95f45898e98d70613f71eb5727c6c227b71c35a71a8a7b5db5c84e98f83e934b5bac6933b5aac4c5f10600482e,
  0x183eb53ac682eb52ac452b14c52013851712ec5f9bd89220d71fab5ab6890b5eb58864ae79b99c72109c010e0a196d03772182f28b00571842b0309839bab503261db27a9b21dd938b349a086a99e84587b85487a869b60b5f9c28b384e98f83e,
  0x182e51712eb6471f0377219bec306d39c9b5c98f934b5bac6933b5aac4899c2eab5abcb42864b62916b589c788c9cc96d9cb1d23232838c49ca8ee00526294e8e931916c27d71d8e18448da5552b1b618abb5613e7208548698a7b5db5c84e98f,
  0x153716e9a353917153883c95c86c91613f72482344c2b39cf8499ce98427c72551bb668b4afd8e18daae38a489eb65892b32b3116f51ab568232b394083b9a59c38517246c9889888887886b1300035485b8479cd6c9888889886887b1390fac8,
  0x17283f09d398386710d02320f14cb6b8649b942027052a28342628200032331d2108c80080037279d23139d1926b0c2c1b0f13f06545a2d3b6ab578a6b6927c7258a0b688b38e2af0ac19d08921774208c7b42b4bb6744c9581749ce98527b726,
  0x100526142702c41c01810a72931908faf1b248cc4883171766d88cd8f1927ac9b6c8d300727f864926000ad035032332010e96d27d72a9d57275242719ca00725b00572800032332031d31487810a7299d4028ab942527c8730003203148c8005,
  0x1c29b42ae795d00044c95817485ab6f14172e00a273421b6ec231787258b39d017772cacc27b72691682344c3509581749ce98527c72d00a8c0b6db1683883717772c27d85787000328200727f21071942702c8af32332020a00810b72b82f282,
  0x1b748deb738baaf28bdc31ab58e1b62aec3562ae27a8d813fb7192072fb553298e9af78e13572d448f0b255f18732372a3210aa92c1767038f18d392627c72d8e49d1b0c2c1b6a8a6b53ada8a30a56ab8a0b52ad9b70c5f84489296998198097f,
  0x1b688e3aeaac18dc8dfb748de2b59dc9dbb78c3398692b8cfc3244c7309d43f51093f09d3c306dd8ef31d72920f14cb6b52a283426282b5472810b72b3220b23210aab2448e32992c8cd8ee9348eb8f18e99338e606b71daf7ad7b758c38dc8df,
  0x19e09d231389858d1bf32218731b17389227800a246452ab5ae19beb797879df55f5565502b32ae27cadd9de92a85a9c39bb27a73100a273421b6e93193b1787258c427d71d8b39d017772f27b726afd8e18da8d913e9dd72eb6a8a6b699cb8a0,
  0x19bec30709b01b35938939b3486a9a08658b399e8609d08a5b699cb8ed89f8e8b688e3941b36ac1b7ab74ad2c2685f85e88fc1b44c730abb9b99e39408cfc3217673313db6413c0002129bc9e281d13d20d13c52326b00482f72787c8693509e1,
  0x19be867b799ba00727f00032732031487821073500a8baaf2b2217673327f9e69e598692b8cfc3227c7349c63f520f3f682d9e410702fb7bb5426b3261db95027a731880b3b9629a43569c537a5c7b5532499d27741748f0b099c17294c0bd9e2,
  0x19cab1d82b3516f75289e89d57353210aa3260bbb249e792c4923328cdaf632eb345971dd9a099e85f85e44c73027c7348a39cb9348eb93389d8e68e3b4fb7c8dcb7ab748dbb04c34866abb9e38d8c321427369c63f520f3f682d9e4b7bb54728,
  0x19ee8299ed8c31aa7378c28c18ea8e3ac88dcac60a56ab8a0ac48e5b4fad58bfb7ab749ecb7382eb6db16c22866b4b91a88db7e96e10e93273912daad12e21112f21313020b12c0009eac6073684388d9e38d8b718d67373178ef8e431d2719d1,
  0x16fac36c35c27b0eb04ab6b31823b7f315adb9f303c06b73e00190eb3c8d987f00035734e90b9f221338230b94858a1ba9460004873b6adb09f06b34f73c3f6b643f582d867ab98648730009bc8c80059f111d35a9f0332af632db349ef4930bb,
  0x18dc9739718fc9239ecc24b4b823b7f31527d9140a00700a47402aa9f490f84495f97fb41969b827069f28a59aa9a8b38b12af673ec36c35b02ac2b83b42ab6b31823b7f315adb9f398573f2aa9f490f84495f97fb41969b827069f234f73c349,
  0x18c80a00057437409ad0a574188f823499b7f47a32d8b88f90a007074233939524a8f15d124706b2ee9f63761f19f55b26abb3f2b24548921af448b4281f83849947a1ad0700a574185207413f07313d07213b0714652ed03c73f8e38dd8deb84,
  0x19b99eb8780039f83de2b400b2b14488901ae4548382ae2ac2aa2a82a62b27484542b36de1af0f20a538f9464cc12834e1b93601e68b159c1e527a464383311070742b3f989922abf9f732c298890b868be88f8679f1b858bf00030e27d9bc96e,
  0x13193151ad1449fc8f490b247754c256ee95ab0b39538595995817a8f49fb296b5429800729a0005354310089fa03510887703610d03710703400010e9f9c60706ab6b6735b34884603c74c3f510c8ca3f0aad14cb6b42628252a2838679be864,
  0x1a03b32c617873d39fd9f59fe95a3aa34295927e1b01ac06e0a575c3e08687863d771f3c717a006007252b8717907e17507bc1600034230e9fd0494512b155416c8a489eaeb3758e187d3572d444d2a80368a82aa55f1879f40003bf3b4348322,
  0x127c75f7482a74432a94442ab4452ad4462af4472b3449a031a51171a710d1a310b1a90f8c35c27a05b048381ac1aa9b175d00a273421b6ec2399592927b1e51770c51750c348931559d33a499339b8c8f1a0406b2ee898b8b07147439512a892,
  0x19f78929f184388e9e2b32c3891620ba073e89c72462101ab1769fc10e98285900506d762718c3014285486986ab209b984500925dabc8c5b8dacd8af35134824620f9fc10903c00513e76142427800a835b0083683827aadd17617217016e070,
  0x190190000035034990b13f7642c2559178865244009b3c8a98ab8aa87f13e761b643f01089d402842527c9ba8299b691f90397b8f2b58a0fa0ea0d92727c75fa0c994b3027b1a6af994a94bb2f8eda0b8e48eb948970a0a967a09941af0b0ea08,
  0x1970b8f9678b0941b7c9ec892b32ae08f588d98a4540569ac8af3823492468d89a513d9821767722a290f9b000054a44690b34377015f248a1215c24315b24115a23f15900024654b76f074140a1107313d07213b071000847a102c40388262a6,
  0x1b936de070420af5ad593fa05abf922acbb92a14ae19fa8bf88fb91c389b99f991a517b902109559207757482a74432a94442ab4452ad4462af4471ae454890838a14006a0cb3094a8cda138e48eb2b24541af0f2b2890f98b03d2c99728a78c7,
  0x1b8338521e8208903761f15c121babc9fe91627d1e681f5b26ab9f63510fca1a75398659d57e4cc4c64bc4b93aa2b317a83b0a506e1ad7761fc37d2ff5b81fb8be9f1b953220b248e32b38b2345c72313571123480da81f1ac007c371af474b94,
  0x177659c1e557f19cc379f54c7386a04b989feb97b59894b968c7a14b32b72b3e27c92a0a527b77785203cab244629d865a1ba10143556937afe8b748e32b4883190708d433a39524a06b2ef5d124713f7643480da38b2345c7231357112b948e2,
  0x1777c379f5a18a049fe923b0ab51c39abcb3e27c92a0a577b9a3b99a1d2eeb233154886ccac9a1c83683838437783717607077a448a03a05b1e2b045382327c1aa1a81a61a41a21781ac77942127200ab6ec238c0838837a1c448a032b04531ad,
  0x1895b9c9ecabfb91890ab5b4b864b9b517b908d88d796d09e77d2e7865568196a1b246452a10143556937afe48e32b8b748831907077a38b23438521e5c72315c121b3761f181f5b26ab3571129f63510fc9eca1a1ac77971f3c7007252a1c27b,
  0x1a28a27a26a25b9092a87809e781449a031a50d51a30d41a70e11a910389d89eb9e91875d899ac1a05c3a8381aa0a4b9d51a16e006a0cb0394a383a23a22a2173d90d90cb36892c39b6727c9cf84996603ca206ce8a28a303c73789c89d9ad89b,
  0x1abd9be994af9ba0b62b9f58a58456327c24023e2109cf17217016e10e9660390081aa786a1103bab244677054b78414170d86cb6730e97da2d15d24676f00030e54b7849076c18e507077d89489bb9dabf0a577ba14b329fa787a2ca2ba2aa29,
  0x18fa34c2b355416924291c18e32728b42b02f318260520138b6413251d2573151a624517f41c01641801155d2ce1060048a610d0238849b642027041f26991f94f9ca97b8f200526bb58950a0f27a75f177775ba4c3db8fba2b59c3cb86c3bab5,
  0x1086a193140d8a2f1aa786994af95622e123f3fea0c94a94bba6b2890f2413ffb3098b03d2c99fbb2f90a9728a7ba58eb909b17b8f967b97b0ab0ec3cb86c3bab5ae0ba0b6298a4540569acb9f4b527c2109cf10e96600813d7871af9498ec947,
  0x1b809488e2ac28929e2b9a946ab58a9abd94520ba073e588daed87f00027b24423e21088c96603900813f789c607858209fea1a0a46de070420b3f92293f893ba78bfacbb92a14ae1b91abdab59f9b85517b909de878a301b89f727a75f857177,
  0x19aba3113f78923f17cba98f19ad9fb06b6e797390a972b2eba5971909970b2dc3eb0ac3cb918c7b9aac9ab5b4b888ba824517fa30864b9b88655d2ceb9f35427c27b21088c9b303978a18755e2d89f89ca84400526b8ab95003d2c994bb818ed,
  0x1a201750a892e48da3599899791078aaf66e790fba9a329adba4973944b188ee8a7c3d971943b17942c3ec40c3fba78c7b9aac981cbabc1bbaaa333e5a30b9f27b21088c9b327c78c06545a2d313e005b1187b96187a000960351847a327878f5,
  0x199178e09f8b5174700b2330d383a23a22a211b98b19f7b953221d25921d527c78c177420ba490dc3d90cb8faf5ac2bacba7b9aac9b86babab59b9baaa333e5b7e88c9b327b78d04f9aba379a4ac7b3ab39b38380303b33a368cec2c8f5a319a7,
  0x1a3ba33a26bb09de87809f79122991238831f91e911354723b128f80003bca3a9588478f4966039a39743b950a17393220b28c3bafb0193b93a8b7bae8b49178b58b3ba4b2ec3db2dc3eb0ac3cb91b9ab00b5e867badb79b9b27b78db9f9dea38,
  0x1a30c42c41c3bb5ebad9b9b4a09f791b9f9de87827c79204f9aba379a4ac7b3ab39b38380303b33a36b30c2c8f5a31a209a78369fba1ca3027da3e78e27b78d90fba9a329ad90a973c36c3d971b17c3ec40c3fba7a14b32534a2ba3dbb1a3ca28,
  0x11ad0a579573784eac689dbb3ad59ad9ec893ba7890b91b4b213a28a3ba33a26bb01ad95509e96d0a47940b0a36a1c8b4b3527b1db8eeaff8e9944a408b39a19f89d09ef9ca9cb9ee00573b8c18299ed8ea8a089dad89fd0a5346bb20cd1aa781,
  0x106c9327970068b6b358b49398b39d0177739afd944a409a19f89ef9ca9ee00573b8299ed1aa7949279cb8c19fd8ea8a28a0b704afa4291879127c7920a5795c42ad5bb5bb4c3bb5e867badb79b9bb7e878a41c607858209fe894b04abda1ab3e,
  0x14180111069d40234202708288a1b5f954a0f92727c75f88441f26927b1db93b8b68c48b41770bbb35b018eeaff8e9944a409a19f89ef9ca8b39ee00573b8c182931b0efa439ed8ea8a0ac5b70c44c1ec43b729e2c3820ba079b747a2101ab10e,
  0x114074ca329f2821a0da0ea46a45903a4499d8c38be9898bbb22bb8bae917baf175798b2e8e4b2da0ac27b2cc46c45a2d82338237c31b8b89f306c03c0707992fe0700028f08b2954bb783838537c06c175798132aad13852126051d25741c016,
  0x12e7865a1b3610c78351770c51730c21710c116f0c04996de0707991757988ed8eb948967a09a089f79f1b95a2f8e490ca0aae57979fdaf5ac2c41bbbb32a109faa2dc45b86c479beba09b9a41b7e1428d706c8d679a1738445572bc969bb990f,
  0x1bbdc1671f3e847a797b7ea4810e06c06b93279d006b87173b99a1d797aeb79bbbfbbec3982ebbd179471bbcb7e1748d706c03d00807179c6cc1770a18d58288e4b8f0003b92b31ab84a17407109f79b91c19624519424319324119223f191569,
  0x103c79a923b07abfbbbb42a1088fbc3bbc9eb1428d799179f00a27d1e68bb8c2bb893abc2baf91790aba3a0aae579d923bbfb2ca47c46b6cbc107179c0003602108d706c03d00817479ec60785bc007042634207e27c77899683583cb87abd82e,
  0x12bc8875552b300085c85b3152481448857a32eb03a8262e7a1b00056946503c3607a2196246a1219424319324119223f19100032d2485687a1852a49057b1444c2ad96a96834884703d7a021d9c8a0a8b38fc0716de0a1797953954b0879e9ae,
  0x103ca4c17388087f87d44d2a89f424676287b454a4b8a87a31aaa4a75cb3fb96c469f79faa2dc45b86c47a41ba09b9b9f85c85b315210176a389928590051427a42aa9f48448545582c6b82a1105013d04f24116f13b04724316923f167a37557,
  0x194b8eb8ed967948a08a099ba9f19f782985793a9b6a198f21770a191fa0ba2fbc697bb17bc506c79f8fc1aaa4a75cc48c1cbc4abfc469faa2da4c88f9e2b91c389b9ba0a41b9f48d488add21017217016e10e0a00708d67a640b844c17843823,
  0x1b2cbbbb42b6c954a4ebc10714630002782101758d79917ab8d432706b2f7bc7a4da03c61b944ae81e48f4803bf3b03aa30e1b01ac07006e0a57aa1389bd52126220d3f0a439a98fd3803048fb34c7a41089d402842527c903a0ea0dae21b892d,
  0x194b8ed92d9488eba099679f7a08857314735a198f2829a0ba2fbc69b6b175c0a52bc8370b4906c7ab27941b1aaa4a7aac44b0ebc4abf27541927741a273418c46b4b9e2c4784db309b9bbc48e0b1b58bb7b9fa5096da4f797ac39c98989c8893,
  0x1bcb8e7933b9e7adc42897c2ebbbae1c4582ebbda4f9b9bbcb7e8d796d06d7ae778995996835a0c94ac499f79e2177086b30c2ca089f1b95a2f90c8fcb36bc9bbec39c38a41a4fb799eb8d79920080a07ad05a1427a096aa0d903ae21b803c7a6,
  0x196997e2431859f2962a4559232924118b23f18ab115622dd96135a9f033248f0b286584e4930bbafda409f89cd83eb349ef9eeb5473bbcc59131f9be34319fa0ea0da538c394b57f2f292d9498bab6db228ed8ea8eb9ed8ec9348299e78e88e5,
  0x1c61a044ba361b98a179f5b937afa4f923c1cbc4c269fabcec47a41ba0b7e8780707b1778995996835b87173b9909383c47a2ee48630983838338137d37730e1749997b079e9ae978bcd79f06d7ae9fa81cb4eba0a4f000a5096d0a47af18e844,
  0x13194897b383c83817607106d7b507c47a6de92295a3aa9592b30a49061777b431538531a00007106d4897b3007c611af4744ae81e3aa30e1b01ac0710a57b27789959969291770c5489315499339af67b039512ab8bb8c3820f23800e7a4da03,
  0x1b99a1d6de923b07abfb329161757b79c79a60a40714997b80c34996de923bacb04916a4e9c70a40711757b7c2579cbcd79f06d7b51777b40a57b20707b1923bc4c3a9fabcec47bbc430bb086b10e7b60a390327c77899692917546393a8f2384,
  0x11b0007c3762b3ac6213a761f39c61d39661b3950001ae1ac1aa4af7ba7a23610c7bc01789a30c21710c116f0c04997b85687a1a10ab688db9d83c9161757b700032d3151aaa550a40712b37b900389a97a9c9b1b38531a34207e4886ed1789a3,
  0x17bd1031a80071a70e11a30d48a0b680003bca3a1b01ae1ac1aa1a40a17bc117970ae534b4b40d50003c33b08f41a57bb3906233af6253b032027f6273b13542d00063c762939438832103a3cd71e3df3aa34506e3d3bcf0a23d97863e17ba3dd,
  0x11a710d1a310b1a90f84c2a5dbc87bca051a57bb7bb3d90a33453c2a5ca5ba5aa59a58bd03906253b06273b13542d038832103a3cd1ad3ea06e3d31af3ecbcf7867742b37b962b3ac6213a761f39c61d39661b39500062232d3151aaa550710a4,
  0x11a90f84c2a5dbc87bca057bb3d91a57bb0a33450a53464af7ba1af3ec1ad3eabcf0003c33bfb1ca3a3aa1aa7877bf3906253b06273b13542d038832103a3cd06e3d3bcf7863e17ba3c662b3ac6213a761f39c61d39661b3950006226287be007,
  0x1c2d7c19348ec91294791e8fa3542cd91da148b245805c4500478383bca3a385357349bd1b2103913b7c277883527d1a8b308cb92d8cd8cc8eba13967a1483c8f58383b08d2349bd19821747c103f14485285103bab2a5fa5e0071a710d1a310b,
  0x113f7c6002bd28b2b588383883850701757c509f8b5174700b237c3ba6b28452ab87c2a3186ca148b288d8383bc3b6a3a385960bd19fcb2103913e7c408116e006a1c1759b21a8b2fb37a0cb03a1483c8f594a8383b0382349bd109f9927c3b4d,
  0x11407c413f7c690fba9a32c298e4bd497390da1488da0abd3b1f8383c93c33bfb1c3b6a3a27aa60a558f407009f7c777ea1ca39a131757c53899989979102ce55c17f895244009892a4c8abb61ab6b9a88d8383bc3b438527a2469a68f4b21039,
  0x19d23139d1926b0c7c92431859629f28219a4b578a589f8978928658909cd88fabc825a5e7539863bf3b98538229152469149c37ca3ff9ab24000987b854ab687a86982324624223e97c13aa613517c942627c77883827a0701797c8009b40b41,
  0x17cbb6a8258a5934b698a68a289f933b688a04afa429187c71797c80717bd6233af32027f0063c771e452c299ec88d893b9da14ae1ac9a5e7877bf95a3c33bfb1c3b6a3a3aa32d31527a8ada550a47cc7021750a8a1492c8383881760a19927cb,
  0x16ccb8c3820f2a4d0004bc4bb4b94b517a83b99006e1af7cf8551708548808699ac8a79ab8a19a49c990d3853134c237a58d1bf5c723327800a38b32427741748f0b0a36b01b35938939b349a0ab735b74c86a141a4972444c7251759b27cab23,
  0x13c7a5e1433e22473e31773e427b3e51ab3e8000a6638f9234cc1288923602e8890a1090fa4c88fabc88d9b0a1a82000054a4af4460a51ad7d12ee47b07993716f093173083b8bb9390836889ab079c90a3c4aa623d34863094802f7b23315488,
  0x19fe8e2ad5b96b42b6cbd79eaa6b0a50701757d38d432706b2f748e0b1bb71747cf1797c8071474bc7a4d1ae7ba1ad7d1a18a044ba361b98a17b937cc17ba6a9d87bf3c8a69a5ca5ba5aa68bd6bd07be6233af31425b32027f32c29a54b76f006,
  0x187701d41f26f425281109a72a7125d31a0973200a93140850086bd30e7b048630948c31b4802f7787c4bbd938938338137d3771771749997d542527a7c87879e5bd8070a6c8d432706b2f7bc7a4d1ae7ba1ab4720086bd30e7aa48e0b1bb7b94,
  0x110d0239e442a2924262894202773270bc3230b300875032d0c531d0a149333048f327499339489315af67d539512a38f11fbc7388108b8c3820f23800e7a4db8b1767cfa6c17ba6ac62bdc4cc4c64c24c14bc4bb4b94b54af9901af7d602810c,
  0x182e00929c32c1259718fc97ab3fabfb1e9f9c4d9eaa790a4a787d31747d60714741ae7baa04a184c73861ab7d74c03734ba361b98a179f59feb97c40c2eb1ebe1a6ba774720086bd30e0cd9fe3aba569dbbe0a76a27bd90a51ab7d702c988b6b,
  0x14b97dc2ed978bcd7daa5358930248408fbcc9c291bc18a0d903af1a46a453601e6a449178b5baebc2be68b3be506d2fa8c3a7b8bec6327f9d9c62c4f39538f38b388ad03198b80701777db0019cd03d7a0a32145c4e96035435185b1427da0cd,
  0x1a832ed978a82753bd836132d1437de0061770aa92ea0cb0392c94aafabe1a8138237c32117817406d7dd2fa48008293792e8cb92c8cca131777db3180e3b2ba80c538e4b2e90a8eca7ba6cbc5b2d909947b97c52c51be7bdbc4f37c8b8a48982,
  0x1c63917baebc2bafb237ddc498c641e01c983882883881a434b97dc3140d8b2b320104857a8082abe686fa7cbc694432c1258eb8ee90aa7bbc5943971967942909a868fca6ca780a134b3c8a69a5ca5ba5aa68a85a84c4ab78c33a70c4fa4898c,
  0x1c498c6b27c2b90385791782aa7d86fbc6a7cbc5a7b8fca86a899c2a4ca784c010591b941c40c3ab4bbebc54a8131427d1ab1770a49843217e005f14074c8869f2038a877a0a321437dea0da448bea0ebcc903a46a453601e699d9c28c398991b,
  0x109f7e37e0b2b8fca89320104a804bc7e1c53bf08c3a78c638990a3befbee9e6bdbc4f3141ab98c9841777e221d9c89d18ef89ba8a8f7bbfc55be1a791770a406b4bc7e104f9aba379f2a0e99d989888ba8886beda46bec943a458c48ee942bcc,
  0x1402a8c24118b23f18a9615622ddc28a4cabaab6be1a8b35131ca617e50ae8b4afda4032372b9889e4b7b9baa0b9ca4c638382b5cb23e87086f38f32da7c9b98298a04930b7c42c55c4da799c300816f7e49d2700a0a898c51be0bd817699006c,
  0x117984496923f16724116fb82a110505552b313b0478872431705572bc13d04fa370388267e5a0e99d99ca46a5390358930227c70599ba36a7d93e839a6ca4ca7c938939afaab6bebbf199a38238031c31417683a99985938f7e606b9ab96313f,
  0x18e49d1a8a8398eca438ed8eba8d16f7e48e789e8e88e6b9e9187e39b91777e2be686fa7ca2da7bbf2a78a4ca6ca838b3c42c1cc3ab00b72ab6bebc54a7995798506c7e86f9b0f34c6f2b13a4c90fc29be196834831c31813e03c0367e72c6559,
  0x144d35117499203c9327e949e13aa9004f4532baa8fa8c86e86a845c28558a8ea4b7e79f2821a45a0e99d903a0d8c3275414a44486094480082b6693b8b48c4afda4032372b9889e49bab7ba0b9ca82b4c63835cb23e38f7e682927b1c093a917,
  0x117817406d00809f7ea1ba94b34e872ab80474512b1a8f554169a8c905a8aa8da471ad6f7ab785486a869b2085ea53a0d8c394992dbe6c638ec8ed8eb0a5346a4ca7c9e78e78e88e68a089c85f8993b7bd6bd0a64bee9e6a92a91b76a70bdaa6d,
  0x1ad98a089bbe609f7eabf5bf206c7e8a78a83a6cbf4a4c899b59bc9c58c45b8dc571749857eb30c486094c499378cb8cc8c68ec9474b80e4318261b2741c018c2b8571770aa82a92e32010486f82892cb2ba80c53951c56c51be7c4ba6d3141ab,
  0x1893bb6c31bc3c54a7917717498c03d1427ed0028f006d2f28e48ea9d18e58ef89ba8a8f73b8a95bf7bd5bf69e5bd857f1ab17798c4bc7ec0098abb6187dc28558a8ea4b8a86f2a0d92d44d7e9a539499038f28e48ef8c39d1a8ac63adaa8d9e7,
  0x18fca89a804bc7ec57e19f3422a444703dbf89ae9781427edbe6be5a7bbf28c3a78a83a6cc63ba20a3c4ab78c62c4fa4898c03d1777ee3378b390a06d7ea9098fca89a80c534bc7eca7b57e19fbf88c3bf23422a49aec63a78a83a6ca5ea10ba2,
  0x183cb4bbe199a8c931831483b83a06b03d27d7f12ad44d044a0da444800829378cb4853028fb34c2b645104b17bbf9bd88c931831427d83b83a06b03d1437f070006d7ea8e4a6ca0a898c51be0bd83141ab84996d09f7ef3378b390a06d7ea909,
  0x17e4a438ed8e89178e49d18b3adaa8d9d08e789e8e68a05b39b89187ef1777ee03c7ebbe6bf59eda86a83a78bf4a6c899ac2c3fc43b72b8dc570701747f230299b8fba368ce34c2b64812f945104a5841a8140a11057b143487a096a1437f0903,
  0x1a78912a0a971a478fca77a89923af0bacc43abd753bd84651ac4c17f5002bd20717b7b58a14b72be1a813850a4bfa6b9be6bf58a18a0a8689ba7889a899bbfb04b6cc54a790a4a965561427c04462a43431f01709a37052b045383927d7f116f,
  0x1c43bce9f9b4ea06c571767f778534207ebc0c59831af87f2bfa9348ea933ad88f7a8dc53bf08e4a78a96a474c17f5a77a10af0bacc43b4bb8dc57a557f60c73607a24996de5687a147b07ea2da4cbc0c591777b4af87f2bfaa869348e432c125,
  0x1a99bfe7c04462a414346f00082200903d7f96b99b64bcbc8370b498f1c2d7f20717b4be6be5bf0a788e4a96bf41767f73c8a98a5ac5abfcc62c4fa97471c59af87f2bfa93493389b8f7a8d4c17f5978bcd7f6be6be5bf08e4a78a96bf4899bbf,
  0x186a845249a91a9abd834e85b2462449fc03713e7fc280b508b042502790531dc00022bff7bbbe0bd85905591aaa5500910b7fb8484b413f4b613d4b524775432328a31826531425c42602d41d019419014a4ca97b65abfb1eabcbe199f1400a4,
  0x1722b601ab7f39c9b5c98f9349338a5b698a68a20717b7b58a4e89fb688a089ca973bda5aa68bd6bd0a64bfcc33c01be21759cc7fe0098abb6113e7fca4c843753bd834e85b244140a612467fd04713aa9004f4532ba4512b1a8f554169a8cab7,
  0x1a6d4c04bd88b80587702210902110702010fbdc10cc024b613ea904b5145a9abd82469fc13a10d8037145259d57969fabff7bba62a2cc4cbdc1aa88b8018ca02110702042127831c8567fd10b7fb9c2bfeb10abab6aa4c03d7f917707da9b008,
  0x13bda5aa9ec4abf6c08be21750a480705f140803c07c06c5b10c804a9d4212783762f294fc04ba893f886a39bed979bd497390da9bbd3b1fa10c03c44c3fc58b4bbebbe999a354278add1760a4966009142806a9c9e89d57961aa801a9710fbda,
  0x1a5ea10a4ca1a9fe1acaa2aa1a56c099d7c4eaa30019b0a1ba5ea109f6a4c8209f5a1ab938071acaa2aa1a56c099d7c4eaa046fbcd80617707da9b0088058a69b6b4993a8f28f18f00717b7384a9fa52bc87fe27741a275419273418b58a4ea97,
  0x1c34baaa70bdc9f3a9910d80c4b413a803c07c06c5bae42f2c0427a7c4a209a7a39a13a6c90fc0aa328e48a7b18a9bbc5b17c5cc44c1ec3ab4bbebbe9a5f10d09fa9917680b6edc598d5c5c3b8c5ac0bbf9bd8385176c0a2e890f9b09f68209f5,
  0x1be9a8132c31c9f303c07080e3885d1249395336b237908c38c24990c4c500a5aa6aa2a98aa5a58a84c4ab78b77a9abd832c14298203917780d7908f18c306b3368c24990c4c5007147017680bbed8a7b1890aaa4951b17909c0db97c52bc9c58,
  0x1899bbfc55c10bf1a5fa99c0f35c9469a8945382772b3b9a48a49a98fd3806d8b37c07c06c5bae42f258d1c0c048f527a7c4a31a209a7a39a1317780dbeda9b8e4bd41ab12590d008750a0abd3b1fa6cc0ec03b02c56c41c39abc81c9f9b4ea06,
  0x1ac4ac3a6c0718108a6c0f9c9c5c3beaa7a68a67c12a94befbfcb77c4ea55a9938481107e835c168318ea8a28e589cac35c19d280a177470c5c3b8c5ac0bbf9bd835400907181047017680a07080e934c11c0210d80c9128e4a0a8fcaa4a89aa3,
  0x135b74c85f44c72527d1e6bc290a5d038cc5dc142466d9917aa4ada8a38ea8b3008801ad9b70a6c9d0c0ebffb97c2eb9ab00b72baaa70bdc38592a97c9bfa6131c8127fc13f72427d7cac13c11c02bfe87baba8a589fb60b6a8b38a4ac69d089e,
  0x1c0ebffba2c2eb9ac34baaa70bdca55a990a18142493953375d038cbf8c5dc14aa40088054bc0fc9032467ca27c72544d043b698a68a2b688a089cc0ec03c5fc55c10bf199a178a559c3a611418139a3417b3527600ab01affb3493a27b1c09a0,
  0x1bedc369714c6aa8a5dbc88143848118a6aa4c0fa9bc5cb97c40c3fc55abc9f9b8dbe9a5fa99176815337bf827c72490a5d038cc5dc142466d913e812c11c02bfe141813ada917ad98651ab7e88b39cda6c9d08a6b698eaaa4c0a384811b5ab70,
  0x18bd8bbbb8176815aa4c0fa9baa3c03b0ac3fc58c349f9b8dbe9a5fa9981778bc360368a880dc35a97c27628c099d7c4e32c17714298509f816772c078edc06948c5b946ae42f2945c049aca3127a7c49aba20ba8a399a78861ab125a13a6cc0a,
  0x1b9e9187ea9eda6ca8306c7e80716ee8e4a961aa80182e32caac8170a5aabaaaaa2a98a5ac5abeeaa9a7ea2cbdec5ebd997d81838cc5d5d1249c143953362467ca8658b39cd06d2f1b698ea89eb70bb2a42918816ae292447047a07d4990c48a6,
  0x170c82e32caac46fbcd819c0d534bdec5ebd981b91838797a9afb1b9ae3422a4a10a5e03c818aa3c03bacb04b4bbe1a5f8193179268ef8c3a8a3510fc8c28bd8bbbb84bd8059e7
]

def certLeftp4 : ℕ := 0xc50c4cc37c2ac2fbdac15c0cc05befab1ae1bf3ad6b1ebe9be8b59bd5be3be2bd8bd7bddbdabd5bcaaeaab5accabcaf0b32aeaabfac2bacb97ba3abfb32b9aafaab5b88b81b80abcb76b6fb72b63ad5b51b47b37b25b19abcb10b0aac9b08b04afbaccaeeadfab4ad5aceac1ab5ab5ab4ab3aafaae2e6195854a5727886880faa0a97a97a7f80aa6296515e2a134119d923804a73420a977faa94a9384d7f49e51e6a659d8a7ba77a6b9eda66a86a649daa32944868866a88a7ca7ea7d9fa8bc8bd82ca669e5a2ca34a74a6da70a27a15a6da66a58a639729708f09a6a563e081ca541cc89da09893908114828951a05868337864471893a47866a41a148689808ba084a1489381c89ba3f824a157008c488f89388fa34a1005c9fa9488e490a909899a149f9a15a247809fa88d890a1e358941892a19a17a168bb82e27ca0a868a060fe0d10cda019ff07c81c91a8e089298d8a79514819eb9e989528b8df8649d99d79d68958dd89288f9bf8e58594228bb86802a9cd8a389d8238b68969c65249b98aa8a19c89be9c98b38a489e89695471d87e38b9c48a489e8921ca89986798f8dc86c88d97b48c94d8a59aa9a83828b298197f8949593b92bb9ab9a98fd30c9678979a29a199b83c91699392d8ee9428b391292386b94501d8768730868d48c298586090c88f8f63b90d097697490d90c8bd88d96b2a96f196387b95c89588f3513aa8989539528948dc8e08900948e293c83c9389368e98db93188f92f9281d49258e28938918bc0a08988de8dd9010009188998e48909163bc9089079049028c088e9008638ff88b8f98eb8e689b8e28968948df8dd8db88a8c98628640128b28bc8ba8b283e8a48a289e89c89a89789582e89289084388e86487a87584886d86c86686182a84f84b84183f83281d0091751ac17b4c23b81ac3b529c8093c83ab8085c00a31f25282537530093bd7f87f33ab0a306f24914513d1704546b900935b0fa36f6bc03d0ce3b10a37df7a53886b917b7871437b62534131ab7d97d800743010f71f10741910f0075170007d41ac06f3c23b73b57d26282b27bb7870371ad1427c04bc3be3bd3b83b53b13ab6281421421b14bc09e10e7ac07b0dc7a50360a513f1747801dd1d42f90e40a079610f4af06c7872137533b079009f2bb00638975371f78b74c78810f36b78553430f75321300771f4305170a05bf4ba34e77e17116f47a7782e847374b37d34f0a400077470024513f7650061ba1a809511a3640ef0d971f3cb3dd36b0070cc0cb0ca0c934675b14075175074f74b26b12838f16509f73d73b59611a7350d944121073823f5257027877530302ae7324bc5c10001ad1416287bb27f06f78714575321010d0083853687021780a17230a172200021d3122b320d4c200506b31d0a817507071900820a0087167150a000036e48913e00827d09f29d1272ed70c04f00535c3532137031761427081730b738311c34870630b09508c58d06b5c54c04254261b508106d06c07031e4551400702dc06b09800475300003c03c00407040340440500503c13e31e3422ed07624124324514212711c38737e2b31770080560552c940635134a06d71f06b06a2d42dc3572c105f0586c910e3c930e1ad0a40a410e09f0c31743631b81c06c217417930d30c30435c3530f12bb23e37f3763bf1ad00a0b81d81d71d01bf32d32e0060ae06a2293700a14241a21a10a52fb31e1ad1766cc0704261c206b0713c40c532d1772291072b22470aa3e42ae09f3133ed27d14238836e1cc3540012d311137503a2493880a13760711792b21c227b05704227210e2080031b10e61ad6dc3630fb0db0a26db3170023120a02332132081fd1f237a35e35534c34321d00b3b811143d43e43f4404423de2d30651aa0a403c31a06d3133803762461420822fa30308c10937c10a42526a25832500a4202f53d807c08641f41d41e41c35630e09f0b03123240023d61b845271e3851aa13f4024004010390fb1070f10e60db0d036836f35d35434b3420033643b23ab3a63a039a3943dc3c612f3e13e03d03ea10e0086d304905f2b22cd03901c0180162612ba0500496c91790582c134c00810b01201126a25845213c1483f71611603d10082a82c23df3cc3ca0013c81421411402a904304252434e34810e00827d00024624317834c14113f03a0396ce09e09d09c17817413b14213e6c90093d240740840940a6c71713d717616e6c578627a6c200607a0790782f56c10036bd00400027d2711050f90060372a403b7523426ac0cf46c00020f69e
def certRightp4 : ℕ := 0x8c2bdfb8ab7daeabdd9afaa3343bfdbfbbb6bd7af0bb6bea870aea628be4bdab76b8dbdebdba658edb97bbab9aabdb02bb6941ad5aeaac1b8fa2eb9cba1abfb9ab8eb89972970b72b778d7ae1211b59ac1b488cdb26b1a843905941b04b09af4277890aefaedadead6acfac2abc868863858ab0834361569905a5831d9f94c1aa3aa3aa0a630719db9e524754ba3f57ea97420a702789ec10da95a63835175a7e59da94a93a7ca47a88a86a06a7ba65a6390f93888ea06a66a7da7f870a7c8ba8bba7a868a629d8a75a29a739e5a6fa6e965866a67a648a795198f27aa5775288f03c3558e6948895a5138b8e4a0a89486c59ca4103d898892868864a4782e97f8bc4818929fa89289c3439d7a2517693886689482e43097913b8928eda2e9fb8e492382e8645174c11ac8949f9a14a1f4b8923a05857a184ae8ba81ca159519be8683853761aba02a001779e288d8df89545590d90c4879ea91c89842a8de9b99da9d88248998e08db8b28d789d9bf2758bc88f1078658a489e88e9378e220e14388d8a98a79c98b28a19c88a68a08989c13568d92330029349338943219418680028dd88f86491f8f09b59a48a49a98fd89098096992382395a0399ac9aa9a83828eb8e293e94499c89088e8ce8cd94494389293482e8e494641e98887531506a8bd09f8659718909263bc4ae9779759729708ba91696c44d34996485495d89786b8f63b98e26de47b8988de8dd89217194193d8c09398b68ee8e042383c93048959306c9238db8928bb31c8998df8dc8d991a0a08e289288e88d3bf09e5b286527c89088f87e88a2768fe2b38ec8e78e58e38978958e08de8dc88d3858638614188c08bd8bb83c84e8a58a389f89d89b89889689489389188f86c88d86987687186e84386786285785084c84284083320c7508098083d837e3b88093b232d0a57f83c417521d3ab5b26b930e3d103c3c41ac5c03ab3943e13e03d20055562c24bd24200031d0a141300130f3a639a4b503c0004c03e13d75252100097d20004af0a53df69e3cc3cb0120113df3cb7d27d21790003d73c43ab3a671f3dc3c67743e103c2460004473753bf3b83b23ab3a039a3941767a534d36436321017547b37c1432c17800431ab1aa35a3565853193421ad4c30d07906bd3d03ca3b427d10e45317231e74f3ea0373481773220a53433e069e6bd3df3cc3ca3c874f36f21335c0f113f07a07907817903903d0034c34b43467382b206c00900546417434f3491733265c04ba4b471510f1b14bd1ae1a91a71a51a34ae47b14207132c43032331a3614cd55014213f3141dd4c73273152af00051740b1481763d83e01090005220fb3683ed2106c93de3c63e13d83d63e03d014300420c21d5c006d1ad1420390a41750025c13850000081110000a159148c1ad0a110b20e21003710720b3433c84c10a81ad09f6c20a40374cd36114345213c4bb4b95be1411ad17413b00616f5ca4c700035b58b48648400007022936e27b27d27716f07000817406d05f0580a403745f48610a3ed3ea07006b10809f23f2412431401421423880a103d46440740840940a36035a4cc4c632d1ad07013d13b4552450005b909f3df13d13b55e45e35b03745845514013e00032d2b31741ad1aa48949807b4bc31b31c27a09f00658b4875895bf5bd4ba34e38e5ca5c63c227c27a17127527327727949259617016f3123895c500827927527316f58548d2ae1aa17831a17958d0024203c84985240085c44c034c00948c71f52400358c7872b31ad2295c55901070380373564c203c3945d00031f20a224703935000a45444d27413f5bc09e5884b827d34d09f4bd4b40a403d58c06c06b48938a38338137d3775c65bf5bd5b95b33842b23be4c32a72a92ab2ad2b12b535745b1ad10e00848900206b38537c2ae1aa17148148517300438010e17931a31459227c27b07127f47b48027927527727337631517517348848e06a06f58a27a00038b24614224323f24100135035534f34d3493434bc4c14bb4b94b54af0a009f3bd3b83b73b53b13ab0a36285177bb78703b7531ad0a45c013f14145145914210910b10741d55745245013e31c14145434e10e00410910741f4192ba04f52810d24123f14521055155875321300703671f20f20d20b03914113f00035134c14203c32000417900924535400503c13d13b03d17317116f17a17600514414044c24624923f24124324514300617b17817427300027c17517817317116f47a07100030f10c6bc00500332131c00800103d3d100034823f3422b0346008534

def expandp4 : ℕ → ℕ → List ℕ → List ℕ
  | 0, sym, acc => sym :: acc
  | steps + 1, sym, acc =>
    if sym < 2076 then sym :: acc else
      let shift := 12 * (sym - 2076)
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

def fp3 (x : Fin 5 → Bool) : Bool := (4288708608 : ℕ).testBit (tableIndex x)

def permp3 : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]

def permutedp3 (x : Fin 5 → Bool) : Bool := fp3 (x ∘ permp3)

theorem depp3 : ∃ x : Fin 5 → Bool,
    permutedp3 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ permutedp3 x :=
  ⟨wordInput 7, by decide +kernel⟩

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
    ⟨wordInput 7, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 4 permutedp3 true 4
    depp3 nonconstant rotated
  rw [eqp3_true] at reduced
  have := lowerp4 4 reduced
  omega

def fp2 (x : Fin 6 → Bool) : Bool := (18446724286258348032 : ℕ).testBit (tableIndex x)

def permp2 : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def permutedp2 (x : Fin 6 → Bool) : Bool := fp2 (x ∘ permp2)

theorem depp2 : ∃ x : Fin 6 → Bool,
    permutedp2 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ permutedp2 x :=
  ⟨wordInput 14, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp2_false : (fun y : Fin 5 → Bool => permutedp2 (Fin.snoc y false)) = fp3 := by
  funext y
  revert y
  decide +kernel

theorem lowerp2 (s : ℕ) (h : HasCircuitSize 6 fp2 s) : 7 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 6 fp2 6 :=
    widen h (by omega)
  have rotated : HasCircuitSize 6 permutedp2 6 :=
    Rename.relabel_size permp2 fp2 6 enlarged
  have nonconstant : ∃ y y' : Fin 5 → Bool,
      permutedp2 (Fin.snoc y false) ≠ permutedp2 (Fin.snoc y' false) :=
    ⟨wordInput 15, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 5 permutedp2 false 5
    depp2 nonconstant rotated
  rw [eqp2_false] at reduced
  have := lowerp3 5 reduced
  omega

def fp1 (x : Fin 7 → Bool) : Bool := (340282366920626560620216661990327713792 : ℕ).testBit (tableIndex x)

def permp1 : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def permutedp1 (x : Fin 7 → Bool) : Bool := fp1 (x ∘ permp1)

theorem depp1 : ∃ x : Fin 7 → Bool,
    permutedp1 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permutedp1 x :=
  ⟨wordInput 28, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eqp1_false : (fun y : Fin 6 → Bool => permutedp1 (Fin.snoc y false)) = fp2 := by
  funext y
  revert y
  decide +kernel

theorem lowerp1 (s : ℕ) (h : HasCircuitSize 7 fp1 s) : 8 ≤ s := by
  by_contra hsmall
  have enlarged : HasCircuitSize 7 fp1 7 :=
    widen h (by omega)
  have rotated : HasCircuitSize 7 permutedp1 7 :=
    Rename.relabel_size permp1 fp1 7 enlarged
  have nonconstant : ∃ y y' : Fin 6 → Bool,
      permutedp1 (Fin.snoc y false) ≠ permutedp1 (Fin.snoc y' false) :=
    ⟨wordInput 29, wordInput 0, by decide +kernel⟩
  have reduced := gate_elim 6 permutedp1 false 6
    depp1 nonconstant rotated
  rw [eqp1_false] at reduced
  have := lowerp2 6 reduced
  omega

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [12, 13]⟩], 14⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fp1 8 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_106476__k8

theorem PEqualNP.Outside.V_meta_106476__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920626560620216661990327713792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920626560620216661990327713792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_106476__k8.upper, PEqualNP.Outside.V_meta_106476__k8.lowerp1⟩
