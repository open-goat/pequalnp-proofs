import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_102453__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The restriction proof reuses Shannon, Support, Elim and PermInputs from this repository.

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

def f7 (x : Fin 7 → Bool) : Bool :=
  (340282357487990106613687585234804015104 : ℕ).testBit (tableIndex x)

def bits {n : ℕ} (mask : ℕ) (i : Fin n) : Bool := mask.testBit i.val

def permutation : Fin 7 → Fin 7 := ![5, 4, 0, 1, 2, 3, 6]

def permuted (x : Fin 7 → Bool) : Bool := f7 (x ∘ permutation)

def restricted6 (x : Fin 6 → Bool) : Bool := permuted (Fin.snoc x true)

def restricted5 (x : Fin 5 → Bool) : Bool := restricted6 (Fin.snoc x true)

def restricted4 (x : Fin 4 → Bool) : Bool := restricted5 (Fin.snoc x false)

theorem depends6 : ∃ x : Fin 7 → Bool,
    permuted (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ permuted x := by
  exact ⟨bits 7, by decide +kernel⟩

theorem nonconstant6 : ∃ y y' : Fin 6 → Bool,
    permuted (Fin.snoc y true) ≠ permuted (Fin.snoc y' true) := by
  exact ⟨bits 7, bits 0, by decide +kernel⟩

theorem depends5 : ∃ x : Fin 6 → Bool,
    restricted6 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ restricted6 x := by
  exact ⟨bits 21, by decide +kernel⟩

theorem nonconstant5 : ∃ y y' : Fin 5 → Bool,
    restricted6 (Fin.snoc y true) ≠ restricted6 (Fin.snoc y' true) := by
  exact ⟨bits 7, bits 0, by decide +kernel⟩

theorem depends4 : ∃ x : Fin 5 → Bool,
    restricted5 (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ restricted5 x := by
  exact ⟨bits 5, by decide +kernel⟩

theorem nonconstant4 : ∃ y y' : Fin 4 → Bool,
    restricted5 (Fin.snoc y false) ≠ restricted5 (Fin.snoc y' false) := by
  exact ⟨bits 7, bits 0, by decide +kernel⟩

def core (x : Fin 4 → Bool) : Bool := (64640 : ℕ).testBit (tableIndex x)

theorem restricted_eq : restricted4 = core := by
  funext x
  exact (by decide +kernel : ∀ y : Fin 4 → Bool, restricted4 y = core y) x

def sampleRows : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 15]

theorem sampleBound : ∀ r ∈ sampleRows, r < 2 ^ 4 := by
  intro r hr
  simp [sampleRows] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def formula : List (List ℕ) :=
  PEqualNP.Library.LRAT.LinkN.enc2 4 4 (PEqualNP.Library.LRAT.LinkN.rowFun 4 core) sampleRows

def keys : List ℕ := (List.range formula.length).map Nat.succ

def certWords : List ℕ := [
  0x10080061ab6b90010372a803d2a444c04044703913a0050392aa1453d103b2ac14340714140313f40013d3fe55016000075235734834223f6ac1f03420cf2b046c4ae3460005b23aa1ad0a56ab15520c00820f15621115720b15400021253469e,
  0x10701756c246517800617507b17307a17107916f07847a2f500037627c17a1760716c125100400000324c4136bc00051600800630f6bd00f10c00410f01010b00e10900d10700c0004136bc00000527d00327132110531c0f90005295244c04bd,
  0x113c00513b04000014414214013e44c6c940b2460092493d203d2a444703d23f40724140824340924540a00075234230e1436c741517200617141317b3d700078617817617416e2736c53d827e00a27941b27541927341827741a00078627c27a,
  0x100000327131c1792460092431695552b124517845805c45004700055952952435434c24824023e03700800613b6cf00514103c13f03b13d03a13b0394462a400034834214414203d6ce00617309e17109d16f09c00017a1781761744886cc041,
  0x16cf52814810d3f724116123f1602451782493d21453d12100085512a85582c27533df2133cc0073ca03600103b2d071f3c820f14220d14120b1400392a914104313f04200052435435134e34c34814210e03c00844d6d02cc55c18132027d004,
  0x11410587533df2133cc0073ca20f14220d14120b1405582c24542c171f3e300052444c35134e34c24714210e0080376d100410b01d10901210701141f26a41925800400000327131b17331516531c1792460092431705572ba45204f13c00513b,
  0x120b1400005241ad10e0a40085c06d36c913f04914105f4512b24592cd00044c35434c1441420396d200410901c10b01810701641f26a41d26131b17331916c5572ba5552b100400045205045004910d3f700327113e6c91453d121000831c179,
  0x13490db3430d04bc3684c136f4bb35d4b93544b534b4af3420a000309f3643bd3b23b83ab3b73a63b53a03b139a3ab39430f6bd0a33dc6283c651712f7bb3e12100087873e02493d21453d103b3d02133cc0073ca7533ea71f3c820f14220d141,
  0x106d30d7873e058a1b87533df27a45200071e38b38538237635031d31b2ae2461aa17814213f1766d400924340223f40024140113e6c91410582451784542c12476d15582c20360010396d244d6d003d6ce1436c73500fb35510734f0f134d0e6,
  0x11d459232527c00a06a00227b4200712f506d2fa27f3d806f3d647b07c48008627941f27541d27741e27341c00078638b37c37635631530e1776d500617509f1730b048831248e32406a00217151b16f51a0716c127d1c258c1c117b3d706f3d6,
  0x120b14071f3c800327100052438b38538238037c3763563502ae2461aa14213f10e10a00831d6d76d417942527a4521776d57873e031a26a3142587533df41e01c41801200071e38b38538237c37635635031d30e2ae2461aa14213f0051096d6,
  0x106a00217151b16f51a0716c127d1d45921d306d3041794255881af27a4521776d532228652a14d31826131425841c0164180111060041096d630f6bd17b3d706f3d651712f7873e000400021000810d4b67533df2133cc0073ca20f14220d141,
  0x16d817942517b3d706f3d606b3137873e058d1c07533df27a45200071e38538037c37631c2ae2461aa1421766d900617108217509f17308c16f08a4812fa48831748530300058c38538037c17a17817606d6d800617308c17509f485302488312,
  0x127f3d806f3d62440090360012100087873e02493d203b3d02133cc0073ca23f40024140145b0652434027533ea5c06d320f14220d14120b14071f3c80005242ae2461ad1aa14213f10e0a403800803c6da6cc17507b48931a47a2f507000206d,
  0x138120837d1fd3771f25c637a5bf35e5bd3555b934c5b33430a000338421d09f3752b200b3be3b83b73a63b53a03b139a3ab3943512c24c311130f6bd2a743d2a943e2ab43f2ad4402b14422b53de0a33dc6283c65591783572d351712f7bb3e1,
  0x11ad0a40a206d34d6dc00309f3630a134b4bd0fb4b40db3512c93482ad00045544c3b93b01ad0a40a203d6db1c258c31727c00a06c00227b4200712f506b31247b07c4890a027941f27541d27741e27341c1766d931d6d710b4ad38a233383213,
  0x127f3d82133cc0073ca7873e003b3d045405745004944d04244703b71f3c85c06d320f14220d14120b1407533ea00052448831c2ae2782762742721ad1aa13f10e0a400806d6dd3535bc20809e0033803040a13545881b14b80e60003b42b327d,
  0x12b30a40a20716de6da2471791436c75582c234329d0360010392b23501c234d6dc27c00a27b1c058c31738421d03d6db30f6bd2b200b3b83ab3b53a03b139a51712f2a743d2a943e2ab43f2ad4402b14422b53de0a33dc6283c62100087bb3e1,
  0x144c3212b327d1ad14210e0a406b03c0082476e022938831d5c536e5901cc4c01073542ce0380010372d33561114c237500055d48d45a3bf3bc2b327d1ad06b03c03a09f6df33e3942495d038809e0030a13435b21f23762f500049947a3c93aa,
  0x15242ae27d1ad1aa17713f10e0a400806b6e10010376d10392b234f0f134d0e64bb35d4b93540a000309f6df55c1813501c23be3b83bd3b23b73a63b53a058c3130a33dc6283c638421d03b3d07bb3e15c06d37533ea7873ed00052448d45a451,
  0x100b3bd3b23b83ab3b53a03b139a2a743d2a943e2ab43f2b14422ad4402b53de0a33dc6283c65281487bb3e12100087873e02493d22133cc0073ca5c06d320f14220d14120b14023f40024140145b06545405745004944d0427533ea71f3e4000,
  0x171f3e400052432d2ae1ad1aa13f10e0a40081776e236e5c422909e00338831d0a13545901cc4c01074b80e63542ce34c2b255c17f0386da2440092476e014306145905e48c0aa32027d00400000327131c0a048831224340238421d03d6db2b2,
  0x12a743d2a943e2ab43f2b14422ad4402b53de0a33dc6283c651712f27741e27541d27941f27341c7bb3e127f3d806f3d62100087873e003b3d02133cc0073ca45b06545405745004944d04244703b7533ea5c06d320f14220d14120b1404980c5,
  0x15592c358d1c23516d134f0f14bb35d0a000309f3752466da4c31111436c73572d334329d0360010392b234d6dc06c00206b6e127c00a27b4200716de38421d03d6db47b07c2b200b3c83c43be3b83b83ab3b73a63b53a03b139a3ab39430f6bd,
  0x106d6e507e1786cc17546347a2f548931a0706e32791d106b31317b3d75931d458d1c200078638b38538037c37635635435034c34834217627d6e400206d6d817b3d706f3d617942600078658c38538037c27d17606a0706e30a031d17a488317,
  0x171f3c80005242ae1ad1aa17613f10e0a40080a16e66dd2774232794244890a217800617b3d77873e02751a22731a117108217308c1750a816f0a57533ea5852fb4812fa48530348d31e00052438838037c35031c2ae1ad1aa17613f10e0a4008,
  0x13b83ab3b73a63b53a03b139a3ab39430f6bd2a943e2ab43f2b14422ad4402a743d2b53de0a33dc6283c651712f7bb3e117b3d706f3d62100087873e003b3d02133cc0073ca45b06545405745004944d0425c06d320f14220d14120b1407533ea,
  0x13516d12466da38a2335c637a4c31113572d30360010392b21436c735510738922934f0f134d0e638120837d1fd3490db3430d03771f238421d4c136f5c537003d6db4bb35d4b93545bd3555b934c4b534b4af3425b33432b200b3be3b83bd3b2,
  0x12731d71730b016f0ae2771d02791bf17509f27f3d817b3d749232d59632e48e32459232558c31348831200078638f38b38527c17606b6e751b1700061730b016f0ae1790a217509f48e32448831206a00206d6e531d17a0716c127d6e45592c3,
  0x110d3f77bb3e117b3d706f3d62100087873e003b3d02133cc0073ca45b06545405745205045004944d0427533ea0a16e671f3c85c06d320f14220d14120b1400005242ae27c1ad1aa17613f10e0a40080706e842527a00a1780061710b82751d8,
  0x14ba0f14b80e634e2bb34c2b203800106c0020372d306b6e738e23e35611138a23338421d5ca37f4c23755c637603d6db2b200b09e0033c23bf3be3b83b83ab3b73a63b53a03b139a2a943e2ab43f2b14422ad4402a743d2b53de0a33dc6283c6,
  0x15242ae1ad1aa17613f10e0a400827c6e900410901c10b01810701641f26a41d2610040000032713191af31b1b831c1c058c31727a6c248909f17400617909116f08a17109417308c58b30d48730c5893044853033832133812085bf35c5bd353,
  0x16de4980c347b07b1740061790a317309e17109d16f09c48931a0706e83500fb38421d4bc3632b200b09e0033c83c43b83ab3ab3942a943e2ab43f2b14422ad4402a743d2b53de0a33dc6283c67bb3e117b3d77873e07533ea5c06d30a16e6000,
  0x15c06d345b06545405745004944d04200052432d2ae1ad1aa10e0a400813f6ec0061710b81730b016f0ae49232d48e32406a00217b3d706f3d617942600078638f38b27d17617406c0706eb31206a00207146348909f00038527806e06c1756ea,
  0x138e23e35611138a2334bc3635ca37f4c23755c637609e0030a16e603d6db1776e238421d2b200b3c23bf3be3b83b83ab3b53a03b139a2b14422a943e2ab43f2ad4402a743d2b53de0a33dc6283c67bb3e117b3d706f3d67873e003b3d07533ea,
  0x130e2b31ad17a1740a40a20716ee07e47a2f53430d03771f24af3425b33430a000309f3634bd0fb3510a30004883b93aa2b31ad0a40a20711796ed0a31786cc48931a0706eb1756ea2791bf58c1c306d6dc27c6e934c2b20380010372d33500fb,
  0x139430f6bd6283c651712f7bb3e12100087873e01453d103b3d02133cc0073ca7533ea71f3c820f14220d14120b14000052435134c1ad13e10e0080a16ef6de47b07c4980c51760061796ed17309e17109d16f09c48931a0003c93b93aa38532d,
  0x117924517814105855e2d45622dd45e2dc5582c24542c100035b35735131c14413e0376f00010392cd0372c145805f4550581406c944d6d003d6ce1436c735510734f0f13490db3430d04c136f4bb35d4b534b4af3423bd3b23b73a63b139a3ab,
  0x103d2ad24316923f16703b2ac5512aa4512b244d2a95552b300035134c34831c2481441420396f21fd37c2fb5b934a5841a84b40db0003b02b327d1ad09f06d3496f13df71f3e27523d214200524800924318524118b23f18a13d06b13b06a247,
  0x16d37873ed7533ea31d0a100052432d2b31ad17713e10e0a40700084886f400513d05613b0551410434552c944c2ad03c0010396f200035134c34831c24814413e03a0361426f31792460095582c62454064550581406c97533cd24116113f049,
  0x11114cc3874c637e4c23753496f109e0030a16ef3501c234d6dc58c31706c0023c83c43c23bf3be3b83b53a03b139a06b31227c00a0a33dc6283c638421d27341c27941f27741e27541d27b4207bb3e127f3d806f3d62493d21453d103b3d05c0,
  0x13ab3943512c90a33dc6283c603c40b7bb3e14ae0d02460097873e02493d23426c745405a23f40724140824340924540a00075231d30e1ad0a41436f540b03d2ed24600946407623f40724140824340924540a1426f30376f036012735a11c356,
  0x16ef34d0e64b93543b53a06283c67bb3e17873e07533ea0005243511ad13e10e0080a16f722938831e5c537006c0020a000306b31309f36358d1c24bd0fb00048d3bc3b93852b327d1ad0a40a207006e3506f600309f3630a13424bd0fb3b83ab,
  0x11ad09f06b3496fa2b455516b24600924540623f40324140424340545104a0380011400052493d21453d103b3d00372c113f05713d05613b05500075235134d31814203c4546f900514107413d07213b0714652ed00036135114414213e03d6f8,
  0x11b10a33dc6283c627c00a7bb3e127f3d806f3d62493d21453d103b3d027941f27341c27741e27541d27b4204b80e67873ed7533ea0003512b31ad17714213e10e10c0a409f07000534d6fb1fd5b934a37c2f94b40db5841a80004813b02b327d,
  0x11605582c255e2d45512a80360010392a93496fa48008631425841801210800444c6c910b01810701614105841d2614546f931908f03d6f848530236012735611106a0023812084cc3874c237506d6dc5bd3533c83c43be3b83b53a03b139a588,
  0x13b26283c603b3d07bb3e17533ea7873ed45b06345805c00071e48d3212b327d1ad14210b09f06b03c13b6fd00513d06b13b06a45e2dc03600103b2ac0392a944c6c900035b35714414214013e03c3486fc00924517824318524716524116123f,
  0x127741e27341c27941f27b4207bb3e127f3d806f3d61453d103b3d048c0aa71f3e47873ed7533ea00034c3212b31ad17714213e10e10c09f07003c0051406fe22938831d5c536e5901cc4c01073542cd0380010372d33561114c23753be3b83bd,
  0x158a1ba4ba0f134e2bb0380010372dc45f06b45204f13c00513b6fd48609831a26a41e01d10a0041090121070114192583150864816fa06a00206d6f13486fc35a11c3561114c637e4c23753c23bf3be3b83b73a63b139a27c00a6283c627541d,
  0x100a0a33dc6283c638421d21000827541d27741e27341c27941f27b4207bb3e127f3d806f3d61453d103b3d02133cc0073ca5c06d320f14220d14120b1407873ed7533ea71f3e400052432d2b31ad13e10e0a40700081776ff21338230b5bf35c,
  0x131e3892295c536e5901cc4c01073542cd0380010372c145805f4550581406fe34d6fb03d6f83601274cc38709e0030a16f73506f61436f548c0aa32027d00400000327131c0a04886f430f6bd3c83c43bd3b23b83ab51712f52814810d3f727c,
  0x134c2b31ad17617414113e10e0a407000806c7010061794261710b81730b016f0ae27c6e749232d48e32438e23e38a2335ca37f5c63763c23bf3be3b86283c606a0027bb3e117b3d706f3d60007863852b317617407006c09f70000206b31d06d,
  0x13b73a63b53a03b139a6283c67bb3e127f3d817b3d70007862b317617407006d0a170253917200617153816f5371790a227d1c23516f70a000348831258c31309f7000a33dc06a00238421d7bb3e117b3d706f3d65c06d37873ed7533ea000524,
  0x13e117b3d703b3d07873ed45805f4550580007522b31ad1761741410a407003c06d70300a27942427b42527d4261780062771b517308c17108216f0812751a22731a158b30d4853034812fa5852fb38321338120837d1fd5bf35e5bd3555b934c,
  0x114071f3c848609548408c00058d52438238027c27210e07006b0081737055391720061715381790ac16f0a527d1cc48d31e59131f3892295c536e4c01073542cd0380010372c13500fb4bc3633bd3b23b83ab09e0030a33dc6283c60a17027bb,
  0x144c6c900034814414214013e03c03a35b70600410701610b01d10901c41d26141f26a0040000032713191af31b1b831c1c027a00a27541627f3d810d3f77873e02100082771b57533df2133cc0073ca58b30b5893022791bf20f14220d14120b,
  0x10a00033c23bf3b73a63b53a03b139a58c31309f7000a33dc6283c606a00238421d1453d103b3d07bb3e117b3d706f3d65c06d37533ea7873ed0005242b31ad17617414213e10e0a407003c00806c70700513d06b13b06a45e2dc0360010392a9,
  0x100803c70906345a2d30360010392b245004700035734c03c03a13b7080061737051790bd1710b816f0b72731d749232d59632e38e23e5ca3834c711c35b70614170127d1c238321334d0e63812083490db3516f75bf35e4b93545bd3554b534b,
  0x10814812fa37d1fd5b934a4b40db34870635a11c3561114c637e4c237509e0030a170214170306c7073c23bf3be3b83b73a63b53a03b139a0a33dc6283c61453d103b3d07bb3e117b3d77533ea7873ed0005242b31ad17617414213e10e0a4070,
  0x113b0554652ed4552c93601273500fb4cc3874bc3630003c93b91ad14414213e03d09f70a0010372dc0392bb45f06b45204f13c00513b70834f0f134d0e64bb35c4b93535be2135bc20838230c38030348609548408c17200617908817108216f,
  0x140544703c00075234330e03c14170d00309f3870a13424cd1273c83c43ab3943612ed0a33dc6283c603c40b7bb3e12460097873e02493d24ae0d03426c746407623f40724140824340924540a00075232d30e1ad0a414370c00514107413d056,
  0x114220d14120b14071f3c87873ed7533ea00052432d2b31ad13e10e0a409f07000814071107b1746ee47a2f50003c93b93aa38537632d30e2b31ad17a0a40a207170f2a254b15d03800124600903729d2493d203b3d024140423f403245406243,
  0x134a48909f4b40db17470934870603d70a35a11c35611114370c4c637e4c237530f6bd3c83c43c23bf3be3b83b83ab3b73a63b53a03b139a51712f10d3f76283c638421d2100082133cc0073ca7bb3e106f3d61453d103b3d01776ff5c06d320f,
  0x104f13c00513b70834f0f134d0e64bb35c4b93535be2135bc20838230d38030458a1b85881af31a26a31826141e01d41c01810a0041090121070114192580040000032713151a631c1c027a6c227d6f158c3175852fb06c00237d1fd06b3125b9,
  0x130f6bd3c83c43bd3b23b83ab51712f6283c638421d2100082133cc0073ca7bb3e106f3d61453d103b3d05c06d320f14220d14120b14071f3c87873ed7533ea1776ff00052432d2b31ad13e10e0a409f0080707120010372dc0392bb45f06b452,
  0x12133cc0073ca5c06d320f14220d14120b1407873ed71f3c800052432d2b31ad13e10e0a400809f7130010392cd0372c145805f4550581407113551074c136e5c422938831e06c00206b31248c0a848909f17470903d70a3500fb14370c4bc363,
  0x13c67bb3e117b3d706f3d62133cc0073ca7873e01453d171f3c87533ea5c06d320f14200032d2ae1ad1aa10e0a40085247146de4980c347b07b1746ee07071230f6bd3c83c43b83ab3ab39451712f0a33dc6283c638421d2100087bb3e117b3d7,
  0x16ce3892293490db3430d03771f25c53704b534b4af3425b33430a000309f71313f6ec14370c30f6bd51712f21000820d14120b14038421d2b200b3c83c43bd3b23b83ab3b139a3ab3942a743d2a943e2ab43f2ad4402b14422b53de0a33dc628,
  0x141801200071e55024421020a14214013e03700800510971800000328b00527c42b02f4240250003273200080061077163f410c00410b3f11093ef1073ee71f3c800010e00820b71500206d31e06b31248c0a848909f1747091776ff07170f03d,
  0x13b26283c67bb3e106f3d648c0a84c711c0007862b31ad1751070a107000800635a71a3f220c00820f3f32133cc00071e21020a00810b71949113c00513b4892420092471652493d21453d120e0083142587533df2133cc24116123f16020d3f0,
  0x100075235b2b31ad1751421070a106b00800627b71c54d2460092493d224140424540624340500075227c27b23e17817506b03c14171b7163261db3211ca27a6c227d1dd59632e59131d06a00206d31e38e23e3892295ca3835c53703c23bf3bd,
  0x14c237a5c723338b3255931d232328200200000527c4240253211ca59131d03d6ce38922934d0e63490db3430d05c53704b93544b534b4af3423be3b83bd3b23b53a03b139a3ab3946283c61794257bb3e11453d103b3d048c0a87873ed42702a,
  0x117510e10a0a107000820d71f0010372d30392b245b06545004900035735434c14414203c03a13f71e23338b3255c637a5931d44c31110003bf2b327d1ad0a106b35671d0010372d30392b245b06545004913e70614171b23f6ac27d1d5356111,
  0x110734d0e63490db3430d05c53704c136f4b93544b534b4af3423be3b83bd3b23b83ab3b53a03b139a3ab39410600430f6bd6283c610d3f51093f00073ca7bb3e106f3d61453d103b3d071f3c87873ed7533ea48c0a848909f51712d0002b31ad,
  0x148c0a848909f71f3c87533ea7873ed20b7150002b32101ad17510e0a107003700813e7200010392cd0372c145805f45505814070613f71e35671d27c6c227b71c35a71a3500fb4bc3685c121d38531206a00203d6ce06d31e1436c7389229355,
  0x14bc3685c121d38531259131d06a00203d6ce06d31e1436c73892293490db3430d030f6bd5c53704b534b4af34210d3f651712e3c23bf3bd3b23b83ab3b139a3ab39420e0086283c620d71f2133cc0073ca1453d103b3d07bb3e106f3d610b719,
  0x148909f71f3c87533ea7873ed20b7150002b32101ad17510e0a107000803772100000328b00571842b0301080041077163211ca3261db27a6c227d1dd59632e38e23e5ca3834c711c5512a835b70644c6c91410582451784542c15582c23500fb,
  0x103d6ce06d31e1436c738922934d0e63490db3430d030f6bd5c53704b93544b534b4af34252b14c52013851712e3be3b83bd3b23b83ab3b53a03b139a3ab39420e0086283c620d71f2133cc0073ca2493d21453d17bb3e106f3d610b71948c0a8,
  0x109f0002b31ad10e0a40a10700081757221d232328359232500200038a23300526227a6c25c637a31916c27d71d4c31112460093572d35552b124140123f40024340245b06545004913e7202451785582c23500fb4bc3685c121d38531206a002,
  0x11435246d35c121d38531206a00206d31e38922935510734d0e63490db3430d05c53704c136f4b93544b534b4af3423bd3b23b53a03b139a3ab3946283c62133cc0073ca1453d103b3d07bb3e106f3d671f3c87533ea20b7157873ed48c0a8489,
  0x10490007522b327c1ad1781761741420a106b03c13f7246c913f04914105f4512b24592cd44d2a900035434c3481441420397236c914105f13f0494592cd4512b244d2a903800103d6ce1436c730f6bd51712e20e00820d71f03772110b719211,
  0x11406c91453d17873ed13f72400075244c2b31ad1781761741420a106b03c27c72551b1700061730b048e32438a2335c637a4c31113572d30360010392b234d0e64b93543be3b83b53a06283c67bb3e117b3d703b3d07873ed16f51a45b065450,
  0x110734d0e63490db27c7254c136f4b93544b534b06a0023be3b83bd3b23b83ab3b53a03b139a06d7026283c61774201794257bb3e106f3d67873e01453d103b3d000075244c2b31ad1741420a107003c27b72653716e00617353917153817b3d7,
  0x132031410e10a0057283f020c0081080042133cc10d02320f14c10702a71f3c820b71542027052a28342628200032331d21010e10a00800372721d3853135c036858d1c24bd0fb3512c14550581406c913f06545a2d303600103972335671d355,
  0x106c00217942617b3d706f3d67873e07533df06b31300727f71f3c858d1c200038538037c35032332010e07000827d72a14321072752427100200000725b00572800032332031d31410e00810a72900410d02810901210701142527c419258000,
  0x172d00a27f3d827541d27741e27341c27941f00078627c27a17772c27d00400052814800328200727f21071942702c00071e32332020a00810b72b00000328200526142702c41c01810a72931908f31c0a03150864853034883171766d84812fa,
  0x11453d103b3d07bb3e106f3d67533ea7873ed45505800044c2b31ad17414210e0a107003c00814172e00a27342127542227742327942417872506a00206d70217772c27f3d806f3d627b7267873ed00075244c3502b31ad1741420a107003c27c,
  0x15c03684bd0fb3512c103600103972335510738922934d0e638120837d1fd3490db0a56ab4c136f5c53704b93545bd3555b934c4b534b5b33433be3b83bd3b23b83ab3b53a03b139a3ab3942460096283c624540623f4032414042434052493d2,
  0x13d806f3d67873e02133cc0073ca4c31117533ea20b71571f3e40003562ae27a1ad1aa13f10e0a40a107000817772f23338b3295c637a5931d44c31113572d448f0b255f18732372a3210aa48d31e17670306c00206b31358d1c227c72d38421d,
  0x10b23210aa31508648e32948d31e4812fa38a23338922937d1fd06c0025c637a5c53705b934c06b71d5931d42b200b3be3b83bd3b23b139a27c00a2b14422a943e2a743d2ad4402ab43f2b53de6283c627341c27741e27541d27941f7bb3e127f,
  0x14402ab43f2b53de6283c67bb3e127f3d806f3d67873e01453d103b3d07533ea0002ae1ad1aa14210e0a40a107003c00844c73000410d3f51093f020c0082111435246dd4890a031d72920f14c10702a52a28342628200200000572810b72b322,
  0x11d017872559232527d71d06a00206d70217772f27b72638a2335c637a4c31113572d345b06513e6c914172e03600103972335510734d0e63490db1757224c136f4b93544b534b2b200b3be3b83bd3b23b53a03b139a2b14422a943e2a743d2ad,
  0x15c121d3853133b83ab58d1bf32218731b1736283c627800a2464522133cc0073ca7bb3e127f3d810b71920b71571f3c87873ed00055f5565502b32ae27c2762742722101ad1aa17614210e0a106b03700827a73100a273421275422279424277,
  0x113f0427873e01453d103b3d02133cc0073ca44c7307533ea71f3c820b7150002ae27c1ad1aa14210e0a40a107003c00817673313d20e00820d13c00021221020a52273200820f13d20d13c52326b00400000372731c1795582c23500fb4bc368,
  0x14c711c03600106a00235b7060392a906d70234f0f134d0e63490db1757223832134bb35d5bf35e4b93544b534b2b200b3c23bf3be3b83b73a63b53a03b139a2ab43f2a943e2a743d2ad4402b14422b53de6283c67bb3e117b3d706f3d6141043,
  0x100526b3261db31b1b827a7315572ba45204f13c00555e2d413b7083561114c237a5c723338b32458b30b27741748f0b04860951720061790bd52273210b7192111435247092751d82731d71710b816f0b759632e49232d38e23e5ca3835512a8,
  0x13cc20b71571f3c810771600727f00032732031410e00821073500a27341c27741e27541d27941f27b42017673327f3d87873e07533ea0002ae1ad1aa14210e0a40a107003c00827c73400820d3f520f3f610c00410903010702f42a28b002000,
  0x13b83ab3b139a2b14422ab43f2a943e2a743d2ad4402b53de6283c67bb3e106f3d67873e01453d103b3d00073ca7533ea71f3c80002ae1ad1aa10e0a40a107003c00814273600820d3f520f3f610c00410903042a28b00200000572810b719213,
  0x13516f75281485251432107353210aa3260bb31508617670248d31e4923324812fa06c00206b32e38e23e5ca3835971dd4c711c35b70614104313f04244c73027c7343490db17572238922937d1fd5c53704b534b5b934c2b200b3c23bf3bd3b2,
  0x117710e0080a173912d20c00820f12e21112f21313020b12c00051773800924740b23f40724140824340924540a1427362493d27533ea0002ae1ad1aa10e0a40a107000803c7373174890a038421d31d2715c036800200058d1c24bd0fb00527d,
  0x16ab4c136f4b534b4af3425b33433c23bf3bd3b23b139a3ab39447b07c2ab43f2a943e2a743d2ad4402af4412b53de6283c630f6bd27541d27741e27341c27941f7bb3e127f3d806f3d60073ca7873e01453d171f3e47533ea5177380002101ad,
  0x12133cc10901210701171f3c841925800021020a10e10a00531473b11d35a1dd59633206c00206b32d38e23e5ca3834c711a4930bb3277353211053150d927c00a1aa73727b4200712f53771f22b200b03d6ce1436c72b14423490db3430d00a5,
  0x13e12493d21453d103b3d07873ed0007524874813152b327d1ad14209f03c06b73e0010372d30392bb45b06545205000035734e03c03a13f73d21338230b5bf35c58a1ba4ba0f10004873b62b327d1ad09f06b34f73c3f620e00820d3f510c004,
  0x17524874813152b327d1ad14209f07003c73f2aa5501650380012460090372c124340524140423f40324540645505814070613f73d34f73c3496fa35a11c3561113500fb4c637e4c23754bc3633c23bf3be3b83b83ab3b73a63b139a6283c67bb,
  0x140524140423f40324540645505814070613f73d34f0f14bb35c5be21338230c3496f106c00206b73e35a11c3561113500fb4c637e4c23754bc3633c23bf3be3b83b83ab3b73a63b139a6283c67bb3e106f3d62493d21453d103b3d07873ed000,
  0x113d07213b0714652ed03c73f2b200b2ad4402ab43f2a943e2a743d2b14423601274cc38709e0033c83c42af4412b53de0a33dc6283c67bb3e17873e01453d100075248748131527d1ad1420a00700a47402aa5501650380012460090372c1243,
  0x10a57417873e000075249948748147a32d31530e27d1ad0a007074233939524a06c0025d124706b2ee3611283761f14cd38f5b26ab3c83c43ab3942b24546283c61af4487bb3e106f3d62b046c00078649947a1ad0700a574100514107413f073,
  0x11b93601e658a1b859c1e527a4643833110707423c83c43ab3944860984980c50a33dc6283c631a26b32c2987bb3e152273253469e4800867873e02133cc31473b7533ea71f3e447b07c00030e27d21020a1ad17710e10a0a000574374014370c,
  0x114013e03c74c3f510c0041093f020c00820f14c10702a42628252a2832133cc10b71971f3c820b71500021010e00800332374b3de2b400b2b14487bb3e11ae4540007862ae2ac2aa2a82a62b27484542b36de1af0f20a538f4ba0f14cc12834e,
  0x10003c93b93aa39538532d30e2b31ad17a0a40a207175129600200000529800729a00053543100832c75003510800410b03610d03710703400010e43074f00924740b23f40724140824340924540a1427062493d21453d103b3d000075235b348,
  0x117307a17107916f07800034230e47b75b0494512b155416c34d0e64b93540a000309f3754c311113e6c93572d444d2a80360010392aa55f1875501650003bf3b43483223193151ad1441421400a40a203c03a2477546de4980c347b07b1746ee,
  0x12ee3b83ab3760d107147439512a6283c61ae0077bb3e117b3d71ab0cd1a90cc1a70cb1a50ca1a30c97873d347b75b4cd38f4ae3460003c93aa34232d30e27e1b01ac06e0a575c3e07533df7863d771f3c717a00600725217707c17907e17507b,
  0x11171a710d1a310b1a90f84c637e4c23754bc3633c23bf3be3b83b83ab1b13dd6283c67bb3e10007861ac1aa0a409f75d00a27342127542227742327942427d4261786cc27b1e51770c51750c348931559d33a4993393850fe06c0024bd36b06b,
  0x13d103b3d03142587533df10f3cb41801200071e35134824620f14214010903c00513e76142427800a17800627f3d817b3d71756c200078627a27627427217617217016e07027c75f7482a74432a94442ab4452ad4462af4472b34491ae0071a5,
  0x131473b2493d203b3d05227327bb3e117b3d710b7197533df2133cc0073ca7873ed20b71571f3e80002b32462101ab17614214010e09f07003c00800506d7627182111435241422451785582c25512a80360010392a920b71544c6c900925d145,
  0x134f1ba3491a817942627c75f1730952771b517108216f08127b1a62751a22731a148730c58b30d4812fa5852fb38321332611a38421d37d1fd5bf35c4c637e5c03645b934a4ba0ef3c23bf3bd3b23b83ab3b73a63b139a4b40d931a26b6283c6,
  0x10380010372a645405744d04200035034903c03a13f7642c25591780360012440090392bb24140124340223f40045205013e76120e00820d3f010800410d02842527c1077163211054c136e5c42293501c238831e58c31748c0a848909f174006,
  0x17533ea45f06b45405645204f00071e3823492461ad1aa17414213d09f0701767722a203800103729d00054a44603c03a34377015f24800924515c24315b24115a23f15900024654b76f07414000513f07313d07213b0710001441424647652c4,
  0x117108216f08148730c4812fa06c70038421d37d1fd2b24541af0f24ba0f134e2bb0380010372dc03d2c935a11c3500fb1794254c637e4bc3635c03645b934a27a4523c23bf3b83ab3b139a2af4416283c67bb3e117b3d77873e003b3d04b40db,
  0x127741e2b27747bb3e127f3d832c75047b07c7873e053469e30f6bd10b7197533df2133cc0073ca20b71543074f71f3e451773800027c2101aa10e0081777757482a74432a94442ab4452ad4462af4471ae4547bb3e10007862b2774006173095,
  0x100400000374b3220b248e32b38b2345c72313571123480da2b046c1ac0071a90cc1a70cb1a50ca1a30c91af4744c337d4b434f4ae3460a46de0704203c83c43be3b83b139a3ab39427a00a1b13dd0a33dc6283c64980c527941f27541d27341c,
  0x134f3be3b83b139a6283c638521e3420cf7bb3e13761f15c121b1453d103b3d04ae3467873ed27d1e62b046c5b26ab3611283510fc03d4737533ea00059d57e4cc4c64bc4b93aa2b317a1781760a506e1ad7761fc37d2ff5b81fb48008631473b,
  0x17873e000075232d30e27c1aa1760a527b77700514103c13d03a13b03944629d0360010392e84647651435561700061730b016f0ae17509f48e32b48831907000206d33a39524a06b2ef5d124713f7643480da38b2345c72313571124c337d4b4,
  0x142327942427f3d800078627c27a1797784481ae0072b04531ad77659c1e557f19c1a90cc1a70cb1a50ca1a30c94cd38f4c73864bd36b4b83584ae3463c83c43c23bf3b83ab3b53a03ab3941b13dd6283c61794252b27747bb3e117b3d706f3d6,
  0x11aa1760a577b00617307a17107916f07847a2ee06a00206d3154886cc17b3d706f3d61797781756c200078638437727c27a17607077a4481ae0071b13dd7bb3e17873e02b045300075227c1aa1a81a61a41a21781ac77942127200a275422277,
  0x16ab3571123611283510fc2af44103d4731ac77971f3c700725217977827b7771a90cc1a70cb1a50ca1a30c94cd38f4c337d4bd36b4ae3463c83c43be3b83b83ab3ab3946283c62b27747bb3e117b3d77873e01453d103b3d000075232d30e27c,
  0x10073ca7873e01453d171f3c843074f7533ea51773800027c1ad1aa10e0a407000809e77d2e70360015681960392e82464524647651435561700061730b016f0ae48e32b17509f48831907077a38b23438521e5c72315c121b3761f12b046c5b2,
  0x13753be3b83b73a66283c62b27747bb3e117b3d77873e003b3d000075227c1ad17817617409f06d03c13f77e6ce3430d03490db03c7374af3424b534b14370c0a00033b139a3ab39432c7502af4410a33dc6283c653469e30f6bd7bb3e12133cc,
  0x17814491ae0071a50d51a30d41a70e11a91034b534b4b93544c136f0a000309f75d3bd3b23b53a03b139a1b13dd0a33dc6283c62b27747bb3e10007861aa0a41ac78051a16e00617309517109448730c3832135bf35c4ba0f134e73d3561114c2,
  0x130e14203c34378515d24676f00030e54b7841f23766c15b334307077d3ab3940a00031ac7800a33dc6283c60a577b2b27747bb3e117b3d732c7507873e053469e30f6bd7533df2133cc0073ca71f3c843074f51773800027c1aa17610e00809e,
  0x13cc0073ca7873e02493d210b7192771b52751a22731a171f3c843074f7533ea20b71551773800058a58456327c24023e2101ad17817217016e10e09f06d0390081aa78600513f03b13d03a13b03944677054b78414170d1453d103b3d0000752,
  0x11c000200038831e58c31700526b48c0a848909f31b1b817400627a75f1777750717513942490a536b38421d5d03884bc3635c03643c83c43bd3b23b83ab3b53a03ab39432c7500a33dc6283c652273253469e30f6bd2b27747bb3e117b3d7213,
  0x110e09f06d00813d7871af5893043812085bd3534b80e634c2b355416924200924718e32728b42b02f31826052013820e00820d13251d2573151a624517f41c01641801155d2ce10600435510710d02310901c4c136e42027041f2695c422931c,
  0x15b934a3c83c43c23bf3be3b83b83ab3b73a63b139a3ab39432c7500a33dc6283c652273253469e30f6bd2b27747bb3e117b3d72133cc0073ca7873e003b3d071f3c843074f7533ea20b71545f06b45405645204f5177380004b527c2101ad178,
  0x12771b52751a22731a15622e123f3fe17309548730c58b30d3832135bf35c4ba0f134e2bb0380012413ff17108216f0810372dc03d2c90717514812fa5852fb39424935a11c3500fb0a536b38421d37d1fd5d03884c637e4c23754bc3635c0364,
  0x13c632c75047b07c27941f27541d27341c27741e2b27747bb3e127f3d853469e30f6bd7873e02493d22133cc0073ca43074f7533ea71f3e451773800027c2101ad10e0081777881b831a26b27a75f00400017708600374b3140d832210f1aa786,
  0x13e02493d234e2bb20b71571f3e57533ea45b06545405745205000027b24423e2101ad10e09f06d03900813f78900924740b23f40724140824340924540a1427853420cf4ae34603d4730a46de0704203c83c43ab3944980c527a00a0a33dc628,
  0x135427c27b2101ad10e09f00803978a18755e2d832374b00200024600900526b24340231b1b803d2c958b30d3561113500fb3832134c23754bc3635bf35c3be3b83b83ab3b73a66283c65227322b27747bb3e14ba0f12133cc0073ca241401787,
  0x13764bc3635c03643c83c43c23bf3be3b83b83ab3ab39432c7500a33dc6283c653469e30f6bd1794252b27747bb3e117b3d706f3d62133cc0073ca7873e01453d114105f13b05c24517f17778871f3c843074f7533ea4592cd55d2ce517738000,
  0x113d06b13b06a14105845e2dc4542c100035b35735114414203778b7874b40db13c00534874c13f78923f17c03d2ed46476506c00214370c07175106b6e736012739424935a11c38e23e38a2330a536b38421d4cc3875d03884c637e5ca37f5c6,
  0x13b83ab3b73a63b53a03b139a3ab3940a33dc6283c632c7501794252b27747bb3e117b3d706f3d653469e30f6bd7873e01453d103b3d02133cc0073ca43074f7533ea71f3e517778851773800027b2101ad10e09f00827c78c06545a2d313e005,
  0x15c536e4c010735478a06c00206b6e703800103d2ed46476503778b14370c07175139424936012738e23e35a11c35611138a2333500fb0a536b38421d5d03884cc3875ca37f4c637e4c23755c63764bc3635c03643c83c43c23bf3be3b83bd3b2,
  0x13e55177380002101ad10e09f00827b78d04f13c0054532bb13b70834f0f134d0e64bb35c4b93535be2135bc20838230c38030348609548408c1720061710824812fa37d1fd5b934a4b40db34874c14170313f77e1750a816f0a548d31e389229,
  0x178c1774200717513942493561110a536b38421d5d03884c23754bc3635c03643c83c43be3b83b83ab3b73a63ab3940a33dc6283c632c7502b27747bb3e117b3d706f3d652273253469e30f6bd7873e02133cc0073ca20b71543074f7533ea71f,
  0x127f3d817b3d706f3d610b7192133cc0073ca7873e020b71571f3c843074f7533ea27b78d5177380002101ad10e09f00806c78e09f48831217470006a00206d30d3832135bf35c4ba0f134e1b958a1b831a26b00400000374b3221d25921d527c,
  0x12771d02791bf17509f59632e59232548e32458c31348831206a00207175139424938e23e38a2330a536b38421d5d03885ca37f5c63764bc3635c03643c83c43c23bf3be3b83b83ab3ab39432c7500a33dc6283c653469e30f6bd2b27747bb3e1,
  0x10073ca7533ea71f3c843074f5177380002101ad10e00809f7912295c536e38831f4c01075901cc3547233496f134d6dc0003bc3b43b02b31ad1441420a40a209f06d03927d79074300400000374b0a17393220b227c00a1767002751d82731d7,
  0x135a11c3561113500fb0a536b38421d5d03884cc3874c637e4c23754bc3635c03643c83c43c23bf3be3b83bd3b23b83ab3b73a63b53a03b139a3ab3940a33dc6283c632c7502b27747bb3e117b3d753469e30f6bd7873e01453d103b3d02133cc,
  0x14bb35c4b93535be2135bc20838230c38030348609548408c17200617108216f0814812fa37d1fd5b934a4b40db34874c13f77e1417031756c207175117977817778827d79006c78e27b78d03800103d2ed46476503778b14370c394249360127,
  0x14af0cd1aa7811777883c23bf3be3b83bd3b23b139a3ab3940a33dc6283c630f6bd2b27747bb3e117b3d706f3d610b7190073ca7873e020b71571f3c87533ea09f7915177380002101ad10e00827c79204f13c0054532bb13b70834f0f134d0e6,
  0x117200617977848e3241710b816f0b727b1db38a23349232d59632e5c637a38e23e4c310f06a0025ca38332374b06d7024c711a00200017572232773500573b0712f53211053150d93771f24c136f4b534b5b33430a000347b75b0a53463430d0,
  0x132d30e1ad0a579573703d6ce3490db3430d04b534b4af3420a00033b139a3ab39414370c2af4410a33dc6283c632c7507bb3e153469e30f6bd7873e01453d12133cc0073ca7533ea71f3c843074f5177380001ad1aa10e09e0700080a47940b0,
  0x16bd2b27747bb3e117b3d706f3d610b7192133cc0073ca7873e020b71571f3c843074f7533ea51773800021010e0081ad79600924740b23f40724140824340924540a1427853420cf4ae3463ab3946283c67bb3e17873e02493d203d473000752,
  0x138332374b4c711a00200032773500573b3211053150d91aa7941794261757220712f547b75b3771f23430d04c136f4b534b5b33434af3420a000309f79127c7920a57953c23bf3be3b83bd3b23b139a3ab39432c7500a33dc6283c653469e30f,
  0x139a3ab3946283c62b27747bb3e117b3d706f3d67873e052273210b7197533df2133cc0073ca20b71571f3c800047a2101ab10e06c0080a17970061730b01710b816f0b748e32449232d06a00206d70217773938a2335c637a38e23e4c310f5ca,
  0x11d82731d738a23349232d59632e5c637a38e23e4c310f5ca38332374b4c711a00200006a00232773500573b0712f532110531b0ef3190e43150d93771f24c136f4bb35d4b93544b534b5b33433c23bf3be3b83bd3b23b83ab3b73a63b53a03b1,
  0x108400078638537c06c17579813220c00820f13852126051d25741c01641801110600410d02342027031c0f94bc3685c121d38531248909f17400617942627c75f10901c41f26927b1db2771d01730b059232548e3241770bb1710b816f0b7275,
  0x179838e23e38a23338421d5ca37f5c63765c03643c23bf3be3b83b83ab6283c606a0022b27747bb3e127f3d806f3d67873e02493d21453d103b3d034378500075238237c31b31530e14209f06c03c0707992fe07000206b31206f3d648909f481,
  0x106c00803c79a1732460095572bc24540624340524140403800114074c03778b13f73d23f6ac3491a834f1ba35a1dd3561d43501c25852f958b30b27c00a48008648609827741e27941f27b42027541d27341c59632e59232558c313176700175,
  0x13b83b83ab3b73a63b139a3ab3940a33dc6283c61aa7802b27747bb3e117b3d746476532c7503437857873e02493d21453d103b3d052273253469e30f6bd7533df2133cc0073ca10b71971f3c843074f20b7151ad79651773800021014210e0a4,
  0x119223f1915692e70360010392e83610c71780061770c51730c21710c116f0c04996de07079917579838321337d1fd5bf35c5b934a4ba0ef4b40d931a26b31473b00400000374b32210f38421d4c23755c036409e0030a179747b75b3c83c43be,
  0x17802b27747bb3e117b3d77873e030f6bd7533df0073ca17947171f3c81ad79651773800021017410e0a406c03d00807179c6cc1770a148931a31c0f938421d4bc3635c03640003b92b31ab17a17817407109f79b009247196245194243193241,
  0x127c77827b42517800617b3d717707c7873e02493d230f6bd7533df0073ca17307a17107916f07871f3e847a7975177380002101ab17410e06c06b0080a179d00617707c17307a17107916f07847a7970a000309f79b3b83ab0a33dc6283c61aa,
  0x136409e0030a179d3c83c43b83ab0a33dc6283c606a0021aa7802b27747bb3e127f3d806f3d67873e07533df1ad79671f3c807179c00036021010e0a406c03d00817479e00924740b23f40724140824340924540a14278503d47107042634207e,
  0x13c83c43b83ab3ab3940a33dc6283c61aa7802b27747bb3e106f3d64647657873e01453d17533df71f3c81ad79600021014210e0a400806c79f00a27d1e627741e27b42027541d27341c2791bf59c33717670058c31339424938421d5d03885c0,
  0x103c3607a219624600924519424319324119223f19100032d2485687a100514104313f05713d05613b05544c2ad4552c900035134814414203d7a021d3853125c036406a00209e0030716de0a17974980c348909f47b07b17479e3612ed03c79a,
  0x117610e09f07006d03c0080051427a42aa5501652460092451785582c645505814000513f05013d04f24116f13b04724316923f1674532bb5572bc4512b25552b300035134e34c3483152481441420397a32eb03a0010372e70392e8000569465,
  0x17a31aa7800a575c3c83c43ab3941b13dd6283c62b27747bb3e127f3d806f3d631a26b32c7503437857873e02493d21453d103b3d052273253469e30f6bd7533df2133cc0073ca1ad79671f3c843074f20b71551773800035134e34c348315210,
  0x120b71571f3c843074f1ad79651773800048d48827627427221017217016e10e0a007000803c7a640b24600923f40724140824340924540a2493d200075203c1437a51735572ba45205013e6c944d2a85501652467621410584542c1036001039,
  0x14bc36306c79f09e0031aa7800a575c3c83c43c23bf3be3b83bd3b23b83ab3b73a63b53a03b139a3ab3941b13dd0a33dc6283c62b27747bb3e127f3d806f3d632c7503437851437a57873e052273253469e30f6bd10b7197533df2133cc0073ca,
  0x13501c234f1ba3491a827c00a27b1b85852fb58b30d37d1fd3832135b934a5bf35c4b40d94ba0ef10771631473b31a26b3211050040002791bf4c136e00374b58c3171770a15c422932611a32210f38421d31c0f938831e4c637e4c23755c0364,
  0x106d32706b2f738b11437c0dc1ae0071ab0cd1a90cc1a70cb1a50ca1a30c94c337d4b434f4ae34600048f4803bf3b03aa30e1b01ac07006e0a57aa13820e00852126220d3f03190e44b93535bc2083803045881b134c7a410800410d02842527c,
  0x148c0a848909f48108451773800021010e0700081757ac7970a000309f3645c121d3b83ab3853120a33dc6283c606a0021aa7802b27747bb3e106f3d67873e07533df48909f47b07b1ad79671f3c807146300027821017510e0a400806c7ab002,
  0x10a57aa3c23bf3be3b83bd3b23b83ab3b73a63b139a3ab3941b13dd0a33dc6283c627541927741a2734182b27747bb3e127f3d806f3d67873e01453d152273230f6bd7533df2133cc0073ca17309e17108216f08120b71571f3c81ad79648e0b1,
  0x127b1b803c7a658b30d3832135852fb5bf35c37d1fd4ba0ef5b934a31a26b4b40d900400031473500374b58c31732110532611a32210f38421d31c0f94c136e4c637e4c23755c03644bc36309e0030a13705c422938831e06c7ab27941b1aa780,
  0x100374b32210f4c237509e0033be3b83b73a63b139a0a33dc6283c61aa7802b27747bb3e117b3d77873e010b7197533df2133cc0073ca1ad7961757ac20b71571f3c800021010e0a407006d0080a07ad05a1427a04552c93491a83501c227c00a,
  0x13d030f6bd7533df0073ca1757ac20b71571f3c81ad79651773800021010e0a407000806d7ae77827d42627b42517800617309548730c3832135bf35c4ba0ef31a26b52273217708617108216f0814812fa37d1fd5b934a4b40d931473b004000,
  0x14203832133771f237d1fd3150d93812083892293211051767025bf35e5b33435b934c4b534b5bd3555c53704c136f0a07ad3c23bf3be3b83bd3b23b73a63b53a03b139a3ab3946283c61aa7802b27747bb3e127f3d87873e02493d21453d103b,
  0x10b203600103d6ce4930bb38a2335c637a4c310f32374b0397231436c738e23e5ca3834c711a32773500200000573b3551cc59131f10b71934319f34f1ba3491a834d1b127c00a58b30d57f2f25852fb58930427341c27541d27741e27941f27b,
  0x12ed46407603c7a514279f06d7ae32c75053469e7533df2133cc71f3c843074f1757ac00021010e0700080a47af18e24600924540614000524318513f73d55e2d43561d459232924118b23f18a13d06b13b06a5622dd45e2dc35a1dd59633248f,
  0x106f3d632c7507873e053469e30f6bd7533df2133cc0073ca1ad79671f3c843074f51773800021010e0080707b177827d42627b42517800617707c17307a17107916f09317b3d747a2ee48630900078638338137d37730e17407006b7b079e361,
  0x106c00206b7b039512a3760d13850fe3820f23800e737c0dc1ae0071ab0cd1a90cc1a70cb1a50ca1a30c94bd36b4ba3614b83584b434f4cd38f4ae3460a47af1757ac3c83c43b83ab3b73a63b53a03b139a3ab3941b13dd6283c67bb3e117b3d7,
  0x117607106d7b507c47a6de4980c50003c93aa32d30e2b30a40a20711777b431538531a00007106d4897b30071ab0cd1a90cc1a70cb1a50ca1a30c91af4744ae3460003aa30e1b01ac0710a57b277827d42627b4251786cc1770c5489315499339,
  0x13c83c43ab3941b13dd0a33dc6283c62b27747bb3e132c7507873e053469e30f6bd7533df2133cc0073ca71f3c81ad79643074f51773800021000810e7b60a33501c227c77827b4251786cc1754632791bf58c3173843194897b317b3d7000786,
  0x13ab3940a33dc6283c67bb3e117b3d77873ed1757b70002b31ad1760a40714997b80c34996de3c83c43ab3940a33dc6283c67bb3e17873ed47b07b0002b30a40711757b76de4980c347b07b17479c03c7a514279f06d7b51777b40a57b20707b1,
  0x10c21710c116f0c04997b85687a14647652493d21453d17533ea1ac78017b3d77873ed1757b700032d3151aa1761420a40712b37b900309f3640a13425c121d4ae0d038531a34207e4886ed17800617307a17107916f07847a6de3c83c43b83ab,
  0x16253b032027f6273b13542d00063c762939438832103a3cd71e3df3aa34506e3d37523e00a23d97863e17ba3dd1b00071a90cc1a70cb1a50ca1a30c962b3ac6213a761f39c61d39661b3950001ae1ac1aa4af7ba7a23610c703d471178006173,
  0x17b962b3ac6213a761f39c61d39661b39500062232d3151aa1761420710a47bd1031a80071a70e11a30d44c136f4b93544b534b0003bc3b43b01b01ae1ac1aa1a40a17bc1174c637e09e0030a134b4b40d50003c33b00a40a21a57bb3906233af,
  0x10006226287be0071a710d1a310b1a90f84c23754bc36309e0030a17bc1b13dd1a57bb7bb3d90a33453c23bf3be3b83bd3b23b83ab3b53a03b139a3ab3946283906253b06273b13542d038832103a3cd1ad3ea06e3d31af3ec7523e07867742b3,
  0x14bc36309e0030a17bc1b13dd7bb3d91a57bb0a33450a53464af7ba1af3ec1ad3ea7523e00003c33bf3bc3b93b43b03aa1aa7877bf3906253b06273b13542d038832103a3cd06e3d37523e07863e17ba3c662b3ac6213a761f39c61d39661b395,
  0x100627d1a817108216f08117308c5852fb4812fa48530337d1fd06c7005b934a2b277417b3d74b40db0007863b038538034927a1ad17609f0701747c103f14400514103c13f03b13d03a13b0390001424477c00071a710d1a310b1a90f84c2375,
  0x13b038234927a1ad17609f07006d7c300206d31e06b31248c0a848909f1747c13892293812085c536e5bd3534c01074b80e63542cd34c2b22b277406f3d645805c4500470007863bc3b43b038535734927a1ad17609f07003c03913b7c2778178,
  0x100513b7c234874c1453d12b277406f3d67533ea0007863bc3b63b43b038535b35727a1ad17614214009f07003c03913e7c408116e0061797781756c227d1a84812fa5852fb37d1fd5b934a1730951710942b277417b3d74b40db48730c000786,
  0x13d21453d12b27747bb3e17533ea0007863bc3b438527a2461ad1760a40a209f07003c03913f7c600206d31e06b31206f3d648c0a848909f0007863883850701757c509f48831217470006a00206d7c33832135bf35c4ba0f134e2bb45204f13c,
  0x15c03644bc3634c637e4cc3874c23750007863c93c33bf3bc3b93b63b43b027a2461ad1761420a40a207009f7c777e17977827d79006c7001757c53892295c536e4c01073542ce55c17f3b139a2440096283c61437a524340224140123f400249,
  0x15582c200075224624223e14213e13a03c0373517c942627c77800078627a0701797c800924540624340524140423f4031407c413f7c603800103d2ed46476503778b2493d21453d103b3d038421d3500fb35a11c3601273561112b27747533ea,
  0x113f73d23f6ac13b70835671d34f0f14bb35d3b73a66283c60360017bb3e10397237873e01453d103b3d003d2a44477c07533ea0003bf3b935434c3483422b327d2461ad1420a106b7ca3ff13c0052400091410582451782493d21453d14542c1,
  0x17802b27747bb3e127f3d817b3d706f3d64477c07877bf0003c93c33bf3bc3b93b63b43b03aa32d31527a2461aa1761420a47cc7021750a82b277448d31e0007863881760a107006d7cb21d3853135c036858d1c24bd0fb3517c924318555e2d4,
  0x17ca06a00206d7cb03600103972303d2a434f0f138922934d0e63490db3551073430d04bb35d5c53704b93544b534b4c136f4af3420a000309f7c71797c80717bd6233af32027f0063c771e4522493d21453d103b3d02af4417533ea0a33dc1ac,
  0x10fb13c0054bc36813b7085c121d3561113853134c237a58d1bf5c723327800a38b32427741748f0b01720062751d82731d71710b816f0b759632e49232d38e23e5ca3834c711c24116123f16035b74c5512a814104313f72444c7251756c227d,
  0x13460a40030a136809f3643b83ab3ab3945c121d0a33dc6283c62b27747bb3e17873d34863094802f706a00206d3154886cc3850fe3820f237c0dc0004bc4bb4b94b517a17817617407006e1af7cf0092431702451785572ba5582c245204f350,
  0x17c01433e22473e31773e427b3e51ab3e800071f7d238f3c83c44cc1286283c63602e87bb3e14647650380011437a57873e01453d103b3d07533ea03729d03d4733420cf00054a4af4460a51ad7d12ee47b07917000616f0931730833760d14ae,
  0x17c807147438b11437c0dc1ae7ba1ad7d14c337d4bd36b4ba3614b83584b434f4ae3460a47cc17b3d706f3d67877bf3c83c43c23bf3be3b83bd3b23b83ab3b73a63b53a03b139a3ab3946287be6233af31425b32027f32c29a54b76f0063c7447,
  0x138b11437c0dc1ae7ba1ab4720086bd30e7aa48e0b14810844c337d4b434f4ae3463be3b83b139a3ab3941b13dd6283c67bb3e106f3d67873e07533df0073ca71f7d25177380001ac0a50701757d300206d32706b2f748e0b14810841747cf179,
  0x128110901210701141925d31a0973200a93140850086bd30e7b048630948c31b4802f77873e07533df10f3cb0073ca71f7d251773800038938338137d37717717407006b7d542527a7c87873e07533df71f7d20000701797d400206d32706b2f7,
  0x106b7d539512a38f11f38b1143881083850fe3820f23800e737c0dc3760d11767cf1797d417b3d706f3d67873e053469e43074f7533df2133cc10f3cb71f7d20004cc4c64c24c14bc4bb4b94b54af1740701af7d602810c00410b01d41f26f425,
  0x10a57d84720086bd30e0cd4ae3463ab3946283c67bb3e17873e07533df0073ca71f7d25177380000a51ab7d702c10a00410702a10d02310903042a2924262894202773270bc3230b300875032d0c531d0a149333048f32749933948931506c002,
  0x15177380001ab0a44af7d97d31747d60714741ae7ba4bd36b4c337d4c73861ab7d74c03734ba3614b83584b434f4cd38f4ae3463c83c43c23bf3be3b83bd3b23b83ab3b73a63b53a03b139a3ab3946283c67bb3e17873e07533df71f7d20001ac,
  0x131530e0701777db00103972303d7a003778b1453d103b3d07533df71f7d200035b35735435134c3481427da0cd30f6bd00929c32c1254cc38709e0030a13423c83c43ab3940a33dc6283c67bb3e17873e043074f7533df10f3cb0073ca71f7d2,
  0x132e59232559c33752814852514306a0022107b632c75006d2fa27c00a00925348008627b42027341c27541d27741e27941f27f3d806f3d67873e053469e43074f7533df2133cc10f3cb0073ca71f7d24136bc00039538f38b38838538037c319,
  0x17533df10f3cb0073ca71f7d24136bc00037c31530e1ab17409f0704b97dc2ed46407603c7a51427da34d1b158930248408f3551cc59131d48c0aa32027d0040000032713491a83501c231c0a035a1dd3561d43601e65852f958c313488312596,
  0x11777db3180e33892295c536e4c06b95281485251432107b638421d38e23e38a2333942493812080092531797d45c03644bc3635ca37f5c63765d03885bd3533c83c43c23bf3be3b83bd3b23b83ab3b53a06283c62b27747bb3e117b3d77873e0,
  0x11740a40704b57df2ed46407603c7a57533df71f7d200036132d1437de0061770aa16f0a517309517109448d31e48730c17b3d77873e07533df71f7d200038838237c32117817406d7dd2fa48008217000616f0a517308c48d31e48530306c700,
  0x15ca37f4cc3875b934a5c63765d038830f0ce09e0031797d44af7d90a134b3c83c43c23bf3be3b83bd3b23b83ab3b73a63b139a0a33dc6283c62b27747bb3e127f3d806f3d67873e01453d103b3d07533df10f3cb0073ca71f7d24136bc0001ab,
  0x13832135bf35c4ba0ef31a26a41e01c10800410701610b01841d2613190e44b97dc3140d83892295c536e3201040040004c06b900327152814852514310d3f72107b638421d31c0f938e23e32c12537d1fd38a2333942490092535c03644bc363,
  0x14592cd13f73d03800103d7a003778b1437de3491a85852f948008634f1ba3551cc3501c235a1dd3561d43601e658b30b59131d27c00a48609848c0aa27b42027341c27541d27741e27941f58c31359632e59232559c33717670006a00206d7dd,
  0x109e00330f0ce0a136f59131d1437a54af7d94c010548c0aa3c23bf3be3b83bd3b23b83ab3b73a60a33dc6283c62b27747bb3e17873e01453d103b3d07533df10f3cb0073ca71f7d24136bc00038831427d1ab1770a406b03c3217e005f14074c,
  0x103800103778b35a1dd59632e38e23e5ca37f3561d459232538a2335c63763551cc3832135bf35c4ba0ef31a26a41e01d10a0041090121070114192583501c200400058c31300327152514310d3f738421d31c0f92107b65c03644bc363009253,
  0x10003141ab0a407006b03c1777e221d3853125c03684890a00a000331d0fa09f3633b83ab0a33dc6283c62b27747bb3e17873e07533df71f7d20001ab1770a406b4bc7e104f13c0054532bb13f73d34f1ba58b30b48609814105f13b05c4592cd,
  0x17e37e03892295c536e09e0030a136f3201044c06b94bc7e15281485251432107b600925330f0ce27c00a4af7d927b42027341c27541d27741e27941f3bd3b20a33dc6283c62b27747bb3e127f3d87873e07533df10f3cb0073ca71f7d24136bc,
  0x12107b620b7153211054c136f4930b73c23bf3be3b83bd3b26283c62b27747bb3e17873e07533df10f3cb0073ca71f7d20001ab0a106b00816f7e421d3857005c03643b83ab6283c62b27747bb3e17873e07533df71f7d200017617407006c09f,
  0x15622dd2471792451781410581437a55582c24542c12493d21453d17533df71f7d200035b35131c03c0377e50ae48e32438a2335c637a4c310f32372b10a00410903042a28b10771632611a0020004c638300527d5cb23e52814810d3f738f32d,
  0x11720065251431710b82736c51797d41437a52107b659632e49232d17b3d77873e02493d21453d103b3d07533df10f3cb71f7d200058d38238031c31417617416e07006b03c00838f7e606b13c00513b06a13f40224200924118b23f18a45e2dc,
  0x171f7d200035134831c31813e03c0367e72c655917924600924540623f16724116f45505814000513f0505552b313b0474512b22431705572bc13d04f4532bb0380010377e534f1ba58b30b48609535a1dd34d1b13501c258930227c70548408c,
  0x13a03b139a0a33dc6283c62b27747bb3e127f3d817b3d706f3d67873e02493d21453d103b3d07533df10f3cb0073ca71f7d24136bc0001ab1740a407003c06c7e86f94550581406c934c6f244d2a91437a50380012493d21453d103b3d07533df,
  0x10e438321337d1fd4bd6b916f7e45bd3554b93545bf35e5b934c4c136f0a000309f7e320b7151777e252814852514310d3f72107b634378500925330f0ce3150d94af7d91437a51797d44b57df06a0023c23bf3be3b83bd3b23b83ab3b73a63b5,
  0x14145852f94860944800821700061730b02771d048e32459232538a2335c637a4c310f32372b10a00410903010771642a28b32611a00200000527d4c63835cb23e38f7e632110527b1c02791bf58c31338421d5c036831d0fa2736c5381208319,
  0x17533df10f3cb0073ca71f7d200044d35117407006d03c0080a17e949e13a00513d04f4532ba5561702420092411615512a844c6c92471792451781410585582c24542c10367e713f73d23f6ac3561d434f1ba58b30b3501c23491a827c00a275,
  0x152514327b42027341c27541d27741e27941f38120838321337d1fd0a53461437a52107b61767025bd3555bf35e5b934c4c136f4af3421410433bd3b23b73a63b53a03b139a3ab3946283c62b27747bb3e127f3d87873e02493d21453d103b3d0,
  0x11ab17817406d00809f7ea1ba58b30d34e2ba45204f13c00513b0474512b155617055416924200924717931d0fa4bd6b91aa7801ad6f724116123f1602451785512a85582c20360010392a913f04234d1b13491a827c00a5893045852fb528148,
  0x11090121070114192580040001770aa00327116f0a532010410d3f731c0f948d31e3892295c536e4c06b95281485251432107b64bc3633bd3b23b83ab3b73a63b53a06283c62b27747bb3e117b3d77873e07533df10f3cb0073ca71f7d2000314,
  0x13dc6283c62b27747bb3e127f3d87873e02493d21453d103b3d07533df10f3cb0073ca71f7d24136bc0001ac17407003c7eb30c4860943832135bf35c4ba0ef17000617308c48530331a26a3812085bd3534b80e431826141e01d41c01810a004,
  0x10fa27b42027341c27541d27741e27941f38120837d1fd4bd6b91767025bd3555b934c4c136f0a000352814852514309f7ea2107b600925330f0ce3150d906c7e84af7d94b57df1797d41aa7800a57d81437a53bd3b23b83ab3b53a03b139a0a3,
  0x17bb3e106f3d67873e07533df71f7d200057f1ab1770a40704bc7ec00924340224140123f40013e6c92471792451781410585582c24542c10360010396f23491a85852fb44d7e934d1b15893043501c258c31738421d4890a027c00a5c036831d,
  0x16283c62b27747bb3e127f3d806f3d67873e01453d17533df10f3cb0073ca71f7d24136bc0001ab1771740a407003d1427ed00206b31206d2f238421d3771f25c03685b33434890a00a000331d0fa09f3633b83ab3ab3940a33dc6283c62b2774,
  0x106a00239424906d7ea5d038809e0030a136f4c06b95281485251432107b64bc7ec00925357e19f59d1e627c00a30f0ce3150d93422a43612ed27b42027341c27541d27741e27941f4af7d94b57df1797d44477c04647653c83c43bd3b20a33dc,
  0x10ce3150d927c00a4af7d94b57df1797d427b42027341c27541d27741e27941f3c83c43bd3b20a33dc6283c62b27747bb3e127f3d806f3d67873e053469e43074f7533df2133cc10f3cb0073ca71f7d24136bc0001ab1740a407003d1777ee337,
  0x13ab6283c62b27747bb3e17873e07533df71f7d20003141ab17617407000809f7ef33706a00239424906d7ea5d038809e0030a136f4c06b94bc7ec57e19f3422a444703d59d1e63612ed4640761427ed5281485251432107b632c75000925330f,
  0x137c31831417817617416e06b03d27d7f12ad44d0443491a85852f948008217000617308c4853025881b134c2b645104b17b3d77873e07533df71f7d200038037c31831427d17817617416e06b03d1437f070006d7ea38421d1797d45c03643b8,
  0x13d67873e07533df10f3cb0073ca71f7d24136bc0001ac0701747f230248408c5881b117200617108234c2b64812f945104a5841a814000513f05713d05613b0553487a04552c91437f03501c217b3d77873e01453d17533df71f7d200058d380,
  0x17025bd3554b93545b934c4c136f5b33430a000309f7ef1777ee03c7eb5281485251432107b60092533150d930f0ce4b57df4af7d91aa7800a57d81797d43bd3b23b83ab3b73a63b53a03b139a3ab3940a33dc6283c62b27747bb3e117b3d706f,
  0x13ab0a33dc6283c67bb3e17873e07533df10f3cb0073ca71f7d24136bc0001ab0a45c07f35561427c04462a43431f01700061737052b04532736c527d7f116f7e43190e43832135bf35e58c31338421d5c036806a00238120837d1fd4bd6b906d,
  0x17873e02493d27533df71f7d20004651ac4c17f500206d31e06b3120717b748c0a848909f2b277406f3d67873e07533df71f7d20003883850a41757f46b95281485251432107b60092534bc3684c136f30f0ce0a00034af7d909f3643bd3b23b8,
  0x13437851437a503d47117800617309e17109d16f09c1777b448931a0707f21757f430f0ce38922938421d32c1254af7d95c536e5c03644cc3871aa78009e0030a57d80a136f3c83c43bd3b23b83ab3ab3940a33dc6283c62b27747bb3e117b3d7,
  0x12107b600925330f0ce38421d4af7d95c07f31aa7804c17f50a57d84647653bd3b23b83ab3ab3940a33dc6283c62b27747bb3e117b3d77873e01453d17533df10f3cb0073ca71f7d24136bc0001ac1761427f60c73607a24996de5687a147b07e,
  0x13e117b3d77873e053469e43074f7533df2133cc10f3cb0073ca71f7d24136bc0001ac1767f778534207e03d47117800617309e17109d16f09c47a2f548931a0707f21757f43892293771f25c53705b33430a000309f3634bd6b9528148525143,
  0x100617309e17109d16f09c48931a0707f21757f43892295c53700a000309f3634bd6b94c17f546407603c7a51427f65281485251432107b632c75000925330f0ce38421d4af7d95c07f31aa7800a57d83bd3b23b83ab0a33dc6283c62b27747bb,
  0x11485251432107b632c75000925330f0ce4af7d938421d5c07f31aa7800a57d81767f73c83c43bd3b23b83ab3ab3940a33dc6283c62b27747bb3e106f3d67873e053469e43074f7533df2133cc10f3cb0073ca71f7d24136bc0001ac7f8471178,
  0x13b83b53a00a33dc6283c67bb3e17873e01453d103b3d07533df71f7d20003481400a403c00910d7fa7c04462a414346f00034834200903d7f96b94c136e4bc36309e0030a13705c422938831e06c00206b31248c0a848909f1747f20717b4528,
  0x114003713e7fc2803211ca27a45242502724717931d2784200222af4411ac7f87bb3e17873e07533df71f7d20005905591aa17614200910b7fb00513b4b413f4b613d4b524775432328a31826531425c42602d41d0194190141437a51ac7f83be,
  0x124340224140123f40013e7fc1437a52493d27533df71f7d200034e34c34824414003c0372467fd04713a00513d04f4532ba4512b155617055416924200924116123f1605512a844c6c92493d21453d17533df71f7d200034e34c348246244142,
  0x13551073430d00717b748c0a848909f47b07b4bb35d4b93544b534b4c136f4af3421ac7f83bd3b23b83ab3b73a63b53a03b139a3ab3946283c62b27747bb3e106f3d67873e01453d103b3d07533df10f3cb71f7d24136bc0001750a40a17fe009,
  0x180100410902110702042127831c1792467fd10b7fb59131d10d7fa2451781410585582c24542c10360010397231437a503d7f917707d30e2530087223500fb4bc3681ab7f35c121d38531206a00206d31e3892295c537034f0f134d0e63490db,
  0x100410b02210902110702010f3cb71f7d200010c4208044b613e00513d4b51453d17533df71f7d200024614214013a10d80371452514321079632c7502af4411ac7f87bb3e17873e053469e43074f7533df2133cc10f3cb71f7d20001aa0a4008,
  0x13a03b139a3ab3940a33dc6283c62b27747bb3e127f3d87873e01453d103b3d07533df71f7d24136bc00058d3542782762742721760a409f06d0091428066b95281485251432107961aa8011ac7f810f3cb0073ca71f7d20004c04bd0a4008805,
  0x12a13430d04af34110c8045b21f24212783762f231c1c057e19d13b05c27a00a4592cd27d79003800103778b03d2ed3500fb35a11c36012735611130e2534bc3634c637e4cc3874c23754647651ac7f83c83c43c23bf3be3b83bd3b23b83ab3b5,
  0x158c31706c00206b3120717b738421d5c03644bc36309e0030a17fe27741a27541927341848c0a848909f47b07b1ac7f83bd3b23b83ab0a33dc6283c62b27747bb3e106f3d67873e07533df71f7d24136bc0001750a480705f14080324715e54b,
  0x10392e84477c04647653611281437a53420cf4cd38f03d4734ae3460a48071ac7f83c83c43ab3946283c67bb3e17873e01453d103b3d07533df71f7d200017580846f03c7a514280617707d30e2530088053551074c136e5c422938831e2791bf,
  0x12b27747bb3e117b3d77873e07533df71f7d200038517607180a2e803800103729d3611283420cf4cd38f4477c04647651437a503d4734ae3461ac7f83c83c43ab3946283c67bb3e17873e01453d103b3d07533df71f7d20000a580900103729d,
  0x13b23b83ab3b73a63b53a03b139a3ab3940a33dc6283c62b27747bb3e17873e01453d103b3d07533df71f7d24136bc00014210d09f03c00917680b6ed17800617309e17109d16f09c48931a0a58091758081ac7f83b83ab3ab3940a33dc6283c6,
  0x14b413a80324715e54b2a13430d04af3415b21f23762f257e19d27a7c413f77e14170327d79006c7001797d403800107180a03778b38421d3500fb35a11c35611130e2535c03644bc3634c637e4c23750a58091758081ac7f83c23bf3be3b83bd,
  0x111139424932d29c4bc3634c637e4c23755d03880a58091ac7f83c83c43c23bf3be3b83bd3b23b83ab3b53a03b139a0a33dc6283c62b27747bb3e127f3d806f3d67873e01453d103b3d043074f7533df10f3cb71f7d200014209f03c00910d80c,
  0x13b53a03b139a0a33dc6283c62b27747bb3e127f3d806f3d67873e01453d17533df71f7d200032c14209f07003917780d79006c00227c00a06b33627b4204990c427341c27541d27741e27941f07147017680b03800103778b3500fb35a11c356,
  0x17bb3e117b3d77873e01453d103b3d053469e43074f7533df2133cc10f3cb71f7d24136bc00038832c31c14209f03c07080e3885d124939533606a00206d79027c00a27b4204990c427341c27541d27741e27941f0a58091ac7f83c83c43bd3b2,
  0x106c70017780d03800103778b30e25338421d3500fb35a11c1ab1253561110087505c03644bc3634c637e4cc3874c23751797d40a58091758081ac7f83c83c43c23bf3be3b83bd3b23b83ab3b73a63b53a03b139a3ab3940a33dc6283c62b2774,
  0x13cb71f7d200014203c0094c180f35c4ba0f15be21334e2bb38277245204f13c00513b70834d0e64b93535bc2083806d837d1fd5b934a24715e54b2a13430d04af3415b21f23762f258d1c057e19d4b40db27a7c434874c13f77e14170327d790,
  0x13c62b27747bb3e117b3d77873e07533df71f7d200035400907181047017680a07080e38922931d27842080410d80c5c536e38421d5c036409e00332d29c0a136f0a58093bd3b23b83ab0a33dc6283c62b27747bb3e17873e043074f7533df10f,
  0x17747bb3e106f3d67873e01453d103b3d07533df71f7d200017614203c00938481107e17800617307a17107916f07847a2f53771f23430d05b33434af3420a000309f3645c121d38580a1774700a58091758081ac7f83b83ab3ab3940a33dc628,
  0x10f14bb35d3500fb4bc36803600103972306a00234d0e63490db3430d006d7024b93544b534b4af3420a000309f3641797d40718103551074c180f5c121d0a58091758081ac7f83be3b83b83ab3b73a63b53a03b139a3ab3940a33dc6283c62b2,
  0x13c23bf3b53a03b139a3ab3946283c62b27747bb3e127f3d817b3d706f3d67873e043074f7533df10f3cb71f7d20003851aa17614213e0a107003c03731c8127fc13f72427d7ca24717924517831d27842080410d7fa1410585582c24542c134f,
  0x127b1c04c711c35b74c14104344c72527d1e659c3373942495d038c4cd1273612e65691952466d958c31332d29c38120837d1fd3490db3771f206a0020088015bd3555b934c4b534b5b33431797d406d7020a58091758082af4411ac7f83c83c4,
  0x13c83c43be3b83bd3b23b83ab3b53a03b139a3ab3946283c62b27747bb3e17873e043074f7533df10f3cb71f7d200058d1781761420a106b03c0371418130061734171710b816f0b727600a2751d82731d749232d59632e38e23e5ca3832791bf,
  0x143074f7533df10f3cb71f7d200017614203c0090a18142493953375d038c59d1e64cd1273612e656919532d29c0088054bc0fc3501c22467ca27c72544d04334d0e63490db3551073430d04b93544b534b4c136f4af3420a58091758081ac7f8,
  0x11ab7e806a0020397231797d406d70235510734d0e63490db3771f232d29c07180a3848114c136f4b93544b534b5b33430a58091758082af4411ac7f83c83c43bd3b23b53a03b139a3ab3946283c62b27747bb3e106f3d67873e01453d103b3d0,
  0x17747bb3e17873e01453d103b3d043074f7533df10f3cb71f7d24136bc00014203c00917681533759d1e627c7243942495d038c4cd1273612e65691952466d913e81231d27842080410d7fa14181338120837d1fd58c3135bd3555b934c036001,
  0x17d407180a03800103778b35a11c3561113500fb4cc3874c637e4c23754bc36309e0030a181438481135510732d29c4c180f30e2530a58091758081ac7f83c83c43c23bf3be3b83bd3b23b83ab3b73a63b53a03b139a3ab3940a33dc6283c62b2,
  0x17873e01453d103b3d07533df71f7d200032c17714207003c09f81677224715e38321354b2a15bf35c3430d04af3414ba0f15b21f23762f234e2bb57e19d45204f34874c27a7c413c00513f77e13b05c27d7901417034592cd1ab12506c700179,
  0x13ab3940a33dc6283c62b27747bb3e127f3d806f3d67873e01453d103b3d043074f7533df10f3cb71f7d24136bc00014203c00981778b35a11c3561113500fb03600103980d4c637e4c23754bc3631ac7f83c23bf3be3b83b83ab6283c67bb3e1,
  0x106d2f134d0e63490db3771f24b93544b534b5b33433430d04af3420a000309f81627c00a27b42007147047a07d4990c435510727941f27741e27541d27341c17681532d29c4c180f30e2530a58091ac7f83c83c43be3b83b83ab3b53a03b139a,
  0x18081ac7f83c83c43bd3b23b83ab3ab3940a33dc6283c62b27747bb3e127f3d817b3d77873e053469e43074f7533df2133cc10f3cb0073ca71f7d251773800014203c81838c4cd1273612e65d12495691953953362467ca03600106a002039723,
  0x13d17533df71f7d200014281931758d1c24890a027c00a31d0fa3510fc27b42027941f27741e27541d27341c4bd8051767024c136f0a000309f7ea3150d91797d44b57df06c7e80716ee38421d5c07f31aa80130f6bd32c7500098170a5809175,
  0x100946f03c7a51428190a58091ac7f853469e43074f7533df2133cc10f3cb0073ca71f7d251773800081b00309f3870a13424cd1274ae0d03612ed3422a44647654477c003c8180a58091ac7f83c83c43ab3940a33dc6283c67bb3e17873e0145,
  0x170c30f6bd32c750
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ PEqualNP.Library.LRAT.FormulaSat formula :=
  PEqualNP.Library.LRAT.checkW_sound formula keys 12 certWords (by decide +kernel)

theorem lower (t : ℕ) (h : HasCircuitSize 7 f7 t) : 8 ≤ t := by
  by_contra hsmall
  have h7 : HasCircuitSize 7 f7 7 := by
    obtain ⟨C, fan, bound, eval⟩ := h
    exact ⟨C, fan, bound.trans (by omega), eval⟩
  have permuted7 : HasCircuitSize 7 permuted 7 :=
    Rename.relabel_size permutation f7 7 h7
  have h6 : HasCircuitSize 6 restricted6 6 :=
    gate_elim 6 permuted true 6 depends6 nonconstant6 permuted7
  have h5 : HasCircuitSize 5 restricted5 5 :=
    gate_elim 5 restricted6 true 5 depends5 nonconstant5 h6
  have h4 : HasCircuitSize 4 restricted4 4 :=
    gate_elim 4 restricted5 false 4 depends4 nonconstant4 h5
  rw [restricted_eq] at h4
  have floor : (5 : ℕ) ≤ 4 :=
    PEqualNP.Library.LRAT.LinkN.size_of_unsat2 4 4 core sampleRows sampleBound unsat 4 h4
  omega

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [6, 13]⟩], 14⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 f7 8 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_102453__k8

theorem PEqualNP.Outside.V_meta_102453__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357487990106613687585234804015104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357487990106613687585234804015104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_102453__k8.upper, PEqualNP.Outside.V_meta_102453__k8.lower⟩
