import Mathlib
import PEqualNP.Defs

-- Circuit normalization and cover checking adapted from lean/PEqualNP/Outside/L_meta_12038.lean
-- at ce3cdbef3ce942ba5c71d94160b347612a33f38d. Unused restriction helpers were omitted.

namespace PEqualNP.Outside.L_meta_114375

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

/-! ## Section 1: Self-contained circuit simplification, relabeling, and gate elimination -/

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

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

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp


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

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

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

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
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
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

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

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega


theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)


def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)


theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])


theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

/-! ## NOT-free circuits give NOT-free Runs (a copy of run_live with the NOT branch removed) -/


theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl

def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

inductive BT where
  | lf : BT
  | nd : BT → List ℕ → BT → BT

def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false

theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]

def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)

def BT.mem : BT → List ℕ → Bool
  | .lf, _ => false
  | .nd l k r, x => leqL x k || (if ltL x k then l.mem x else r.mem x)

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l k r => l.toList ++ k :: r.toList

theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .lf, x, h => by simp [BT.mem] at h
  | .nd l k r, x, hm => by
      simp only [BT.mem, Bool.or_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he))
      · split at hm
        · exact Or.inl (BT.mem_toList l x hm)
        · exact Or.inr (Or.inr (BT.mem_toList r x hm))

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩

/-- bit `i` is set when some wire differs at points `i` and `d + i` -/
def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)

/-- the union of the wires that are false at point `q` -/
def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]

theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pD.all fun dr => Nat.beq (Nat.land dr.2 (accD dr.1 ws)) dr.2

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)

/-- `pD` entries `(d, R)`: every bit `i` of `R` has `y i ≠ y (d + i)`, both inside the mask.
`pM` entries `(q, P)`: `y q` is false and every bit of `P` is a true point of `y`. -/
def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · simp only [distOK, List.all_eq_true]
    intro dr hdr
    apply land_of
    intro i hi
    have h12 := hp.1 dr hdr
    have hy : (y ^^^ (y >>> dr.1)).testBit i = true := land_sub h12.1 hi
    have hmx : (m ^^^ (m >>> dr.1)).testBit i = false := land_zero h12.2 hi
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hy hmx
    have hmm : m.testBit i = m.testBit (dr.1 + i) := by
      cases h1 : m.testBit i <;> cases h2 : m.testBit (dr.1 + i) <;> simp_all
    by_contra hc
    have hall : ∀ w ∈ ws, w.testBit i = w.testBit (dr.1 + i) := by
      intro w hw
      by_contra hne
      exact hc (accD_of dr.1 i ws w hw hne)
    have := run_bits h i (dr.1 + i) hmm hall
    rw [this] at hy; simp at hy
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen

/-- a bit map of tables: bit `k` of `actL pi w` is bit `pi[k]` of `w` (a symmetry of the target) -/
def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

/-- a successor not stored as it is may be stored up to the symmetry named by its hint -/
def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := via_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem

theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr


def rows : List ℕ := List.range 128
def mask : ℕ := 340282366920938463463374607431768211455
def target : ℕ := 312082571753683343087305506186523049984
def inputs : List ℕ := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def differences : List (ℕ × ℕ) := [(1, 42102380558034910014251262373022138368), (2, 21905335828559945831851971724394364928), (4, 5838178537288209206303970216509177856), (8, 177231035749585903424993608724037632), (16, 633826408706562074597969160896), (32, 10779982089028792966245056), (64, 2251799813685248)]
def comparisons : List (ℕ × ℕ) := [(51, 312082571753683343087305506186523049984), (79, 312082571753683343087305506186523049984), (83, 312082571753683343087305506186523049984), (99, 312082571753683343087305506186523049984), (117, 312082571753683343087305506186523049984), (122, 312082571753683343087305506186523049984), (124, 312082571753683343087305506186523049984)]
def states : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [3, 181483929024500513837294860457631285248, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [4, 181483929024500513837294860457631285248, 225972207345681573661799998709552949760, 256212605681647784254776175007449006272, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [4, 181483929024500513847133123963609712776, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [4, 225972207345681573661799998709552949760, 266888130918383108598146460916721434816, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)) [4, 226678370493636828579454842524563188224, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [4, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [4, 226854911280625642296618575572039106560, 317420335005887085503059685687325159116, 333558239887099822886811395153990843120, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [4, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf))) [4, 272225893536750770755942290686446927872, 312259113174508237060508463290328476394, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd BT.lf [5, 181483929024500513837294860457631285248, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 181483929024500513837294860457631285248, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [5, 181483929024500513847133123963609712776, 225972207345681573661799998709552949760, 256212605681647784254776175007449006272, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [5, 225972207345681573661799998709552949760, 226851449802204588149460533266538823680, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [5, 225972207345681573661799998709552949760, 226854911227806867299406846558816174080, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [5, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)))) [5, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 333558239887099822886811395153990843120, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 317420335005887085503059685687325159116, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 225972207345681573661799998709552949760, 226854911280625642308193003226131374240, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 225972207345681573661799998709552949760, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [5, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)) [5, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [5, 225972207345681573661799998709552949760, 266888130918383108598725182299426048200, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [5, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333605073238536159061409080885133312000, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [5, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163570304216634859817556508672000, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840] BT.lf))) [5, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885730321434664763392000, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd BT.lf [5, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885747683076145901793520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 226678370493636828579454842524563188224, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [5, 226678370493636828579493123705520302728, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [5, 226854897811838011747984670045220416000, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [5, 226854911280420121783587573987991923200, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 226854911280625642308868553478315747840, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [5, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf))))) [5, 226854911280625642308913590161794706080, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272221739762645505779352639919846588416, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893473368240759288215870579408896, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)) [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770769831603871357649088, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770642264173978897408, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340012367563459950816767505878320152576, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340017555661288736531006385881251577856, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840] BT.lf))) [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340017555740455242850807296927429820416, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340017555740455242869182263786844782336, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 226854911280625642308916404954512140970, 266888130918383108598146460916721434816, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 272225649197097519888855742061557629120, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)) [5, 226854911280625642308916404954512140970, 272225893533022386652381364176306618560, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 226854911280625642308916404954512140970, 272225893536750770770696308194153647296, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)))) [5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174624079928635746076935438991360, 340282366920937254556001736876302991360] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799904103137280, 340282366841710300967557013907638845440] BT.lf) [5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242633040378184335360, 340282366841710300967557013907638845440] BT.lf) [5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110551308906004480] (BT.nd BT.lf [5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967552791718563676160] BT.lf)) [5, 226854911280625642308916404954512140970, 317420335005887085503059685687325159116, 333558239887099822886811395153990843120, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [5, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 312259113174508237060508463290328476394, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [5, 272225893536750770770699685945414569164, 312259113174508237060508463290328476394, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 1324055902416102970602832153144197120, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf))) [6, 20016609818878733143819286079885803520, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd BT.lf [6, 181483929024500513837294860457631285248, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [6, 181483929024500513847133123963609712776, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 181483929024500513847133123963609712776, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [6, 225972207345681573661799998709552949760, 226851449802204588161758175001890652160, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [6, 225972207345681573661799998709552949760, 226854911227806867311704675938425896960, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)))))) [6, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)) [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463457177841264335301120] (BT.nd BT.lf [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360] BT.lf))) [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760] (BT.nd (BT.nd (BT.nd BT.lf [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 333558239887099822886811395153990843120, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 317420335005887085503059685687325159116, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885748406477874282560250, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [6, 226678370493636828579493123705520302728, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [6, 226851449802204588149460533266538823680, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [6, 226854897811838011748032520791272368640, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911227806867299406846558816174080, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)))) [6, 226854911280420121783635425464177175040, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280624836370667824584201994240, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 226854911280625642308193003226131374240, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)) [6, 226854911280625642308868553478315747840, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [6, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760] BT.lf))) [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272221739762645505794109810002268782592, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893473368240774045611126111076352, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)) [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440] BT.lf))))) [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463458817176542969381056] BT.lf) [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360] BT.lf) [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340017555740455242869239685558280454092, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 266888130918383108598725182299426048200, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272221739762645505779352639919846588416, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225649197097519889723810889935405248, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf))) [6, 226854911280625642308916404954512140970, 272225893473368240759288215870579408896, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893533022386653249446250161422528, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536749803644801389501042393088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360] BT.lf)))) [6, 226854911280625642308916404954512140970, 272225893536750770770642264173978897408, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 298914706628589081630572204175357173984, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 316361090283954203126519998193374129664, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 317592029723086423426461445002646913024, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 317596875718929614236386546313796255744, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 317596875792875899215266005800854749184, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320016523049840228582813821701911015616, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320264779743446726794566718537394602176, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757087146193848669259978298671296, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf))) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102058592523295752354167521280, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730314997890463083577536, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 332312069626002314208529409866989632000, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333605073238536159061409080885133312000, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163570304216634859817556508672000, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885730321434664763392000, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885747683076145901793520, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 336279044957162716816164006142081499136, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf))))))) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 336279044957162716833525647623219900656, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338956587013705648699562825169638566400, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958310992215733256734623301453785600, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018521156289246866304799866880, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360486575009111191104000, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 339841014953466429121393585973677260800, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 339841014953466429139768552833092222720, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340012367563459950816767505878320152576, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340017555661288736531006385881251577856, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840] BT.lf))) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340017555740455242850807296927429820416, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340017555740455242869182263786844782336, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174624079928635746076935438991360, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174624079928654192539534171832320, 340282366920937254556001736876302991360, 340282366920938463444927863358058659840] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340282366841710300967557013907638845440, 340282366920937254556001736876302991360] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882241552176467363758080, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242565486383758049280, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf)))) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340280636181727936371348842205308518400, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340281328477412147200780450666408574976, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282061496371899843708036095808634880, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282061496371899861069677576947036400, 340282366841710300967557013907638845440] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282346717757017603602038208415662080, 340282366841710300967557013907638845440] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282346717757017621977005067830624000, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366920937254556001736876302991360] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300966471911315320340480, 340282366841710300967557013907638845440] BT.lf))) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967485236693360967680, 340282366841710300967557013907638845440] (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366894529075946321998851447193600] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366905092830945764344654091780096] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366916277983298115063739244871680] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366916277983315476705220383273200] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920630182657006394122572922880] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920630182675381360981987884800] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920937254537554992802593505280] BT.lf))))) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863362353627135] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444928144828740468735] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463448617212172800570163] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463451076778049295177045] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463456502291012150927520] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463457177841264335301120] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463458817176542969381056] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463459627836845590629376] BT.lf))) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462221949813978624000] (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289239925614182400] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504835154739200] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302549842008473600] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830213195366400] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463370385242692059120] BT.lf)))) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366916276845521387341407558041600, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920628978472000006436736204800, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282061496370762066980297207275520000, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282346717755813418595649427378995200, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 339399662985994394816258201186809020245, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 324269079065835476947451096493802648563, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 333558239887099822886811395153990843120, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [6, 226854911280625642308916404954512140970, 317420335005887085503059685687325159116, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf))) [6, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 312259113174508237060508463290328476394, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd BT.lf [6, 272225893536750770770699685945414569164, 312259113174508237060508463290328476394, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 18446744073709551615, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [7, 18446744073709551615, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [7, 79228162495817593524129366015, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [7, 79228162495817593524129366015, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840] BT.lf) [7, 5192217631581220737344928932233215, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 5192217631581220737344928932233215, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)))))) [7, 1324055902416102970674609367438786815, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, 1324055902416102970674609367438786815, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 20016609818878733144904388672456953615, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 20016609818878733144904388672456953615, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 68056473384187692692674921486353642291, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [7, 68056473384187692692674921486353642291, 226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [7, 113427455640312821154458202477256070485, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 113427455640312821154458202477256070485, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 181483929024500513847133123963609712776, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf))) [7, 213510504734706486878980145839540838560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd BT.lf [7, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226851449802204588161758175001890652160, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [7, 226854911227806867311704675938425896960, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [7, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] BT.lf) [7, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)))) [7, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 271166648814817888394159998451463539712, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272221739762645505794109810002268782592, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893473368240774045611126111076352, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [7, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 317596875792875899232482966936316997358, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf))) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 319019586840962221640188233472310046720, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320260870308994712698952717649727979520, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757027492047969465424854248325120, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730301108577278172856320, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885748406477874282560250, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 336279044957162716834393729697276820732, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338953139004072225113288479380256849920, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf))))) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958310939602478784803873775702507520, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360474325031204914462720, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 339841014953466429139816404309288615850, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340017555740455242869239685558280454092, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340204481279619869170981983351330635760, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174624079928654192539534171832320, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf))) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340280636181727936389795492455457467050, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340281328477412147219227138445981764812, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282061496371899862154763612419256560, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282346717757017622048781186908552960, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf)))) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366894529075964768742923725089450, 340282366920938463444927863358058659840] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366905092830964211088726942338252, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366916277983316561807812701778160, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920630182675453138196265762560, 340282366920938463444927863358058659840] BT.lf)) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920937254556001736876302991360, 340282366920938463444927863358058659840] (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463444927863358058659840] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463457225692740531694250] BT.lf))) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463459685258617026301132] (BT.nd (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463462289504839197061360] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463463302830217473621760] (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463463374325961086402560] BT.lf)) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463463374607427473244160] (BT.nd (BT.nd BT.lf [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360] BT.lf) [7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760] (BT.nd BT.lf [8, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840] BT.lf))))))))

def chunk0 : List (List ℕ × List (ℕ × ℕ)) := [([3, 181483929024500513837294860457631285248, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([4, 181483929024500513837294860457631285248, 225972207345681573661799998709552949760, 256212605681647784254776175007449006272, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([4, 181483929024500513847133123963609712776, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([4, 225972207345681573661799998709552949760, 266888130918383108598146460916721434816, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([4, 226678370493636828579454842524563188224, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([4, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([4, 226854911280625642296618575572039106560, 317420335005887085503059685687325159116, 333558239887099822886811395153990843120, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([4, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK0 : chunk0.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk1 : List (List ℕ × List (ℕ × ℕ)) := [([4, 272225893536750770755942290686446927872, 312259113174508237060508463290328476394, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 181483929024500513837294860457631285248, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 181483929024500513837294860457631285248, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 181483929024500513847133123963609712776, 225972207345681573661799998709552949760, 256212605681647784254776175007449006272, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([5, 225972207345681573661799998709552949760, 226851449802204588149460533266538823680, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 226854911227806867299406846558816174080, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK1 : chunk1.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk2 : List (List ℕ × List (ℕ × ℕ)) := [([5, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 333558239887099822886811395153990843120, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 317420335005887085503059685687325159116, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 226854911280625642308193003226131374240, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 266888130918383108598725182299426048200, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([5, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333605073238536159061409080885133312000, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK2 : chunk2.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk3 : List (List ℕ × List (ℕ × ℕ)) := [([5, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163570304216634859817556508672000, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840], []), ([5, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885730321434664763392000, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885747683076145901793520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226678370493636828579454842524563188224, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226678370493636828579493123705520302728, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([5, 226854897811838011747984670045220416000, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280420121783587573987991923200, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308868553478315747840, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK3 : chunk3.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk4 : List (List ℕ × List (ℕ × ℕ)) := [([5, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308913590161794706080, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272221739762645505779352639919846588416, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893473368240759288215870579408896, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770769831603871357649088, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770642264173978897408, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK4 : chunk4.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk5 : List (List ℕ × List (ℕ × ℕ)) := [([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340012367563459950816767505878320152576, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340017555661288736531006385881251577856, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340017555740455242850807296927429820416, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340017555740455242869182263786844782336, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 266888130918383108598146460916721434816, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 272225649197097519888855742061557629120, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 272225893533022386652381364176306618560, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK5 : chunk5.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk6 : List (List ℕ × List (ℕ × ℕ)) := [([5, 226854911280625642308916404954512140970, 272225893536750770770696308194153647296, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 312041033378816173041809115865103264448, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174624079928635746076935438991360, 340282366920937254556001736876302991360], []), ([5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799904103137280, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242633040378184335360, 340282366841710300967557013907638845440], []), ([5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110551308906004480], []), ([5, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967552791718563676160], []), ([5, 226854911280625642308916404954512140970, 317420335005887085503059685687325159116, 333558239887099822886811395153990843120, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK6 : chunk6.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk7 : List (List ℕ × List (ℕ × ℕ)) := [([5, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 312259113174508237060508463290328476394, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([5, 272225893536750770770699685945414569164, 312259113174508237060508463290328476394, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 1324055902416102970602832153144197120, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 20016609818878733143819286079885803520, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 181483929024500513837294860457631285248, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 181483929024500513847133123963609712776, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 181483929024500513847133123963609712776, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 225972207345681573661799998709552949760, 226851449802204588161758175001890652160, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK7 : chunk7.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk8 : List (List ℕ × List (ℕ × ℕ)) := [([6, 225972207345681573661799998709552949760, 226854911227806867311704675938425896960, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 225972207345681573661799998709552949760, 226854911280625642296618575572039106560, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK8 : chunk8.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk9 : List (List ℕ × List (ℕ × ℕ)) := [([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463457177841264335301120], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 333558239887099822886811395153990843120, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 317420335005887085503059685687325159116, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 225972207345681573661799998709552949760, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885748406477874282560250, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK9 : chunk9.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk10 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226678370493636828579493123705520302728, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226851449802204588149460533266538823680, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854897811838011748032520791272368640, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911227806867299406846558816174080, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280420121783635425464177175040, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280624836370667824584201994240, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK10 : chunk10.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk11 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308193003226131374240, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308868553478315747840, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308868553478315747840, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272221739762645505794109810002268782592, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893473368240774045611126111076352, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK11 : chunk11.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk12 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770755942290686446927872, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463458817176542969381056], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK12 : chunk12.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk13 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 338958311018522360492699998064329424640, 340017555740455242869239685558280454092, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 266888130918383108598725182299426048200, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272221739762645505779352639919846588416, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225649197097519889723810889935405248, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893473368240759288215870579408896, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893533022386653249446250161422528, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK13 : chunk13.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk14 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536749803644801389501042393088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770769831603871357649088, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770642264173978897408, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 298914706628589081630572204175357173984, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK14 : chunk14.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk15 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 316361090283954203126519998193374129664, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 317592029723086423426461445002646913024, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 317596875718929614236386546313796255744, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 317596875792875899215266005800854749184, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320016523049840228582813821701911015616, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320264779743446726794566718537394602176, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757087146193848669259978298671296, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102058592523295752354167521280, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK15 : chunk15.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk16 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730314997890463083577536, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 332312069626002314208529409866989632000, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333605073238536159061409080885133312000, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163570304216634859817556508672000, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885730321434664763392000, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885747683076145901793520, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 336279044957162716816164006142081499136, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 336279044957162716833525647623219900656, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK16 : chunk16.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk17 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338956587013705648699562825169638566400, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958310992215733256734623301453785600, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018521156289246866304799866880, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360486575009111191104000, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 339841014953466429121393585973677260800, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 339841014953466429139768552833092222720, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340012367563459950816767505878320152576, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340017555661288736531006385881251577856, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK17 : chunk17.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk18 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340017555740455242850807296927429820416, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340017555740455242869182263786844782336, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174624079928635746076935438991360, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174624079928654192539534171832320, 340282366920937254556001736876302991360, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340282366841710300967557013907638845440, 340282366920937254556001736876302991360], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882241552176467363758080, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242565486383758049280, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK18 : chunk18.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk19 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340280636181727936371348842205308518400, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340281328477412147200780450666408574976, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282061496371899843708036095808634880, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282061496371899861069677576947036400, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282346717757017603602038208415662080, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282346717757017621977005067830624000, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366920937254556001736876302991360], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK19 : chunk19.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk20 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300966471911315320340480, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967485236693360967680, 340282366841710300967557013907638845440], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366894529075946321998851447193600], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366905092830945764344654091780096], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366916277983298115063739244871680], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366916277983315476705220383273200], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920630182657006394122572922880], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920630182675381360981987884800], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK20 : chunk20.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk21 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920937254537554992802593505280], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863362353627135], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444928144828740468735], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463448617212172800570163], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463451076778049295177045], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463456502291012150927520], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463457177841264335301120], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK21 : chunk21.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk22 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463458817176542969381056], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463459627836845590629376], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462221949813978624000], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289239925614182400], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504835154739200], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302549842008473600], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830213195366400], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK22 : chunk22.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk23 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463370385242692059120], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366916276845521387341407558041600, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920628978472000006436736204800, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282061496370762066980297207275520000, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282346717755813418595649427378995200, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 339399662985994394816258201186809020245, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 339955247227400367435325586293930393536, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK23 : chunk23.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk24 : List (List ℕ × List (ℕ × ℕ)) := [([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 324269079065835476947451096493802648563, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 333558239887099822886811395153990843120, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 226854911280625642308916404954512140970, 317420335005887085503059685687325159116, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 312259113174508237060508463290328476394, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([6, 272225893536750770770699685945414569164, 312259113174508237060508463290328476394, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 18446744073709551615, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([7, 18446744073709551615, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 79228162495817593524129366015, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK24 : chunk24.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk25 : List (List ℕ × List (ℕ × ℕ)) := [([7, 79228162495817593524129366015, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840], []), ([7, 5192217631581220737344928932233215, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 5192217631581220737344928932233215, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 1324055902416102970674609367438786815, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 1324055902416102970674609367438786815, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 20016609818878733144904388672456953615, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 20016609818878733144904388672456953615, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 68056473384187692692674921486353642291, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK25 : chunk25.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk26 : List (List ℕ × List (ℕ × ℕ)) := [([7, 68056473384187692692674921486353642291, 226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 113427455640312821154458202477256070485, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 113427455640312821154458202477256070485, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 181483929024500513847133123963609712776, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 213510504734706486878980145839540838560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 225972207345681573661799998709552949760, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226851449802204588161758175001890652160, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK26 : chunk26.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk27 : List (List ℕ × List (ℕ × ℕ)) := [([7, 226854911227806867311704675938425896960, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([7, 226854911280625642296618575572039106560, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 256212605681647784254776175007449006272, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 271166648814817888394159998451463539712, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272221739762645505794109810002268782592, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK27 : chunk27.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk28 : List (List ℕ × List (ℕ × ℕ)) := [([7, 226854911280625642308916404954512140970, 272225893473368240774045611126111076352, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([7, 226854911280625642308916404954512140970, 272225893536750770755942290686446927872, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 317596875792875899232482966936316997358, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 319019586840962221640188233472310046720, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320260870308994712698952717649727979520, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757027492047969465424854248325120, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK28 : chunk28.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk29 : List (List ℕ × List (ℕ × ℕ)) := [([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730301108577278172856320, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 333610163647978885748406477874282560250, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 336279044957162716834393729697276820732, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338953139004072225113288479380256849920, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958310939602478784803873775702507520, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360474325031204914462720, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK29 : chunk29.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk30 : List (List ℕ × List (ℕ × ℕ)) := [([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 339841014953466429139816404309288615850, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340017555740455242869239685558280454092, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340204481279619869170981983351330635760, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174624079928654192539534171832320, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882224190799899808235520, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340280636181727936389795492455457467050, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK30 : chunk30.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk31 : List (List ℕ × List (ℕ × ℕ)) := [([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340281328477412147219227138445981764812, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282061496371899862154763612419256560, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282346717757017622048781186908552960, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300949110269838224261120, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366894529075964768742923725089450, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366905092830964211088726942338252, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK31 : chunk31.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk32 : List (List ℕ × List (ℕ × ℕ)) := [([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366916277983316561807812701778160, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920630182675453138196265762560, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920937254556001736876302991360, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463444927863358058659840], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463457225692740531694250], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463459685258617026301132], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463462289504839197061360], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK32 : chunk32.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

def chunk33 : List (List ℕ × List (ℕ × ℕ)) := [([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463463302830217473621760], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463463374325961086402560], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840, 340282366920938463463374607427473244160], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463462289504839197061360], []), ([7, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463463302830217473621760], []), ([8, 226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840], [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunkOK33 : chunk33.all (fun kh => stepOK mask target differences comparisons [] states kh.1 kh.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : ∀ x, states.mem x = true → ∃ h, stepOK mask target differences comparisons [] states x h = true :=
  cover (p := stepOK mask target differences comparisons [] states) states (((((chunk0 ++ chunk1) ++ (chunk2 ++ chunk3)) ++ ((chunk4 ++ chunk5) ++ (chunk6 ++ chunk7))) ++ (((chunk8 ++ chunk9) ++ (chunk10 ++ chunk11)) ++ ((chunk12 ++ chunk13) ++ (chunk14 ++ (chunk15 ++ chunk16))))) ++ ((((chunk17 ++ chunk18) ++ (chunk19 ++ chunk20)) ++ ((chunk21 ++ chunk22) ++ (chunk23 ++ chunk24))) ++ (((chunk25 ++ chunk26) ++ (chunk27 ++ chunk28)) ++ ((chunk29 ++ chunk30) ++ (chunk31 ++ (chunk32 ++ chunk33)))))) (by decide +kernel) (all_app (all_app (all_app (all_app (all_app chunkOK0 chunkOK1) (all_app chunkOK2 chunkOK3)) (all_app (all_app chunkOK4 chunkOK5) (all_app chunkOK6 chunkOK7))) (all_app (all_app (all_app chunkOK8 chunkOK9) (all_app chunkOK10 chunkOK11)) (all_app (all_app chunkOK12 chunkOK13) (all_app chunkOK14 (all_app chunkOK15 chunkOK16))))) (all_app (all_app (all_app (all_app chunkOK17 chunkOK18) (all_app chunkOK19 chunkOK20)) (all_app (all_app chunkOK21 chunkOK22) (all_app chunkOK23 chunkOK24))) (all_app (all_app (all_app chunkOK25 chunkOK26) (all_app chunkOK27 chunkOK28)) (all_app (all_app chunkOK29 chunkOK30) (all_app chunkOK31 (all_app chunkOK32 chunkOK33))))))

def idx (x : Fin 7 → Bool) : ℕ :=
  (if x 0 then 2 ^ 0 else 0) + (if x 1 then 2 ^ 1 else 0) + (if x 2 then 2 ^ 2 else 0) +
  (if x 3 then 2 ^ 3 else 0) + (if x 4 then 2 ^ 4 else 0) + (if x 5 then 2 ^ 5 else 0) +
  (if x 6 then 2 ^ 6 else 0)

theorem idx_eq (x : Fin 7 → Bool) : (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) = idx x := by
  simp [Fin.sum_univ_succ, idx]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ s, HasCircuitSize 7 (fun x => Nat.testBit 312082571753683343087305506186523049984 (idx x)) s → 9 ≤ s :=
  lb_cert _ rows mask target inputs differences comparisons [] states 8 9 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
    covered (by decide +kernel)

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 6]⟩,
    ⟨.or, [10, 2]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [13, 14]⟩], 15⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = Nat.testBit 312082571753683343087305506186523049984 (idx x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_114375

open PEqualNP.Outside.L_meta_114375 in
theorem PEqualNP.Outside.L_meta_114375 :
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082571753683343087305506186523049984 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082571753683343087305506186523049984 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  simp only [idx_eq] at hs ⊢
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.Monotone2],
    le_trans (by decide) (lower s hs), witness_correct⟩
