import Mathlib
import PEqualNP.Defs

-- L-meta-115634: written by our generic row engine (fparse + row_engine). Lower half: a certified frontier search
-- (k-sandhu merged L-meta-927 Run machinery, as packaged in our lb kit); upper half: an explicit circuit.
namespace PEqualNP.Outside.L_meta_115634_aux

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

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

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

/-! ## Section 2: Self-contained Run, Reach, NatRun, and barrier checker -/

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

/-! ## Family 1: a certified frontier search (Run states closed under the moves of `next`) -/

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

def L_ : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
def M_ : ℕ := 4294967295
def Y_ : ℕ := 2147483649
def XS_ : List ℕ := [2863311530,3435973836,4042322160,4278255360,4294901760]
def PD_ : List (ℕ × ℕ) := [(1,1073741825),(2,536870913),(4,134217729),(8,8388609),(16,32769)]
def PM_ : List (ℕ × ℕ) := [(1,2147483649),(2,2147483649),(3,2147483649),(4,2147483649),(5,2147483649),(6,2147483649),(7,2147483649),(8,2147483649),(9,2147483649),(10,2147483649),(11,2147483649),(12,2147483649),(13,2147483649),(14,2147483649),(15,2147483649),(16,2147483649),(17,2147483649),(18,2147483649),(19,2147483649),(20,2147483649),(21,2147483649),(22,2147483649),(23,2147483649),(24,2147483649),(25,2147483649),(26,2147483649),(27,2147483649),(28,2147483649),(29,2147483649),(30,2147483649)]

def G_ : List (List ℕ) := [[31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],[0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31],[31,30,29,28,27,26,25,24,15,14,13,12,11,10,9,8,23,22,21,20,19,18,17,16,7,6,5,4,3,2,1,0],[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31],[31,30,29,28,23,22,21,20,27,26,25,24,19,18,17,16,15,14,13,12,7,6,5,4,11,10,9,8,3,2,1,0],[0,1,2,3,8,9,10,11,16,17,18,19,24,25,26,27,4,5,6,7,12,13,14,15,20,21,22,23,28,29,30,31],[31,30,29,28,23,22,21,20,15,14,13,12,7,6,5,4,27,26,25,24,19,18,17,16,11,10,9,8,3,2,1,0],[0,1,2,3,16,17,18,19,4,5,6,7,20,21,22,23,8,9,10,11,24,25,26,27,12,13,14,15,28,29,30,31],[31,30,29,28,15,14,13,12,27,26,25,24,11,10,9,8,23,22,21,20,7,6,5,4,19,18,17,16,3,2,1,0],[0,1,2,3,16,17,18,19,8,9,10,11,24,25,26,27,4,5,6,7,20,21,22,23,12,13,14,15,28,29,30,31],[31,30,29,28,15,14,13,12,23,22,21,20,7,6,5,4,27,26,25,24,11,10,9,8,19,18,17,16,3,2,1,0],[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31],[31,30,27,26,29,28,25,24,23,22,19,18,21,20,17,16,15,14,11,10,13,12,9,8,7,6,3,2,5,4,1,0],[0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31],[31,30,27,26,29,28,25,24,15,14,11,10,13,12,9,8,23,22,19,18,21,20,17,16,7,6,3,2,5,4,1,0],[0,1,4,5,8,9,12,13,2,3,6,7,10,11,14,15,16,17,20,21,24,25,28,29,18,19,22,23,26,27,30,31],[31,30,27,26,23,22,19,18,29,28,25,24,21,20,17,16,15,14,11,10,7,6,3,2,13,12,9,8,5,4,1,0],[0,1,4,5,8,9,12,13,16,17,20,21,24,25,28,29,2,3,6,7,10,11,14,15,18,19,22,23,26,27,30,31],[31,30,27,26,23,22,19,18,15,14,11,10,7,6,3,2,29,28,25,24,21,20,17,16,13,12,9,8,5,4,1,0],[0,1,4,5,16,17,20,21,2,3,6,7,18,19,22,23,8,9,12,13,24,25,28,29,10,11,14,15,26,27,30,31],[31,30,27,26,15,14,11,10,29,28,25,24,13,12,9,8,23,22,19,18,7,6,3,2,21,20,17,16,5,4,1,0],[0,1,4,5,16,17,20,21,8,9,12,13,24,25,28,29,2,3,6,7,18,19,22,23,10,11,14,15,26,27,30,31],[31,30,27,26,15,14,11,10,23,22,19,18,7,6,3,2,29,28,25,24,13,12,9,8,21,20,17,16,5,4,1,0],[0,1,8,9,2,3,10,11,4,5,12,13,6,7,14,15,16,17,24,25,18,19,26,27,20,21,28,29,22,23,30,31],[31,30,23,22,29,28,21,20,27,26,19,18,25,24,17,16,15,14,7,6,13,12,5,4,11,10,3,2,9,8,1,0],[0,1,8,9,2,3,10,11,16,17,24,25,18,19,26,27,4,5,12,13,6,7,14,15,20,21,28,29,22,23,30,31],[31,30,23,22,29,28,21,20,15,14,7,6,13,12,5,4,27,26,19,18,25,24,17,16,11,10,3,2,9,8,1,0],[0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15,16,17,24,25,20,21,28,29,18,19,26,27,22,23,30,31],[31,30,23,22,27,26,19,18,29,28,21,20,25,24,17,16,15,14,7,6,11,10,3,2,13,12,5,4,9,8,1,0],[0,1,8,9,4,5,12,13,16,17,24,25,20,21,28,29,2,3,10,11,6,7,14,15,18,19,26,27,22,23,30,31],[31,30,23,22,27,26,19,18,15,14,7,6,11,10,3,2,29,28,21,20,25,24,17,16,13,12,5,4,9,8,1,0],[0,1,8,9,16,17,24,25,2,3,10,11,18,19,26,27,4,5,12,13,20,21,28,29,6,7,14,15,22,23,30,31],[31,30,23,22,15,14,7,6,29,28,21,20,13,12,5,4,27,26,19,18,11,10,3,2,25,24,17,16,9,8,1,0],[0,1,8,9,16,17,24,25,4,5,12,13,20,21,28,29,2,3,10,11,18,19,26,27,6,7,14,15,22,23,30,31],[31,30,23,22,15,14,7,6,27,26,19,18,11,10,3,2,29,28,21,20,13,12,5,4,25,24,17,16,9,8,1,0],[0,1,16,17,2,3,18,19,4,5,20,21,6,7,22,23,8,9,24,25,10,11,26,27,12,13,28,29,14,15,30,31],[31,30,15,14,29,28,13,12,27,26,11,10,25,24,9,8,23,22,7,6,21,20,5,4,19,18,3,2,17,16,1,0],[0,1,16,17,2,3,18,19,8,9,24,25,10,11,26,27,4,5,20,21,6,7,22,23,12,13,28,29,14,15,30,31],[31,30,15,14,29,28,13,12,23,22,7,6,21,20,5,4,27,26,11,10,25,24,9,8,19,18,3,2,17,16,1,0],[0,1,16,17,4,5,20,21,2,3,18,19,6,7,22,23,8,9,24,25,12,13,28,29,10,11,26,27,14,15,30,31],[31,30,15,14,27,26,11,10,29,28,13,12,25,24,9,8,23,22,7,6,19,18,3,2,21,20,5,4,17,16,1,0],[0,1,16,17,4,5,20,21,8,9,24,25,12,13,28,29,2,3,18,19,6,7,22,23,10,11,26,27,14,15,30,31],[31,30,15,14,27,26,11,10,23,22,7,6,19,18,3,2,29,28,13,12,25,24,9,8,21,20,5,4,17,16,1,0],[0,1,16,17,8,9,24,25,2,3,18,19,10,11,26,27,4,5,20,21,12,13,28,29,6,7,22,23,14,15,30,31],[31,30,15,14,23,22,7,6,29,28,13,12,21,20,5,4,27,26,11,10,19,18,3,2,25,24,9,8,17,16,1,0],[0,1,16,17,8,9,24,25,4,5,20,21,12,13,28,29,2,3,18,19,10,11,26,27,6,7,22,23,14,15,30,31],[31,30,15,14,23,22,7,6,27,26,11,10,19,18,3,2,29,28,13,12,21,20,5,4,25,24,9,8,17,16,1,0],[0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15,16,18,17,19,20,22,21,23,24,26,25,27,28,30,29,31],[31,29,30,28,27,25,26,24,23,21,22,20,19,17,18,16,15,13,14,12,11,9,10,8,7,5,6,4,3,1,2,0],[0,2,1,3,4,6,5,7,16,18,17,19,20,22,21,23,8,10,9,11,12,14,13,15,24,26,25,27,28,30,29,31],[31,29,30,28,27,25,26,24,15,13,14,12,11,9,10,8,23,21,22,20,19,17,18,16,7,5,6,4,3,1,2,0],[0,2,1,3,8,10,9,11,4,6,5,7,12,14,13,15,16,18,17,19,24,26,25,27,20,22,21,23,28,30,29,31],[31,29,30,28,23,21,22,20,27,25,26,24,19,17,18,16,15,13,14,12,7,5,6,4,11,9,10,8,3,1,2,0],[0,2,1,3,8,10,9,11,16,18,17,19,24,26,25,27,4,6,5,7,12,14,13,15,20,22,21,23,28,30,29,31],[31,29,30,28,23,21,22,20,15,13,14,12,7,5,6,4,27,25,26,24,19,17,18,16,11,9,10,8,3,1,2,0],[0,2,1,3,16,18,17,19,4,6,5,7,20,22,21,23,8,10,9,11,24,26,25,27,12,14,13,15,28,30,29,31],[31,29,30,28,15,13,14,12,27,25,26,24,11,9,10,8,23,21,22,20,7,5,6,4,19,17,18,16,3,1,2,0],[0,2,1,3,16,18,17,19,8,10,9,11,24,26,25,27,4,6,5,7,20,22,21,23,12,14,13,15,28,30,29,31],[31,29,30,28,15,13,14,12,23,21,22,20,7,5,6,4,27,25,26,24,11,9,10,8,19,17,18,16,3,1,2,0],[0,2,4,6,1,3,5,7,8,10,12,14,9,11,13,15,16,18,20,22,17,19,21,23,24,26,28,30,25,27,29,31],[31,29,27,25,30,28,26,24,23,21,19,17,22,20,18,16,15,13,11,9,14,12,10,8,7,5,3,1,6,4,2,0],[0,2,4,6,1,3,5,7,16,18,20,22,17,19,21,23,8,10,12,14,9,11,13,15,24,26,28,30,25,27,29,31],[31,29,27,25,30,28,26,24,15,13,11,9,14,12,10,8,23,21,19,17,22,20,18,16,7,5,3,1,6,4,2,0],[0,2,4,6,8,10,12,14,1,3,5,7,9,11,13,15,16,18,20,22,24,26,28,30,17,19,21,23,25,27,29,31],[31,29,27,25,23,21,19,17,30,28,26,24,22,20,18,16,15,13,11,9,7,5,3,1,14,12,10,8,6,4,2,0],[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31],[31,29,27,25,23,21,19,17,15,13,11,9,7,5,3,1,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0],[0,2,4,6,16,18,20,22,1,3,5,7,17,19,21,23,8,10,12,14,24,26,28,30,9,11,13,15,25,27,29,31],[31,29,27,25,15,13,11,9,30,28,26,24,14,12,10,8,23,21,19,17,7,5,3,1,22,20,18,16,6,4,2,0],[0,2,4,6,16,18,20,22,8,10,12,14,24,26,28,30,1,3,5,7,17,19,21,23,9,11,13,15,25,27,29,31],[31,29,27,25,15,13,11,9,23,21,19,17,7,5,3,1,30,28,26,24,14,12,10,8,22,20,18,16,6,4,2,0],[0,2,8,10,1,3,9,11,4,6,12,14,5,7,13,15,16,18,24,26,17,19,25,27,20,22,28,30,21,23,29,31],[31,29,23,21,30,28,22,20,27,25,19,17,26,24,18,16,15,13,7,5,14,12,6,4,11,9,3,1,10,8,2,0],[0,2,8,10,1,3,9,11,16,18,24,26,17,19,25,27,4,6,12,14,5,7,13,15,20,22,28,30,21,23,29,31],[31,29,23,21,30,28,22,20,15,13,7,5,14,12,6,4,27,25,19,17,26,24,18,16,11,9,3,1,10,8,2,0],[0,2,8,10,4,6,12,14,1,3,9,11,5,7,13,15,16,18,24,26,20,22,28,30,17,19,25,27,21,23,29,31],[31,29,23,21,27,25,19,17,30,28,22,20,26,24,18,16,15,13,7,5,11,9,3,1,14,12,6,4,10,8,2,0],[0,2,8,10,4,6,12,14,16,18,24,26,20,22,28,30,1,3,9,11,5,7,13,15,17,19,25,27,21,23,29,31],[31,29,23,21,27,25,19,17,15,13,7,5,11,9,3,1,30,28,22,20,26,24,18,16,14,12,6,4,10,8,2,0],[0,2,8,10,16,18,24,26,1,3,9,11,17,19,25,27,4,6,12,14,20,22,28,30,5,7,13,15,21,23,29,31],[31,29,23,21,15,13,7,5,30,28,22,20,14,12,6,4,27,25,19,17,11,9,3,1,26,24,18,16,10,8,2,0],[0,2,8,10,16,18,24,26,4,6,12,14,20,22,28,30,1,3,9,11,17,19,25,27,5,7,13,15,21,23,29,31],[31,29,23,21,15,13,7,5,27,25,19,17,11,9,3,1,30,28,22,20,14,12,6,4,26,24,18,16,10,8,2,0],[0,2,16,18,1,3,17,19,4,6,20,22,5,7,21,23,8,10,24,26,9,11,25,27,12,14,28,30,13,15,29,31],[31,29,15,13,30,28,14,12,27,25,11,9,26,24,10,8,23,21,7,5,22,20,6,4,19,17,3,1,18,16,2,0],[0,2,16,18,1,3,17,19,8,10,24,26,9,11,25,27,4,6,20,22,5,7,21,23,12,14,28,30,13,15,29,31],[31,29,15,13,30,28,14,12,23,21,7,5,22,20,6,4,27,25,11,9,26,24,10,8,19,17,3,1,18,16,2,0],[0,2,16,18,4,6,20,22,1,3,17,19,5,7,21,23,8,10,24,26,12,14,28,30,9,11,25,27,13,15,29,31],[31,29,15,13,27,25,11,9,30,28,14,12,26,24,10,8,23,21,7,5,19,17,3,1,22,20,6,4,18,16,2,0],[0,2,16,18,4,6,20,22,8,10,24,26,12,14,28,30,1,3,17,19,5,7,21,23,9,11,25,27,13,15,29,31],[31,29,15,13,27,25,11,9,23,21,7,5,19,17,3,1,30,28,14,12,26,24,10,8,22,20,6,4,18,16,2,0],[0,2,16,18,8,10,24,26,1,3,17,19,9,11,25,27,4,6,20,22,12,14,28,30,5,7,21,23,13,15,29,31],[31,29,15,13,23,21,7,5,30,28,14,12,22,20,6,4,27,25,11,9,19,17,3,1,26,24,10,8,18,16,2,0],[0,2,16,18,8,10,24,26,4,6,20,22,12,14,28,30,1,3,17,19,9,11,25,27,5,7,21,23,13,15,29,31],[31,29,15,13,23,21,7,5,27,25,11,9,19,17,3,1,30,28,14,12,22,20,6,4,26,24,10,8,18,16,2,0],[0,4,1,5,2,6,3,7,8,12,9,13,10,14,11,15,16,20,17,21,18,22,19,23,24,28,25,29,26,30,27,31],[31,27,30,26,29,25,28,24,23,19,22,18,21,17,20,16,15,11,14,10,13,9,12,8,7,3,6,2,5,1,4,0],[0,4,1,5,2,6,3,7,16,20,17,21,18,22,19,23,8,12,9,13,10,14,11,15,24,28,25,29,26,30,27,31],[31,27,30,26,29,25,28,24,15,11,14,10,13,9,12,8,23,19,22,18,21,17,20,16,7,3,6,2,5,1,4,0],[0,4,1,5,8,12,9,13,2,6,3,7,10,14,11,15,16,20,17,21,24,28,25,29,18,22,19,23,26,30,27,31],[31,27,30,26,23,19,22,18,29,25,28,24,21,17,20,16,15,11,14,10,7,3,6,2,13,9,12,8,5,1,4,0],[0,4,1,5,8,12,9,13,16,20,17,21,24,28,25,29,2,6,3,7,10,14,11,15,18,22,19,23,26,30,27,31],[31,27,30,26,23,19,22,18,15,11,14,10,7,3,6,2,29,25,28,24,21,17,20,16,13,9,12,8,5,1,4,0],[0,4,1,5,16,20,17,21,2,6,3,7,18,22,19,23,8,12,9,13,24,28,25,29,10,14,11,15,26,30,27,31],[31,27,30,26,15,11,14,10,29,25,28,24,13,9,12,8,23,19,22,18,7,3,6,2,21,17,20,16,5,1,4,0],[0,4,1,5,16,20,17,21,8,12,9,13,24,28,25,29,2,6,3,7,18,22,19,23,10,14,11,15,26,30,27,31],[31,27,30,26,15,11,14,10,23,19,22,18,7,3,6,2,29,25,28,24,13,9,12,8,21,17,20,16,5,1,4,0],[0,4,2,6,1,5,3,7,8,12,10,14,9,13,11,15,16,20,18,22,17,21,19,23,24,28,26,30,25,29,27,31],[31,27,29,25,30,26,28,24,23,19,21,17,22,18,20,16,15,11,13,9,14,10,12,8,7,3,5,1,6,2,4,0],[0,4,2,6,1,5,3,7,16,20,18,22,17,21,19,23,8,12,10,14,9,13,11,15,24,28,26,30,25,29,27,31],[31,27,29,25,30,26,28,24,15,11,13,9,14,10,12,8,23,19,21,17,22,18,20,16,7,3,5,1,6,2,4,0],[0,4,2,6,8,12,10,14,1,5,3,7,9,13,11,15,16,20,18,22,24,28,26,30,17,21,19,23,25,29,27,31],[31,27,29,25,23,19,21,17,30,26,28,24,22,18,20,16,15,11,13,9,7,3,5,1,14,10,12,8,6,2,4,0],[0,4,2,6,8,12,10,14,16,20,18,22,24,28,26,30,1,5,3,7,9,13,11,15,17,21,19,23,25,29,27,31],[31,27,29,25,23,19,21,17,15,11,13,9,7,3,5,1,30,26,28,24,22,18,20,16,14,10,12,8,6,2,4,0],[0,4,2,6,16,20,18,22,1,5,3,7,17,21,19,23,8,12,10,14,24,28,26,30,9,13,11,15,25,29,27,31],[31,27,29,25,15,11,13,9,30,26,28,24,14,10,12,8,23,19,21,17,7,3,5,1,22,18,20,16,6,2,4,0],[0,4,2,6,16,20,18,22,8,12,10,14,24,28,26,30,1,5,3,7,17,21,19,23,9,13,11,15,25,29,27,31],[31,27,29,25,15,11,13,9,23,19,21,17,7,3,5,1,30,26,28,24,14,10,12,8,22,18,20,16,6,2,4,0],[0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15,16,20,24,28,17,21,25,29,18,22,26,30,19,23,27,31],[31,27,23,19,30,26,22,18,29,25,21,17,28,24,20,16,15,11,7,3,14,10,6,2,13,9,5,1,12,8,4,0],[0,4,8,12,1,5,9,13,16,20,24,28,17,21,25,29,2,6,10,14,3,7,11,15,18,22,26,30,19,23,27,31],[31,27,23,19,30,26,22,18,15,11,7,3,14,10,6,2,29,25,21,17,28,24,20,16,13,9,5,1,12,8,4,0],[0,4,8,12,2,6,10,14,1,5,9,13,3,7,11,15,16,20,24,28,18,22,26,30,17,21,25,29,19,23,27,31],[31,27,23,19,29,25,21,17,30,26,22,18,28,24,20,16,15,11,7,3,13,9,5,1,14,10,6,2,12,8,4,0],[0,4,8,12,2,6,10,14,16,20,24,28,18,22,26,30,1,5,9,13,3,7,11,15,17,21,25,29,19,23,27,31],[31,27,23,19,29,25,21,17,15,11,7,3,13,9,5,1,30,26,22,18,28,24,20,16,14,10,6,2,12,8,4,0],[0,4,8,12,16,20,24,28,1,5,9,13,17,21,25,29,2,6,10,14,18,22,26,30,3,7,11,15,19,23,27,31],[31,27,23,19,15,11,7,3,30,26,22,18,14,10,6,2,29,25,21,17,13,9,5,1,28,24,20,16,12,8,4,0],[0,4,8,12,16,20,24,28,2,6,10,14,18,22,26,30,1,5,9,13,17,21,25,29,3,7,11,15,19,23,27,31],[31,27,23,19,15,11,7,3,29,25,21,17,13,9,5,1,30,26,22,18,14,10,6,2,28,24,20,16,12,8,4,0],[0,4,16,20,1,5,17,21,2,6,18,22,3,7,19,23,8,12,24,28,9,13,25,29,10,14,26,30,11,15,27,31],[31,27,15,11,30,26,14,10,29,25,13,9,28,24,12,8,23,19,7,3,22,18,6,2,21,17,5,1,20,16,4,0],[0,4,16,20,1,5,17,21,8,12,24,28,9,13,25,29,2,6,18,22,3,7,19,23,10,14,26,30,11,15,27,31],[31,27,15,11,30,26,14,10,23,19,7,3,22,18,6,2,29,25,13,9,28,24,12,8,21,17,5,1,20,16,4,0],[0,4,16,20,2,6,18,22,1,5,17,21,3,7,19,23,8,12,24,28,10,14,26,30,9,13,25,29,11,15,27,31],[31,27,15,11,29,25,13,9,30,26,14,10,28,24,12,8,23,19,7,3,21,17,5,1,22,18,6,2,20,16,4,0],[0,4,16,20,2,6,18,22,8,12,24,28,10,14,26,30,1,5,17,21,3,7,19,23,9,13,25,29,11,15,27,31],[31,27,15,11,29,25,13,9,23,19,7,3,21,17,5,1,30,26,14,10,28,24,12,8,22,18,6,2,20,16,4,0],[0,4,16,20,8,12,24,28,1,5,17,21,9,13,25,29,2,6,18,22,10,14,26,30,3,7,19,23,11,15,27,31],[31,27,15,11,23,19,7,3,30,26,14,10,22,18,6,2,29,25,13,9,21,17,5,1,28,24,12,8,20,16,4,0],[0,4,16,20,8,12,24,28,2,6,18,22,10,14,26,30,1,5,17,21,9,13,25,29,3,7,19,23,11,15,27,31],[31,27,15,11,23,19,7,3,29,25,13,9,21,17,5,1,30,26,14,10,22,18,6,2,28,24,12,8,20,16,4,0],[0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15,16,24,17,25,18,26,19,27,20,28,21,29,22,30,23,31],[31,23,30,22,29,21,28,20,27,19,26,18,25,17,24,16,15,7,14,6,13,5,12,4,11,3,10,2,9,1,8,0],[0,8,1,9,2,10,3,11,16,24,17,25,18,26,19,27,4,12,5,13,6,14,7,15,20,28,21,29,22,30,23,31],[31,23,30,22,29,21,28,20,15,7,14,6,13,5,12,4,27,19,26,18,25,17,24,16,11,3,10,2,9,1,8,0],[0,8,1,9,4,12,5,13,2,10,3,11,6,14,7,15,16,24,17,25,20,28,21,29,18,26,19,27,22,30,23,31],[31,23,30,22,27,19,26,18,29,21,28,20,25,17,24,16,15,7,14,6,11,3,10,2,13,5,12,4,9,1,8,0],[0,8,1,9,4,12,5,13,16,24,17,25,20,28,21,29,2,10,3,11,6,14,7,15,18,26,19,27,22,30,23,31],[31,23,30,22,27,19,26,18,15,7,14,6,11,3,10,2,29,21,28,20,25,17,24,16,13,5,12,4,9,1,8,0],[0,8,1,9,16,24,17,25,2,10,3,11,18,26,19,27,4,12,5,13,20,28,21,29,6,14,7,15,22,30,23,31],[31,23,30,22,15,7,14,6,29,21,28,20,13,5,12,4,27,19,26,18,11,3,10,2,25,17,24,16,9,1,8,0],[0,8,1,9,16,24,17,25,4,12,5,13,20,28,21,29,2,10,3,11,18,26,19,27,6,14,7,15,22,30,23,31],[31,23,30,22,15,7,14,6,27,19,26,18,11,3,10,2,29,21,28,20,13,5,12,4,25,17,24,16,9,1,8,0],[0,8,2,10,1,9,3,11,4,12,6,14,5,13,7,15,16,24,18,26,17,25,19,27,20,28,22,30,21,29,23,31],[31,23,29,21,30,22,28,20,27,19,25,17,26,18,24,16,15,7,13,5,14,6,12,4,11,3,9,1,10,2,8,0],[0,8,2,10,1,9,3,11,16,24,18,26,17,25,19,27,4,12,6,14,5,13,7,15,20,28,22,30,21,29,23,31],[31,23,29,21,30,22,28,20,15,7,13,5,14,6,12,4,27,19,25,17,26,18,24,16,11,3,9,1,10,2,8,0],[0,8,2,10,4,12,6,14,1,9,3,11,5,13,7,15,16,24,18,26,20,28,22,30,17,25,19,27,21,29,23,31],[31,23,29,21,27,19,25,17,30,22,28,20,26,18,24,16,15,7,13,5,11,3,9,1,14,6,12,4,10,2,8,0],[0,8,2,10,4,12,6,14,16,24,18,26,20,28,22,30,1,9,3,11,5,13,7,15,17,25,19,27,21,29,23,31],[31,23,29,21,27,19,25,17,15,7,13,5,11,3,9,1,30,22,28,20,26,18,24,16,14,6,12,4,10,2,8,0],[0,8,2,10,16,24,18,26,1,9,3,11,17,25,19,27,4,12,6,14,20,28,22,30,5,13,7,15,21,29,23,31],[31,23,29,21,15,7,13,5,30,22,28,20,14,6,12,4,27,19,25,17,11,3,9,1,26,18,24,16,10,2,8,0],[0,8,2,10,16,24,18,26,4,12,6,14,20,28,22,30,1,9,3,11,17,25,19,27,5,13,7,15,21,29,23,31],[31,23,29,21,15,7,13,5,27,19,25,17,11,3,9,1,30,22,28,20,14,6,12,4,26,18,24,16,10,2,8,0],[0,8,4,12,1,9,5,13,2,10,6,14,3,11,7,15,16,24,20,28,17,25,21,29,18,26,22,30,19,27,23,31],[31,23,27,19,30,22,26,18,29,21,25,17,28,20,24,16,15,7,11,3,14,6,10,2,13,5,9,1,12,4,8,0],[0,8,4,12,1,9,5,13,16,24,20,28,17,25,21,29,2,10,6,14,3,11,7,15,18,26,22,30,19,27,23,31],[31,23,27,19,30,22,26,18,15,7,11,3,14,6,10,2,29,21,25,17,28,20,24,16,13,5,9,1,12,4,8,0],[0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15,16,24,20,28,18,26,22,30,17,25,21,29,19,27,23,31],[31,23,27,19,29,21,25,17,30,22,26,18,28,20,24,16,15,7,11,3,13,5,9,1,14,6,10,2,12,4,8,0],[0,8,4,12,2,10,6,14,16,24,20,28,18,26,22,30,1,9,5,13,3,11,7,15,17,25,21,29,19,27,23,31],[31,23,27,19,29,21,25,17,15,7,11,3,13,5,9,1,30,22,26,18,28,20,24,16,14,6,10,2,12,4,8,0],[0,8,4,12,16,24,20,28,1,9,5,13,17,25,21,29,2,10,6,14,18,26,22,30,3,11,7,15,19,27,23,31],[31,23,27,19,15,7,11,3,30,22,26,18,14,6,10,2,29,21,25,17,13,5,9,1,28,20,24,16,12,4,8,0],[0,8,4,12,16,24,20,28,2,10,6,14,18,26,22,30,1,9,5,13,17,25,21,29,3,11,7,15,19,27,23,31],[31,23,27,19,15,7,11,3,29,21,25,17,13,5,9,1,30,22,26,18,14,6,10,2,28,20,24,16,12,4,8,0],[0,8,16,24,1,9,17,25,2,10,18,26,3,11,19,27,4,12,20,28,5,13,21,29,6,14,22,30,7,15,23,31],[31,23,15,7,30,22,14,6,29,21,13,5,28,20,12,4,27,19,11,3,26,18,10,2,25,17,9,1,24,16,8,0],[0,8,16,24,1,9,17,25,4,12,20,28,5,13,21,29,2,10,18,26,3,11,19,27,6,14,22,30,7,15,23,31],[31,23,15,7,30,22,14,6,27,19,11,3,26,18,10,2,29,21,13,5,28,20,12,4,25,17,9,1,24,16,8,0],[0,8,16,24,2,10,18,26,1,9,17,25,3,11,19,27,4,12,20,28,6,14,22,30,5,13,21,29,7,15,23,31],[31,23,15,7,29,21,13,5,30,22,14,6,28,20,12,4,27,19,11,3,25,17,9,1,26,18,10,2,24,16,8,0],[0,8,16,24,2,10,18,26,4,12,20,28,6,14,22,30,1,9,17,25,3,11,19,27,5,13,21,29,7,15,23,31],[31,23,15,7,29,21,13,5,27,19,11,3,25,17,9,1,30,22,14,6,28,20,12,4,26,18,10,2,24,16,8,0],[0,8,16,24,4,12,20,28,1,9,17,25,5,13,21,29,2,10,18,26,6,14,22,30,3,11,19,27,7,15,23,31],[31,23,15,7,27,19,11,3,30,22,14,6,26,18,10,2,29,21,13,5,25,17,9,1,28,20,12,4,24,16,8,0],[0,8,16,24,4,12,20,28,2,10,18,26,6,14,22,30,1,9,17,25,5,13,21,29,3,11,19,27,7,15,23,31],[31,23,15,7,27,19,11,3,29,21,13,5,25,17,9,1,30,22,14,6,26,18,10,2,28,20,12,4,24,16,8,0],[0,16,1,17,2,18,3,19,4,20,5,21,6,22,7,23,8,24,9,25,10,26,11,27,12,28,13,29,14,30,15,31],[31,15,30,14,29,13,28,12,27,11,26,10,25,9,24,8,23,7,22,6,21,5,20,4,19,3,18,2,17,1,16,0],[0,16,1,17,2,18,3,19,8,24,9,25,10,26,11,27,4,20,5,21,6,22,7,23,12,28,13,29,14,30,15,31],[31,15,30,14,29,13,28,12,23,7,22,6,21,5,20,4,27,11,26,10,25,9,24,8,19,3,18,2,17,1,16,0],[0,16,1,17,4,20,5,21,2,18,3,19,6,22,7,23,8,24,9,25,12,28,13,29,10,26,11,27,14,30,15,31],[31,15,30,14,27,11,26,10,29,13,28,12,25,9,24,8,23,7,22,6,19,3,18,2,21,5,20,4,17,1,16,0],[0,16,1,17,4,20,5,21,8,24,9,25,12,28,13,29,2,18,3,19,6,22,7,23,10,26,11,27,14,30,15,31],[31,15,30,14,27,11,26,10,23,7,22,6,19,3,18,2,29,13,28,12,25,9,24,8,21,5,20,4,17,1,16,0],[0,16,1,17,8,24,9,25,2,18,3,19,10,26,11,27,4,20,5,21,12,28,13,29,6,22,7,23,14,30,15,31],[31,15,30,14,23,7,22,6,29,13,28,12,21,5,20,4,27,11,26,10,19,3,18,2,25,9,24,8,17,1,16,0],[0,16,1,17,8,24,9,25,4,20,5,21,12,28,13,29,2,18,3,19,10,26,11,27,6,22,7,23,14,30,15,31],[31,15,30,14,23,7,22,6,27,11,26,10,19,3,18,2,29,13,28,12,21,5,20,4,25,9,24,8,17,1,16,0],[0,16,2,18,1,17,3,19,4,20,6,22,5,21,7,23,8,24,10,26,9,25,11,27,12,28,14,30,13,29,15,31],[31,15,29,13,30,14,28,12,27,11,25,9,26,10,24,8,23,7,21,5,22,6,20,4,19,3,17,1,18,2,16,0],[0,16,2,18,1,17,3,19,8,24,10,26,9,25,11,27,4,20,6,22,5,21,7,23,12,28,14,30,13,29,15,31],[31,15,29,13,30,14,28,12,23,7,21,5,22,6,20,4,27,11,25,9,26,10,24,8,19,3,17,1,18,2,16,0],[0,16,2,18,4,20,6,22,1,17,3,19,5,21,7,23,8,24,10,26,12,28,14,30,9,25,11,27,13,29,15,31],[31,15,29,13,27,11,25,9,30,14,28,12,26,10,24,8,23,7,21,5,19,3,17,1,22,6,20,4,18,2,16,0],[0,16,2,18,4,20,6,22,8,24,10,26,12,28,14,30,1,17,3,19,5,21,7,23,9,25,11,27,13,29,15,31],[31,15,29,13,27,11,25,9,23,7,21,5,19,3,17,1,30,14,28,12,26,10,24,8,22,6,20,4,18,2,16,0],[0,16,2,18,8,24,10,26,1,17,3,19,9,25,11,27,4,20,6,22,12,28,14,30,5,21,7,23,13,29,15,31],[31,15,29,13,23,7,21,5,30,14,28,12,22,6,20,4,27,11,25,9,19,3,17,1,26,10,24,8,18,2,16,0],[0,16,2,18,8,24,10,26,4,20,6,22,12,28,14,30,1,17,3,19,9,25,11,27,5,21,7,23,13,29,15,31],[31,15,29,13,23,7,21,5,27,11,25,9,19,3,17,1,30,14,28,12,22,6,20,4,26,10,24,8,18,2,16,0],[0,16,4,20,1,17,5,21,2,18,6,22,3,19,7,23,8,24,12,28,9,25,13,29,10,26,14,30,11,27,15,31],[31,15,27,11,30,14,26,10,29,13,25,9,28,12,24,8,23,7,19,3,22,6,18,2,21,5,17,1,20,4,16,0],[0,16,4,20,1,17,5,21,8,24,12,28,9,25,13,29,2,18,6,22,3,19,7,23,10,26,14,30,11,27,15,31],[31,15,27,11,30,14,26,10,23,7,19,3,22,6,18,2,29,13,25,9,28,12,24,8,21,5,17,1,20,4,16,0],[0,16,4,20,2,18,6,22,1,17,5,21,3,19,7,23,8,24,12,28,10,26,14,30,9,25,13,29,11,27,15,31],[31,15,27,11,29,13,25,9,30,14,26,10,28,12,24,8,23,7,19,3,21,5,17,1,22,6,18,2,20,4,16,0],[0,16,4,20,2,18,6,22,8,24,12,28,10,26,14,30,1,17,5,21,3,19,7,23,9,25,13,29,11,27,15,31],[31,15,27,11,29,13,25,9,23,7,19,3,21,5,17,1,30,14,26,10,28,12,24,8,22,6,18,2,20,4,16,0],[0,16,4,20,8,24,12,28,1,17,5,21,9,25,13,29,2,18,6,22,10,26,14,30,3,19,7,23,11,27,15,31],[31,15,27,11,23,7,19,3,30,14,26,10,22,6,18,2,29,13,25,9,21,5,17,1,28,12,24,8,20,4,16,0],[0,16,4,20,8,24,12,28,2,18,6,22,10,26,14,30,1,17,5,21,9,25,13,29,3,19,7,23,11,27,15,31],[31,15,27,11,23,7,19,3,29,13,25,9,21,5,17,1,30,14,26,10,22,6,18,2,28,12,24,8,20,4,16,0],[0,16,8,24,1,17,9,25,2,18,10,26,3,19,11,27,4,20,12,28,5,21,13,29,6,22,14,30,7,23,15,31],[31,15,23,7,30,14,22,6,29,13,21,5,28,12,20,4,27,11,19,3,26,10,18,2,25,9,17,1,24,8,16,0],[0,16,8,24,1,17,9,25,4,20,12,28,5,21,13,29,2,18,10,26,3,19,11,27,6,22,14,30,7,23,15,31],[31,15,23,7,30,14,22,6,27,11,19,3,26,10,18,2,29,13,21,5,28,12,20,4,25,9,17,1,24,8,16,0],[0,16,8,24,2,18,10,26,1,17,9,25,3,19,11,27,4,20,12,28,6,22,14,30,5,21,13,29,7,23,15,31],[31,15,23,7,29,13,21,5,30,14,22,6,28,12,20,4,27,11,19,3,25,9,17,1,26,10,18,2,24,8,16,0],[0,16,8,24,2,18,10,26,4,20,12,28,6,22,14,30,1,17,9,25,3,19,11,27,5,21,13,29,7,23,15,31],[31,15,23,7,29,13,21,5,27,11,19,3,25,9,17,1,30,14,22,6,28,12,20,4,26,10,18,2,24,8,16,0],[0,16,8,24,4,20,12,28,1,17,9,25,5,21,13,29,2,18,10,26,6,22,14,30,3,19,11,27,7,23,15,31],[31,15,23,7,27,11,19,3,30,14,22,6,26,10,18,2,29,13,21,5,25,9,17,1,28,12,20,4,24,8,16,0],[0,16,8,24,4,20,12,28,2,18,10,26,6,22,14,30,1,17,9,25,5,21,13,29,3,19,11,27,7,23,15,31],[31,15,23,7,27,11,19,3,29,13,21,5,25,9,17,1,30,14,22,6,26,10,18,2,28,12,20,4,24,8,16,0]]

/-- the closed set of failing search states (394 states, up to 239 symmetries) -/
noncomputable def T_cert : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [3,3,1073741823,1431655765] BT.lf) [3,65535,16711935,2122219134] (BT.nd BT.lf [3,65535,16711935,2172748161] BT.lf)) [4,3,65535,1073692671,1431655765] (BT.nd (BT.nd BT.lf [4,3,16777215,1061109567,1431655765] BT.lf) [4,15,268435455,858993459,1431655765] BT.lf)) [4,15,268435455,858993459,2863311530] (BT.nd (BT.nd (BT.nd BT.lf [4,15,858993459,1073741823,1431655765] BT.lf) [4,15,858993459,1431655765,4026531840] BT.lf) [4,255,50529027,1073741823,1431655765] (BT.nd (BT.nd BT.lf [4,255,252645135,858993459,1440603613] BT.lf) [4,255,252645135,858993459,1442840405] BT.lf))) [4,255,252645135,867941307,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,255,2852126890,3435973836,4042322160] BT.lf) [4,39321,16711935,252645135,2004318071] BT.lf) [4,39321,16711935,252645135,2576980377] (BT.nd (BT.nd BT.lf [4,43695,268374015,858993459,1431655765] BT.lf) [4,43695,268374015,858993459,2863311530] BT.lf)) [4,43775,252645135,867906491,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [4,43775,252645135,867906491,2863311530] BT.lf) [4,61166,2290679807,4042322160,4278255360] BT.lf) [4,65535,16711935,252645135,1717986918] (BT.nd (BT.nd BT.lf [4,65535,16711935,252645135,1718021870] BT.lf) [4,65535,16711935,252645135,1903260017] BT.lf)))) [4,65535,16711935,252645135,1987475062] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,65535,16711935,252645135,2290653593] BT.lf) [4,65535,16711935,252645135,2442236305] (BT.nd BT.lf [4,65535,16711935,252645135,2576980377] BT.lf)) [4,65535,16711935,724249387,2863311530] (BT.nd (BT.nd BT.lf [4,65535,16711935,1010580540,2105376125] BT.lf) [4,65535,16711935,1010580540,2863311530] BT.lf)) [4,65535,16711935,1869573999,4008636142] (BT.nd (BT.nd (BT.nd BT.lf [4,65535,16711935,2139062143,4278124286] BT.lf) [4,65535,16711935,2576980377,4042322160] BT.lf) [5,3,65535,16711935,1061109567,1431655765] (BT.nd (BT.nd BT.lf [5,15,255,268435455,858993459,1431655765] BT.lf) [5,15,65535,268374015,858993459,1431655765] BT.lf))) [5,15,65535,268374015,858993459,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,15,65535,268435455,858993459,1431655765] BT.lf) [5,15,65535,858993459,1073692671,1431655765] BT.lf) [5,15,65535,858993459,1431655765,4026593280] (BT.nd (BT.nd BT.lf [5,15,1048575,268374015,858993459,1431655765] BT.lf) [5,15,16777215,252706815,858993459,1431655765] BT.lf)) [5,15,16777215,268435455,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [5,15,16777215,858993459,1061109567,1431655765] BT.lf) [5,15,16777215,858993459,1431655765,4042322160] BT.lf) [5,15,268435455,858993459,1431655765] (BT.nd (BT.nd BT.lf [5,15,2863311530,3435973836,4026593280,4294901760] BT.lf) [5,63,16777215,252645135,858993459,1431655765] BT.lf))))) [5,255,3855,268435455,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,255,43690,252645135,858993459,1442797055] BT.lf) [5,255,65535,50529027,1073692671,1431655765] (BT.nd BT.lf [5,255,65535,252645135,858993459,1440568797] BT.lf)) [5,255,65535,252645135,858993459,1442796885] (BT.nd (BT.nd BT.lf [5,255,65535,252645135,867906491,2863311530] BT.lf) [5,255,986895,268435455,858993459,1431655765] BT.lf)) [5,255,11184810,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [5,255,11184810,252645135,858993459,2863311530] BT.lf) [5,255,11206655,252645135,858993459,1431655765] BT.lf) [5,255,11206655,252645135,858993459,2863311530] (BT.nd (BT.nd BT.lf [5,255,16776960,252645135,858993459,1431655765] BT.lf) [5,255,16777215,50529027,1061109567,1431655765] BT.lf))) [5,255,16777215,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,255,16777215,252645135,858993459,2863311530] BT.lf) [5,255,16777215,252645135,2863311530,3435973836] BT.lf) [5,255,16777215,2863311530,3435973836,4042322160] (BT.nd (BT.nd BT.lf [5,255,50529027,252706815,872363007,1431655765] BT.lf) [5,255,67108863,252645135,858993459,1431655765] BT.lf)) [5,255,252645135,268435455,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [5,255,252645135,268435455,858993459,2863311530] BT.lf) [5,255,252645135,858993459,1073741823,1431655765] BT.lf) [5,255,252645135,858993459,1431655765,4278190080] (BT.nd (BT.nd BT.lf [5,255,252645135,858993459,1431655765,4278190335] BT.lf) [5,255,252645135,858993459,1431655765,4279176975] BT.lf)))) [5,255,252645135,858993459,1431699285,4278255360] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,255,252645135,858993459,1431699455,4283826005] BT.lf) [5,255,252645135,858993459,1442840575,2863311530] BT.lf) [5,255,252645135,858993459,2863311530,4278190080] (BT.nd (BT.nd BT.lf [5,255,2852170410,3435973836,4042322160,4294901760] BT.lf) [5,255,2863311530,3435973836,4042322160,4278190335] BT.lf)) [5,35071,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [5,43690,65535,2290666700,4042322160,4278255360] BT.lf) [5,43690,11141375,252645135,858993459,1431655765] BT.lf) [5,43690,11141375,252645135,858993459,2863333375] (BT.nd (BT.nd BT.lf [5,43690,16711935,252645135,858993459,1431633920] BT.lf) [5,43690,16711935,252645135,858993459,2863311615] BT.lf))) [5,43690,16711935,252645135,858993459,2863333375] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,43690,16711935,252645135,859028411,2863333375] BT.lf) [5,43690,16711935,252645135,2863333375,3435973836] BT.lf) [5,43695,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [5,43695,16711935,252645135,858993459,2863311530] BT.lf) [5,43775,16711935,168757775,858993459,1431655765] BT.lf)) [5,43775,16711935,168757775,858993459,2863311530] (BT.nd (BT.nd (BT.nd BT.lf [5,43775,16711935,252645135,858993459,1431655765] BT.lf) [5,43775,16711935,252645135,858993459,2863311530] BT.lf) [5,43775,16711935,252645135,1431655765,3435973836] (BT.nd (BT.nd BT.lf [5,43775,16711935,252645135,2863311530,3435973836] BT.lf) [5,43775,16711935,2863311530,3435973836,4042322160] BT.lf)))))) [5,43775,16755455,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,43775,16755455,252645135,858993459,2863311530] BT.lf) [5,43775,16777215,252645135,858993459,1431655765] (BT.nd BT.lf [5,43775,16777215,252645135,858993459,2863311530] BT.lf)) [5,43775,252645135,268374015,858993459,1431655765] (BT.nd (BT.nd BT.lf [5,43775,252645135,268374015,858993459,2863311530] BT.lf) [5,43775,252645135,858993459,1431655765,1442797055] BT.lf)) [5,43775,252645135,858993459,1431655765,4278255360] (BT.nd (BT.nd (BT.nd BT.lf [5,43775,252645135,858993459,1442797055,2863311530] BT.lf) [5,43775,252645135,858993459,2863311530,4278255360] BT.lf) [5,43775,1431655765,3435973836,4042322160,4278255360] (BT.nd (BT.nd BT.lf [5,43775,2863311530,3435973836,4042322160,4278255360] BT.lf) [5,45055,16711935,252645135,858993459,1431655765] BT.lf))) [5,45055,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,61166,65535,16711935,252645135,2004318071] BT.lf) [5,61166,2863311530,3435986943,4042322160,4278255360] BT.lf) [5,61183,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [5,65535,11206570,252645135,858993459,1431655765] BT.lf) [5,65535,16711935,252645135,858993459,1431655765] BT.lf)) [5,65535,16711935,252645135,858993459,1431655901] (BT.nd (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,858993459,1431677610] BT.lf) [5,65535,16711935,252645135,858993459,1431688661] BT.lf) [5,65535,16711935,252645135,858993459,1431690717] (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,858993459,1431698941] BT.lf) [5,65535,16711935,252645135,858993459,1440603613] BT.lf)))) [5,65535,16711935,252645135,858993459,2290671069] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,858993459,2576980377] BT.lf) [5,65535,16711935,252645135,858993459,2863311530] (BT.nd BT.lf [5,65535,16711935,252645135,858993459,2863329006] BT.lf)) [5,65535,16711935,252645135,858993595,2863311530] (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,859028411,2863311530] BT.lf) [5,65535,16711935,252645135,859042803,1431696885] BT.lf)) [5,65535,16711935,252645135,859042803,2863311530] (BT.nd (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,867941307,2863311530] BT.lf) [5,65535,16711935,252645135,1717986918] BT.lf) [5,65535,16711935,252645135,1717986918,2004318071] (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,1717986918,4008636142] BT.lf) [5,65535,16711935,252645135,1936946035,2863311530] BT.lf))) [5,65535,16711935,252645135,1936946035,4126537205] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,1936946035,4210752250] BT.lf) [5,65535,16711935,252645135,2004318071,2576980377] BT.lf) [5,65535,16711935,252645135,2004318071,4008636142] (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,2004318071,4059165169] BT.lf) [5,65535,16711935,252645135,2004318071,4278124286] BT.lf)) [5,65535,16711935,252645135,2004353023,4008636142] (BT.nd (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,2576980377] BT.lf) [5,65535,16711935,252645135,2863311530,3435973836] BT.lf) [5,65535,16711935,252645135,2863311530,3435982574] (BT.nd (BT.nd BT.lf [5,65535,16711935,252645135,2863311530,3705461980] BT.lf) [5,65535,16711935,252645135,3149642683,3722304989] BT.lf))))) [5,65535,16711935,252686255,859028411,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,65535,16711935,252686255,2863311530,3435973836] BT.lf) [5,65535,16711935,791621423,2863311530,3149642683] (BT.nd BT.lf [5,65535,16711935,791621423,2863311530,3435973836] BT.lf)) [5,65535,16711935,1061109567,2863311530,2880154539] (BT.nd (BT.nd BT.lf [5,65535,16711935,1061109567,2863311530,4244438268] BT.lf) [6,0,65535,16711935,252645135,858993459,1431655765] BT.lf)) [6,0,65535,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd (BT.nd BT.lf [6,0,65535,16711935,252645135,2863311530,3435973836] BT.lf) [6,3,65535,16711935,252645135,858993459,1431655765] BT.lf) [6,15,255,65535,268374015,858993459,1431655765] (BT.nd (BT.nd BT.lf [6,15,255,16777215,252645135,858993459,1431655765] BT.lf) [6,15,65535,16711935,252645135,858993459,1431655765] BT.lf))) [6,15,65535,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,15,65535,16711935,252645375,858993459,1431655765] BT.lf) [6,15,65535,16711935,252706815,858993459,1431655765] BT.lf) [6,15,65535,16711935,858993459,1061109567,1431655765] (BT.nd (BT.nd BT.lf [6,15,65535,16711935,858993459,1431655765,4042322160] BT.lf) [6,15,65535,268374015,858993459,1431655765] BT.lf)) [6,15,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [6,63,65535,16711935,252645135,858993459,1431655765] BT.lf) [6,170,65535,16711935,252645135,858993459,1431655765] BT.lf) [6,170,65535,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd BT.lf [6,170,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [6,255,255,16777215,252645135,858993459,1431655765] BT.lf)))) [6,255,3855,65535,268374015,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,255,3855,16711935,252706815,858993459,1431655765] BT.lf) [6,255,43690,16711935,252645135,858993459,1431655765] BT.lf) [6,255,43690,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd BT.lf [6,255,65280,16711935,252645135,858993459,1431655765] BT.lf) [6,255,65280,252645135,858993459,1431655765,4278255360] BT.lf)) [6,255,65535,16711935,50529027,1061109567,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [6,255,65535,16711935,252645135,858993459,1431655765] BT.lf) [6,255,65535,16711935,252645135,858993459,2863311530] BT.lf) [6,255,65535,16711935,252645135,2863311530,3435973836] (BT.nd (BT.nd BT.lf [6,255,65535,16711935,2863311530,3435973836,4042322160] BT.lf) [6,255,65535,16715775,252645135,858993459,1431655765] BT.lf))) [6,255,65535,16777215,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,255,65535,16777215,252645135,858993459,2863311530] BT.lf) [6,255,65535,50529027,252645135,872363007,1431655765] BT.lf) [6,255,65535,67044351,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [6,255,65535,252645135,268374015,858993459,1431655765] BT.lf) [6,255,65535,252645135,268374015,858993459,2863311530] BT.lf)) [6,255,65535,252645135,268435455,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [6,255,65535,252645135,858993459,1073692671,1431655765] BT.lf) [6,255,65535,252645135,858993459,1431655765,2852170240] BT.lf) [6,255,65535,252645135,858993459,1431655765,4278190080] (BT.nd (BT.nd BT.lf [6,255,65535,252645135,858993459,1431655765,4278255360] BT.lf) [6,255,65535,252645135,858993459,1431655765,4278255615] BT.lf))))))) [6,255,65535,252645135,858993459,1431655765,4279238415] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,255,65535,252645135,858993459,1442797055,2863311530] BT.lf) [6,255,65535,252645135,858993459,2863311530,4278255360] (BT.nd BT.lf [6,255,65535,2863311530,3435973836,4042322160,4278255360] BT.lf)) [6,255,986895,16777215,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [6,255,16777215,16777215,252645135,858993459,1431655765] BT.lf) [6,255,16777215,252645135,252645135,858993459,1431655765] BT.lf)) [6,255,16777215,252645135,252645375,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [6,255,16777215,252645135,252706815,858993459,1431655765] BT.lf) [6,255,16777215,252645135,268435455,858993459,1431655765] BT.lf) [6,255,16777215,252645135,858993459,1061109567,1431655765] (BT.nd (BT.nd BT.lf [6,255,16777215,252645135,858993459,1431655765] BT.lf) [6,255,16777215,252645135,858993459,1431655765,2863311530] BT.lf))) [6,255,16777215,252645135,858993459,1431655765,4278190080] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,255,16777215,252645135,858993459,1431655765,4278255360] BT.lf) [6,255,16777215,252645135,858993459,1431655765,4294967040] BT.lf) [6,255,16777215,252645135,858993459,2863311530] (BT.nd (BT.nd BT.lf [6,255,252645135,252706815,268374015,858993459,1431655765] BT.lf) [6,255,252645135,252706815,268435455,858993459,1431655765] BT.lf)) [6,255,252645135,252706815,858993459,872363007,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [6,255,252645135,252706815,858993459,1431655765,4278255360] BT.lf) [6,255,252645135,268435455,858993459,1431655765] BT.lf) [6,255,252645135,858993459,1431655765,4278190080] (BT.nd (BT.nd BT.lf [6,255,252645135,858993459,1431655765,4278255360,4294901760] BT.lf) [6,255,252645135,2863311530,3435973836,4278255360,4294901760] BT.lf)))) [6,255,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,255,2863311530,3435973836,4042322160,4278255360,4294902015] BT.lf) [6,1023,65535,16711935,252645135,858993459,1431655765] (BT.nd BT.lf [6,4095,65535,16711935,252645135,858993459,1431655765] BT.lf)) [6,4095,65535,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd BT.lf [6,4095,65535,16711935,858993459,1431655765,4042322160] BT.lf) [6,4095,16711935,16777215,252645135,858993459,1431655765] BT.lf)) [6,4095,16711935,252645135,268435455,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [6,4095,16711935,252645135,858993459,859045887,1431655765] BT.lf) [6,4095,16711935,252645135,858993459,1431655765,4294901760] BT.lf) [6,4095,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [6,16383,65535,16711935,252645135,858993459,1431655765] BT.lf) [6,43690,65535,16711935,252645135,858993459,1431655765] BT.lf))) [6,43690,65535,16711935,252645135,858993459,1431699455] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,43690,65535,16711935,252645135,858993459,1442797055] BT.lf) [6,43690,65535,16711935,252645135,858993459,2863311530] BT.lf) [6,43690,65535,16711935,252645135,858993459,2863333375] (BT.nd (BT.nd BT.lf [6,43690,65535,16711935,252645135,858993459,2868882175] BT.lf) [6,43690,65535,16711935,252645135,859028411,1431655765] BT.lf)) [6,43690,65535,16711935,252645135,859028411,2863311530] (BT.nd (BT.nd (BT.nd BT.lf [6,43690,65535,16711935,252645135,1431655765,3435973836] BT.lf) [6,43690,65535,16711935,252645135,2863311530,3435973836] BT.lf) [6,43690,65535,1431655765,3435973836,4042322160,4278255360] (BT.nd (BT.nd BT.lf [6,43690,65535,2863333375,3435973836,4042322160,4278255360] BT.lf) [6,43690,16711935,252645135,858993459,1431655765,2863333375] BT.lf))))) [6,43690,16711935,252645135,858993459,1431655765,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,43690,16711935,252645135,858993459,1431655765,4294945450] BT.lf) [6,43690,16711935,252645135,858993459,2863333375] (BT.nd BT.lf [6,43775,65535,16711935,252645135,858993459,1431655765] BT.lf)) [6,43775,65535,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd BT.lf [6,43775,16711935,252645135,858993459,1431655765] BT.lf) [6,43775,16711935,252645135,858993459,1431655765,2863311530] BT.lf)) [6,43775,16711935,252645135,858993459,1431655765,2868882175] (BT.nd (BT.nd (BT.nd BT.lf [6,43775,16711935,252645135,858993459,2863311530] BT.lf) [6,43775,16711935,252645135,858993459,2863311530,2868882175] BT.lf) [6,61166,65535,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [6,61166,65535,2863311530,3435973836,4042322160,4278255360] BT.lf) [6,61166,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf))) [6,65535,65535,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,65535,65535,16711935,252645135,858993459,2863311530] BT.lf) [6,65535,65535,16711935,252645135,2863311530,3435973836] BT.lf) [6,65535,65535,16711935,2863311530,3435973836,4042322160] (BT.nd (BT.nd BT.lf [6,65535,65535,2863311530,3435973836,4042322160,4278255360] BT.lf) [6,65535,262143,16711935,252645135,858993459,1431655765] BT.lf)) [6,65535,996159,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [6,65535,1048575,16711935,252645135,858993459,1431655765] BT.lf) [6,65535,1048575,16711935,252645135,858993459,2863311530] BT.lf) [6,65535,1048575,16711935,858993459,1431655765,4042322160] (BT.nd (BT.nd BT.lf [6,65535,4144959,16711935,252645135,858993459,1431655765] BT.lf) [6,65535,4194303,16711935,252645135,858993459,1431655765] BT.lf)))) [6,65535,11206655,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,65535,11206655,16711935,252645135,858993459,2863311530] BT.lf) [6,65535,16711935,16777215,252645135,858993459,1431655765] BT.lf) [6,65535,16711935,16777215,252645135,858993459,2863311530] (BT.nd (BT.nd BT.lf [6,65535,16711935,16777215,252645135,2863311530,3435973836] BT.lf) [6,65535,16711935,16777215,2863311530,3435973836,4042322160] BT.lf)) [6,65535,16711935,67108863,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,268435455,858993459,1431655765] BT.lf) [6,65535,16711935,252645135,268435455,858993459,2863311530] BT.lf) [6,65535,16711935,252645135,858993459,1073741823,1431655765] (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,1431655765] BT.lf) [6,65535,16711935,252645135,858993459,1431655765,2290679807] BT.lf))) [6,65535,16711935,252645135,858993459,1431655765,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,1431655765,2863311615] BT.lf) [6,65535,16711935,252645135,858993459,1431655765,2863333375] BT.lf) [6,65535,16711935,252645135,858993459,1431655765,2868903935] (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,1431655765,3941264106] BT.lf) [6,65535,16711935,252645135,858993459,1431655765,4008636142] BT.lf)) [6,65535,16711935,252645135,858993459,1431655765,4008640511] (BT.nd (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,1431655765,4278124286] BT.lf) [6,65535,16711935,252645135,858993459,1431655765,4294967295] BT.lf) [6,65535,16711935,252645135,858993459,1431655935,2863311530] (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,1431690717] BT.lf) [6,65535,16711935,252645135,858993459,1431690717,3435973836] BT.lf)))))) [6,65535,16711935,252645135,858993459,1431699455,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,1431699455,3722304989] BT.lf) [6,65535,16711935,252645135,858993459,1431699455,4008636142] (BT.nd BT.lf [6,65535,16711935,252645135,858993459,1431699455,4294923605] BT.lf)) [6,65535,16711935,252645135,858993459,1431699455,4294945450] (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,1442840575,2863311530] BT.lf) [6,65535,16711935,252645135,858993459,2863311530] BT.lf)) [6,65535,16711935,252645135,858993459,2863311530,2863311615] (BT.nd (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,2863311530,2863333375] BT.lf) [6,65535,16711935,252645135,858993459,2863311530,2868903935] BT.lf) [6,65535,16711935,252645135,858993459,2863311530,3435973836] (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,2863311530,3435986943] BT.lf) [6,65535,16711935,252645135,858993459,2863311530,3722304989] BT.lf))) [6,65535,16711935,252645135,858993459,2863311530,4008636142] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,858993459,2863311530,4244438268] BT.lf) [6,65535,16711935,252645135,858993459,2863311530,4294967295] BT.lf) [6,65535,16711935,252645135,859028411,2863311530] (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,859045887,2863311530,3149642683] BT.lf) [6,65535,16711935,252645135,859045887,2863311530,3435973836] BT.lf)) [6,65535,16711935,252645135,2004318071,2863311530,3149642683] (BT.nd (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,2004318071,2863311530,3435973836] BT.lf) [6,65535,16711935,252645135,2004318071,4008636142] BT.lf) [6,65535,16711935,252645135,2863311530,2863333375,3435973836] (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,2863311530,3149642683,3435973836] BT.lf) [6,65535,16711935,252645135,2863311530,3435973836] BT.lf)))) [6,65535,16711935,252645135,2863311530,3435973836,4042322160] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,65535,16711935,252645135,2863311530,3435973836,4294967295] BT.lf) [7,0,65535,16711935,252645135,858993459,1431655765] BT.lf) [7,0,65535,16711935,252645135,858993459,1431655765,2863311530] (BT.nd (BT.nd BT.lf [7,0,65535,16711935,252645135,858993459,2863311530] BT.lf) [7,15,255,65535,16711935,252645135,858993459,1431655765] BT.lf)) [7,15,65535,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [7,255,255,65535,16711935,252645135,858993459,1431655765] BT.lf) [7,255,3855,65535,16711935,252645135,858993459,1431655765] BT.lf) [7,255,65535,65535,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [7,255,65535,16711935,16777215,252645135,858993459,1431655765] BT.lf) [7,255,65535,16711935,50529027,252645135,858993459,1431655765] BT.lf))) [7,255,65535,16711935,252645135,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,255,65535,16711935,252645135,252645375,858993459,1431655765] BT.lf) [7,255,65535,16711935,252645135,252706815,858993459,1431655765] BT.lf) [7,255,65535,16711935,252645135,858993459,1061109567,1431655765] (BT.nd (BT.nd BT.lf [7,255,65535,16711935,252645135,858993459,1431655765] BT.lf) [7,255,65535,16711935,252645135,858993459,1431655765,2863311530] BT.lf)) [7,255,65535,16711935,252645135,858993459,1431655765,4278255360] (BT.nd (BT.nd (BT.nd BT.lf [7,255,65535,16711935,252645135,858993459,1431655765,4294967040] BT.lf) [7,255,65535,16711935,252645135,858993459,2863311530] BT.lf) [7,255,65535,16777215,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [7,255,65535,252645135,268374015,858993459,1431655765] BT.lf) [7,255,65535,252645135,858993459,1431655765,4278255360] BT.lf))))) [7,255,16777215,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,255,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [7,255,2863311530,3435973836,4042322160,4278255360,4294901760,4294967040] (BT.nd BT.lf [7,4095,65535,16711935,252645135,268374015,858993459,1431655765] BT.lf)) [7,4095,65535,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [7,43690,65535,16711935,252645135,858993459,1431655765] BT.lf) [7,43690,65535,16711935,252645135,858993459,1431655765,2863311530] BT.lf)) [7,43690,65535,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd (BT.nd BT.lf [7,65535,65535,65535,16711935,252645135,858993459,1431655765] BT.lf) [7,65535,65535,16711935,16711935,252645135,858993459,1431655765] BT.lf) [7,65535,65535,16711935,16777215,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [7,65535,65535,16711935,252645135,268374015,858993459,1431655765] BT.lf) [7,65535,65535,16711935,252645135,858993459,1431655765] BT.lf))) [7,65535,65535,16711935,252645135,858993459,1431655765,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,65535,65535,16711935,252645135,858993459,1431655765,4294901760] BT.lf) [7,65535,65535,16711935,252645135,858993459,2863311530] BT.lf) [7,65535,65535,2863311530,3435973836,4042322160,4278255360] (BT.nd (BT.nd BT.lf [7,65535,65535,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [7,65535,1048575,16711935,252645135,858993459,1431655765] BT.lf)) [7,65535,16711935,16777215,16777215,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [7,65535,16711935,16777215,252645135,252706815,858993459,1431655765] BT.lf) [7,65535,16711935,16777215,252645135,268435455,858993459,1431655765] BT.lf) [7,65535,16711935,16777215,252645135,858993459,1061109567,1431655765] (BT.nd (BT.nd BT.lf [7,65535,16711935,16777215,252645135,858993459,1431655765] BT.lf) [7,65535,16711935,16777215,252645135,858993459,1431655765,2863311530] BT.lf)))) [7,65535,16711935,16777215,252645135,858993459,1431655765,4278255360] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,65535,16711935,16777215,252645135,858993459,2863311530] BT.lf) [7,65535,16711935,252645135,268435455,858993459,1431655765] BT.lf) [7,65535,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd BT.lf [7,65535,16711935,252645135,858993459,1431655765,2863311530] BT.lf) [7,65535,16711935,252645135,858993459,1431655765,2863311530,2863333375] BT.lf)) [7,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836] (BT.nd (BT.nd (BT.nd BT.lf [7,65535,16711935,252645135,858993459,1431655765,2863311530,4294967295] BT.lf) [7,65535,16711935,252645135,858993459,1431655765,2863333375] BT.lf) [7,65535,16711935,252645135,858993459,1431655765,4008636142] (BT.nd (BT.nd BT.lf [7,65535,16711935,252645135,858993459,1431655765,4294967295] BT.lf) [7,65535,16711935,252645135,858993459,1431699455,2863311530] BT.lf))) [7,65535,16711935,252645135,858993459,2863311530] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,65535,16711935,252645135,858993459,2863311530,2863333375] BT.lf) [7,65535,16711935,252645135,858993459,2863311530,3435973836] BT.lf) [7,65535,16711935,252645135,858993459,2863311530,4294967295] (BT.nd (BT.nd BT.lf [7,65535,16711935,252645135,2863311530,3435973836] BT.lf) [8,255,65535,16711935,252645135,858993459,1431655765] BT.lf)) [8,65535,65535,16711935,252645135,858993459,1431655765] (BT.nd (BT.nd (BT.nd BT.lf [8,65535,16711935,16777215,252645135,858993459,1431655765] BT.lf) [8,65535,16711935,252645135,858993459,1431655765] BT.lf) [8,65535,16711935,252645135,858993459,1431655765,2863311530] (BT.nd (BT.nd BT.lf [8,65535,16711935,252645135,858993459,2863311530] BT.lf) [9,65535,16711935,252645135,858993459,1431655765] BT.lf))))))))

noncomputable def K_0 : List (List ℕ × List (ℕ × ℕ)) := [([3,3,1073741823,1431655765],[]),([3,65535,16711935,2122219134],[]),([3,65535,16711935,2172748161],[]),([4,3,65535,1073692671,1431655765],[]),([4,3,16777215,1061109567,1431655765],[]),([4,15,268435455,858993459,1431655765],[]),([4,15,268435455,858993459,2863311530],[]),([4,15,858993459,1073741823,1431655765],[]),([4,15,858993459,1431655765,4026531840],[(96,127)]),([4,255,50529027,1073741823,1431655765],[]),([4,255,252645135,858993459,1440603613],[]),([4,255,252645135,858993459,1442840405],[]),([4,255,252645135,867941307,2863311530],[]),([4,255,2852126890,3435973836,4042322160],[]),([4,39321,16711935,252645135,2004318071],[]),([4,39321,16711935,252645135,2576980377],[]),([4,43695,268374015,858993459,1431655765],[]),([4,43695,268374015,858993459,2863311530],[]),([4,43775,252645135,867906491,1431655765],[]),([4,43775,252645135,867906491,2863311530],[]),([4,61166,2290679807,4042322160,4278255360],[]),([4,65535,16711935,252645135,1717986918],[]),([4,65535,16711935,252645135,1718021870],[]),([4,65535,16711935,252645135,1903260017],[]),([4,65535,16711935,252645135,1987475062],[]),([4,65535,16711935,252645135,2290653593],[]),([4,65535,16711935,252645135,2442236305],[]),([4,65535,16711935,252645135,2576980377],[]),([4,65535,16711935,724249387,2863311530],[]),([4,65535,16711935,1010580540,2105376125],[]),([4,65535,16711935,1010580540,2863311530],[]),([4,65535,16711935,1869573999,4008636142],[]),([4,65535,16711935,2139062143,4278124286],[]),([4,65535,16711935,2576980377,4042322160],[]),([5,3,65535,16711935,1061109567,1431655765],[(104,1)]),([5,15,255,268435455,858993459,1431655765],[]),([5,15,65535,268374015,858993459,1431655765],[]),([5,15,65535,268374015,858993459,2863311530],[])]
noncomputable def K_1 : List (List ℕ × List (ℕ × ℕ)) := [([5,15,65535,268435455,858993459,1431655765],[]),([5,15,65535,858993459,1073692671,1431655765],[]),([5,15,65535,858993459,1431655765,4026593280],[(128,119)]),([5,15,1048575,268374015,858993459,1431655765],[]),([5,15,16777215,252706815,858993459,1431655765],[]),([5,15,16777215,268435455,858993459,1431655765],[]),([5,15,16777215,858993459,1061109567,1431655765],[]),([5,15,16777215,858993459,1431655765,4042322160],[]),([5,15,268435455,858993459,1431655765],[(2,127),(77,17),(101,65),(105,47),(10,47)]),([5,15,2863311530,3435973836,4026593280,4294901760],[(96,128),(156,0)]),([5,63,16777215,252645135,858993459,1431655765],[]),([5,255,3855,268435455,858993459,1431655765],[]),([5,255,43690,252645135,858993459,1442797055],[]),([5,255,65535,50529027,1073692671,1431655765],[]),([5,255,65535,252645135,858993459,1440568797],[]),([5,255,65535,252645135,858993459,1442796885],[]),([5,255,65535,252645135,867906491,2863311530],[]),([5,255,986895,268435455,858993459,1431655765],[]),([5,255,11184810,252645135,858993459,1431655765],[(56,179),(80,95),(104,47)]),([5,255,11184810,252645135,858993459,2863311530],[(56,31),(128,186),(80,11)])]
noncomputable def K_2 : List (List ℕ × List (ℕ × ℕ)) := [([5,255,11206655,252645135,858993459,1431655765],[]),([5,255,11206655,252645135,858993459,2863311530],[]),([5,255,16776960,252645135,858993459,1431655765],[(80,95),(104,47)]),([5,255,16777215,50529027,1061109567,1431655765],[]),([5,255,16777215,252645135,858993459,1431655765],[]),([5,255,16777215,252645135,858993459,2863311530],[]),([5,255,16777215,252645135,2863311530,3435973836],[]),([5,255,16777215,2863311530,3435973836,4042322160],[]),([5,255,50529027,252706815,872363007,1431655765],[(60,3)]),([5,255,67108863,252645135,858993459,1431655765],[]),([5,255,252645135,268435455,858993459,1431655765],[]),([5,255,252645135,268435455,858993459,2863311530],[]),([5,255,252645135,858993459,1073741823,1431655765],[(76,11)]),([5,255,252645135,858993459,1431655765,4278190080],[(128,179)]),([5,255,252645135,858993459,1431655765,4278190335],[(128,179)]),([5,255,252645135,858993459,1431655765,4279176975],[]),([5,255,252645135,858993459,1431699285,4278255360],[]),([5,255,252645135,858993459,1431699455,4283826005],[]),([5,255,252645135,858993459,1442840575,2863311530],[]),([5,255,252645135,858993459,2863311530,4278190080],[(128,179)])]
noncomputable def K_3 : List (List ℕ × List (ℕ × ℕ)) := [([5,255,2852170410,3435973836,4042322160,4294901760],[]),([5,255,2863311530,3435973836,4042322160,4278190335],[(128,180),(148,47),(156,95)]),([5,35071,16711935,252645135,858993459,1431655765],[]),([5,43690,65535,2290666700,4042322160,4278255360],[(72,192),(96,224),(128,236)]),([5,43690,11141375,252645135,858993459,1431655765],[(56,179),(72,13),(96,1)]),([5,43690,11141375,252645135,858993459,2863333375],[]),([5,43690,16711935,252645135,858993459,1431633920],[(128,35)]),([5,43690,16711935,252645135,858993459,2863311615],[]),([5,43690,16711935,252645135,858993459,2863333375],[]),([5,43690,16711935,252645135,859028411,2863333375],[]),([5,43690,16711935,252645135,2863333375,3435973836],[]),([5,43695,16711935,252645135,858993459,1431655765],[]),([5,43695,16711935,252645135,858993459,2863311530],[]),([5,43775,16711935,168757775,858993459,1431655765],[]),([5,43775,16711935,168757775,858993459,2863311530],[]),([5,43775,16711935,252645135,858993459,1431655765],[]),([5,43775,16711935,252645135,858993459,2863311530],[]),([5,43775,16711935,252645135,1431655765,3435973836],[]),([5,43775,16711935,252645135,2863311530,3435973836],[]),([5,43775,16711935,2863311530,3435973836,4042322160],[])]
noncomputable def K_4 : List (List ℕ × List (ℕ × ℕ)) := [([5,43775,16755455,252645135,858993459,1431655765],[]),([5,43775,16755455,252645135,858993459,2863311530],[]),([5,43775,16777215,252645135,858993459,1431655765],[]),([5,43775,16777215,252645135,858993459,2863311530],[]),([5,43775,252645135,268374015,858993459,1431655765],[]),([5,43775,252645135,268374015,858993459,2863311530],[]),([5,43775,252645135,858993459,1431655765,1442797055],[]),([5,43775,252645135,858993459,1431655765,4278255360],[]),([5,43775,252645135,858993459,1442797055,2863311530],[]),([5,43775,252645135,858993459,2863311530,4278255360],[]),([5,43775,1431655765,3435973836,4042322160,4278255360],[]),([5,43775,2863311530,3435973836,4042322160,4278255360],[]),([5,45055,16711935,252645135,858993459,1431655765],[]),([5,45055,16711935,252645135,858993459,2863311530],[]),([5,61166,65535,16711935,252645135,2004318071],[]),([5,61166,2863311530,3435986943,4042322160,4278255360],[]),([5,61183,16711935,252645135,858993459,1431655765],[]),([5,65535,11206570,252645135,858993459,1431655765],[]),([5,65535,16711935,252645135,858993459,1431655765],[]),([5,65535,16711935,252645135,858993459,1431655901],[])]
noncomputable def K_5 : List (List ℕ × List (ℕ × ℕ)) := [([5,65535,16711935,252645135,858993459,1431677610],[]),([5,65535,16711935,252645135,858993459,1431688661],[]),([5,65535,16711935,252645135,858993459,1431690717],[]),([5,65535,16711935,252645135,858993459,1431698941],[]),([5,65535,16711935,252645135,858993459,1440603613],[]),([5,65535,16711935,252645135,858993459,2290671069],[]),([5,65535,16711935,252645135,858993459,2576980377],[]),([5,65535,16711935,252645135,858993459,2863311530],[]),([5,65535,16711935,252645135,858993459,2863329006],[]),([5,65535,16711935,252645135,858993595,2863311530],[]),([5,65535,16711935,252645135,859028411,2863311530],[]),([5,65535,16711935,252645135,859042803,1431696885],[]),([5,65535,16711935,252645135,859042803,2863311530],[]),([5,65535,16711935,252645135,867941307,2863311530],[]),([5,65535,16711935,252645135,1717986918],[(2,191),(97,191),(6,143),(105,143),(10,95),(113,95)]),([5,65535,16711935,252645135,1717986918,2004318071],[]),([5,65535,16711935,252645135,1717986918,4008636142],[(96,7),(104,3)]),([5,65535,16711935,252645135,1936946035,2863311530],[]),([5,65535,16711935,252645135,1936946035,4126537205],[(132,111),(140,115)]),([5,65535,16711935,252645135,1936946035,4210752250],[])]
noncomputable def K_6 : List (List ℕ × List (ℕ × ℕ)) := [([5,65535,16711935,252645135,2004318071,2576980377],[(140,1),(148,5)]),([5,65535,16711935,252645135,2004318071,4008636142],[]),([5,65535,16711935,252645135,2004318071,4059165169],[(132,119),(140,131)]),([5,65535,16711935,252645135,2004318071,4278124286],[]),([5,65535,16711935,252645135,2004353023,4008636142],[]),([5,65535,16711935,252645135,2576980377],[(2,7),(6,3),(109,1),(117,5)]),([5,65535,16711935,252645135,2863311530,3435973836],[]),([5,65535,16711935,252645135,2863311530,3435982574],[]),([5,65535,16711935,252645135,2863311530,3705461980],[]),([5,65535,16711935,252645135,3149642683,3722304989],[]),([5,65535,16711935,252686255,859028411,2863311530],[]),([5,65535,16711935,252686255,2863311530,3435973836],[]),([5,65535,16711935,791621423,2863311530,3149642683],[(132,15),(140,19)]),([5,65535,16711935,791621423,2863311530,3435973836],[]),([5,65535,16711935,1061109567,2863311530,2880154539],[(132,23),(140,35),(116,66)]),([5,65535,16711935,1061109567,2863311530,4244438268],[]),([6,0,65535,16711935,252645135,858993459,1431655765],[]),([6,0,65535,16711935,252645135,858993459,2863311530],[])]
noncomputable def K_7 : List (List ℕ × List (ℕ × ℕ)) := [([6,0,65535,16711935,252645135,2863311530,3435973836],[]),([6,3,65535,16711935,252645135,858993459,1431655765],[(80,31),(104,19),(136,7),(112,15),(144,3)]),([6,15,255,65535,268374015,858993459,1431655765],[]),([6,15,255,16777215,252645135,858993459,1431655765],[(60,5),(80,5),(104,5)]),([6,15,65535,16711935,252645135,858993459,1431655765],[(80,5),(104,1)]),([6,15,65535,16711935,252645135,858993459,2863311530],[(80,5),(104,1)]),([6,15,65535,16711935,252645375,858993459,1431655765],[(80,5),(104,1)]),([6,15,65535,16711935,252706815,858993459,1431655765],[(60,1),(104,1)]),([6,15,65535,16711935,858993459,1061109567,1431655765],[(136,1)]),([6,15,65535,16711935,858993459,1431655765,4042322160],[(56,95),(72,95)]),([6,15,65535,268374015,858993459,1431655765],[(2,127),(101,15),(133,63),(6,7),(81,7),(105,7),(137,55),(145,47),(14,47)])]
noncomputable def K_8 : List (List ℕ × List (ℕ × ℕ)) := [([6,15,2863311530,3435973836,4042322160,4278255360,4294901760],[(196,1),(204,5)]),([6,63,65535,16711935,252645135,858993459,1431655765],[]),([6,170,65535,16711935,252645135,858993459,1431655765],[(96,95),(128,47)]),([6,170,65535,16711935,252645135,858993459,2863311530],[(96,11)]),([6,170,2863311530,3435973836,4042322160,4278255360,4294901760],[(56,0),(72,82),(96,130),(128,186),(168,234)]),([6,255,255,16777215,252645135,858993459,1431655765],[]),([6,255,3855,65535,268374015,858993459,1431655765],[]),([6,255,3855,16711935,252706815,858993459,1431655765],[(60,1),(72,3),(96,3)]),([6,255,43690,16711935,252645135,858993459,1431655765],[(80,1),(104,97),(136,49)]),([6,255,43690,16711935,252645135,858993459,2863311530],[(80,1),(104,13),(136,1)]),([6,255,65280,16711935,252645135,858993459,1431655765],[(104,97),(136,49),(176,1)])]
noncomputable def K_9 : List (List ℕ × List (ℕ × ℕ)) := [([6,255,65280,252645135,858993459,1431655765,4278255360],[(56,143),(168,143),(80,95),(104,47)]),([6,255,65535,16711935,50529027,1061109567,1431655765],[(56,31),(72,31),(128,31),(136,1)]),([6,255,65535,16711935,252645135,858993459,1431655765],[]),([6,255,65535,16711935,252645135,858993459,2863311530],[]),([6,255,65535,16711935,252645135,2863311530,3435973836],[]),([6,255,65535,16711935,2863311530,3435973836,4042322160],[(56,180),(72,180)]),([6,255,65535,16715775,252645135,858993459,1431655765],[]),([6,255,65535,16777215,252645135,858993459,1431655765],[]),([6,255,65535,16777215,252645135,858993459,2863311530],[]),([6,255,65535,50529027,252645135,872363007,1431655765],[(76,3),(136,31)]),([6,255,65535,67044351,252645135,858993459,1431655765],[])]
noncomputable def K_10 : List (List ℕ × List (ℕ × ℕ)) := [([6,255,65535,252645135,268374015,858993459,1431655765],[]),([6,255,65535,252645135,268374015,858993459,2863311530],[]),([6,255,65535,252645135,268435455,858993459,1431655765],[]),([6,255,65535,252645135,858993459,1073692671,1431655765],[(100,11)]),([6,255,65535,252645135,858993459,1431655765,2852170240],[(132,59),(168,143)]),([6,255,65535,252645135,858993459,1431655765,4278190080],[(168,179)]),([6,255,65535,252645135,858993459,1431655765,4278255360],[(56,143)]),([6,255,65535,252645135,858993459,1431655765,4278255615],[]),([6,255,65535,252645135,858993459,1431655765,4279238415],[(80,95)]),([6,255,65535,252645135,858993459,1442797055,2863311530],[]),([6,255,65535,252645135,858993459,2863311530,4278255360],[(56,23)])]
noncomputable def K_11 : List (List ℕ × List (ℕ × ℕ)) := [([6,255,65535,2863311530,3435973836,4042322160,4278255360],[(56,192)]),([6,255,986895,16777215,252645135,858993459,1431655765],[(60,5)]),([6,255,16777215,16777215,252645135,858993459,1431655765],[]),([6,255,16777215,252645135,252645135,858993459,1431655765],[(76,5)]),([6,255,16777215,252645135,252645375,858993459,1431655765],[(76,5)]),([6,255,16777215,252645135,252706815,858993459,1431655765],[]),([6,255,16777215,252645135,268435455,858993459,1431655765],[]),([6,255,16777215,252645135,858993459,1061109567,1431655765],[(100,11)]),([6,255,16777215,252645135,858993459,1431655765],[(2,179),(77,5),(101,17),(133,65),(105,11),(137,59),(10,95),(14,47)]),([6,255,16777215,252645135,858993459,1431655765,2863311530],[(132,59),(168,179)]),([6,255,16777215,252645135,858993459,1431655765,4278190080],[(168,179)])]
noncomputable def K_12 : List (List ℕ × List (ℕ × ℕ)) := [([6,255,16777215,252645135,858993459,1431655765,4278255360],[]),([6,255,16777215,252645135,858993459,1431655765,4294967040],[(56,179)]),([6,255,16777215,252645135,858993459,2863311530],[(2,31),(77,5),(101,17),(129,31),(105,11),(10,11)]),([6,255,252645135,252706815,268374015,858993459,1431655765],[(60,5)]),([6,255,252645135,252706815,268435455,858993459,1431655765],[(60,3)]),([6,255,252645135,252706815,858993459,872363007,1431655765],[(60,3),(100,19)]),([6,255,252645135,252706815,858993459,1431655765,4278255360],[(60,3),(176,95)]),([6,255,252645135,268435455,858993459,1431655765],[(2,179),(61,5),(101,17),(133,65),(6,95),(109,33),(141,81),(10,6),(145,47),(14,47)]),([6,255,252645135,858993459,1431655765,4278190080],[(2,0),(61,5),(77,17),(101,65),(128,179),(129,0),(6,95),(10,47),(146,11),(154,59)]),([6,255,252645135,858993459,1431655765,4278255360,4294901760],[]),([6,255,252645135,2863311530,3435973836,4278255360,4294901760],[(204,96)]),([6,255,2863311530,3435973836,4042322160,4278255360,4294901760],[(204,0)])]
noncomputable def K_13 : List (List ℕ × List (ℕ × ℕ)) := [([6,255,2863311530,3435973836,4042322160,4278255360,4294902015],[(128,180),(180,1),(188,49),(196,97),(204,0)]),([6,1023,65535,16711935,252645135,858993459,1431655765],[]),([6,4095,65535,16711935,252645135,858993459,1431655765],[]),([6,4095,65535,16711935,252645135,858993459,2863311530],[]),([6,4095,65535,16711935,858993459,1431655765,4042322160],[(56,95)]),([6,4095,16711935,16777215,252645135,858993459,1431655765],[]),([6,4095,16711935,252645135,268435455,858993459,1431655765],[(76,3),(84,7)]),([6,4095,16711935,252645135,858993459,859045887,1431655765],[(100,15)]),([6,4095,16711935,252645135,858993459,1431655765,4294901760],[]),([6,4095,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([6,16383,65535,16711935,252645135,858993459,1431655765],[])]
noncomputable def K_14 : List (List ℕ × List (ℕ × ℕ)) := [([6,43690,65535,16711935,252645135,858993459,1431655765],[(72,143),(96,95),(128,47)]),([6,43690,65535,16711935,252645135,858993459,1431699455],[]),([6,43690,65535,16711935,252645135,858993459,1442797055],[]),([6,43690,65535,16711935,252645135,858993459,2863311530],[(72,23),(96,11)]),([6,43690,65535,16711935,252645135,858993459,2863333375],[]),([6,43690,65535,16711935,252645135,858993459,2868882175],[]),([6,43690,65535,16711935,252645135,859028411,1431655765],[(56,47),(72,71),(96,59),(128,47)]),([6,43690,65535,16711935,252645135,859028411,2863311530],[(72,3)]),([6,43690,65535,16711935,252645135,1431655765,3435973836],[(56,47),(72,71),(96,59),(168,47)]),([6,43690,65535,16711935,252645135,2863311530,3435973836],[(72,3)]),([6,43690,65535,1431655765,3435973836,4042322160,4278255360],[(56,36),(96,192),(128,196),(168,200)])]
noncomputable def K_15 : List (List ℕ × List (ℕ × ℕ)) := [([6,43690,65535,2863333375,3435973836,4042322160,4278255360],[(60,210),(96,192),(128,196),(168,200),(80,210),(148,11),(188,23)]),([6,43690,16711935,252645135,858993459,1431655765,2863333375],[(56,227),(72,215),(96,203),(188,3),(196,15)]),([6,43690,16711935,252645135,858993459,1431655765,4294901760],[(56,227),(72,215),(96,203)]),([6,43690,16711935,252645135,858993459,1431655765,4294945450],[(56,227),(72,215),(96,203),(128,35)]),([6,43690,16711935,252645135,858993459,2863333375],[(2,35),(58,23),(74,11),(6,23),(10,11),(149,3),(157,15)]),([6,43775,65535,16711935,252645135,858993459,1431655765],[(72,143)]),([6,43775,65535,16711935,252645135,858993459,2863311530],[(72,23)]),([6,43775,16711935,252645135,858993459,1431655765],[(2,233),(105,11),(10,11)]),([6,43775,16711935,252645135,858993459,1431655765,2863311530],[(180,1)]),([6,43775,16711935,252645135,858993459,1431655765,2868882175],[(196,11)]),([6,43775,16711935,252645135,858993459,2863311530],[(2,43),(105,11),(141,186),(10,11)]),([6,43775,16711935,252645135,858993459,2863311530,2868882175],[(140,1),(196,11)])]
noncomputable def K_16 : List (List ℕ × List (ℕ × ℕ)) := [([6,61166,65535,16711935,252645135,858993459,1431655765],[(72,143),(96,95)]),([6,61166,65535,2863311530,3435973836,4042322160,4278255360],[(56,192),(72,198),(96,210),(128,224),(168,236),(80,47),(116,224)]),([6,61166,2863311530,3435973836,4042322160,4278255360,4294901760],[(56,42),(72,90),(96,140),(128,188),(84,224)]),([6,65535,65535,16711935,252645135,858993459,1431655765],[]),([6,65535,65535,16711935,252645135,858993459,2863311530],[]),([6,65535,65535,16711935,252645135,2863311530,3435973836],[]),([6,65535,65535,16711935,2863311530,3435973836,4042322160],[(48,180),(52,180)]),([6,65535,65535,2863311530,3435973836,4042322160,4278255360],[(48,192),(52,192)]),([6,65535,262143,16711935,252645135,858993459,1431655765],[]),([6,65535,996159,16711935,252645135,858993459,1431655765],[]),([6,65535,1048575,16711935,252645135,858993459,1431655765],[])]
noncomputable def K_17 : List (List ℕ × List (ℕ × ℕ)) := [([6,65535,1048575,16711935,252645135,858993459,2863311530],[]),([6,65535,1048575,16711935,858993459,1431655765,4042322160],[(60,95)]),([6,65535,4144959,16711935,252645135,858993459,1431655765],[]),([6,65535,4194303,16711935,252645135,858993459,1431655765],[]),([6,65535,11206655,16711935,252645135,858993459,1431655765],[(56,191),(84,1)]),([6,65535,11206655,16711935,252645135,858993459,2863311530],[(56,35),(84,1)]),([6,65535,16711935,16777215,252645135,858993459,1431655765],[]),([6,65535,16711935,16777215,252645135,858993459,2863311530],[]),([6,65535,16711935,16777215,252645135,2863311530,3435973836],[]),([6,65535,16711935,16777215,2863311530,3435973836,4042322160],[(76,180),(84,180)]),([6,65535,16711935,67108863,252645135,858993459,1431655765],[])]
noncomputable def K_18 : List (List ℕ × List (ℕ × ℕ)) := [([6,65535,16711935,252645135,268435455,858993459,1431655765],[(76,3),(84,7)]),([6,65535,16711935,252645135,268435455,858993459,2863311530],[(76,3),(84,7)]),([6,65535,16711935,252645135,858993459,1073741823,1431655765],[(76,3),(100,15),(84,7),(108,19),(116,31)]),([6,65535,16711935,252645135,858993459,1431655765],[(2,191),(6,143),(10,95),(14,47)]),([6,65535,16711935,252645135,858993459,1431655765,2290679807],[(180,1),(188,5),(156,127)]),([6,65535,16711935,252645135,858993459,1431655765,2863311530],[]),([6,65535,16711935,252645135,858993459,1431655765,2863311615],[(56,179),(180,1),(188,5),(196,17)]),([6,65535,16711935,252645135,858993459,1431655765,2863333375],[(180,1),(188,5),(196,17)]),([6,65535,16711935,252645135,858993459,1431655765,2868903935],[(188,5),(196,17)]),([6,65535,16711935,252645135,858993459,1431655765,3941264106],[]),([6,65535,16711935,252645135,858993459,1431655765,4008636142],[])]
noncomputable def K_19 : List (List ℕ × List (ℕ × ℕ)) := [([6,65535,16711935,252645135,858993459,1431655765,4008640511],[(180,1),(188,5),(196,17),(204,65)]),([6,65535,16711935,252645135,858993459,1431655765,4278124286],[(112,59),(144,11)]),([6,65535,16711935,252645135,858993459,1431655765,4294967295],[]),([6,65535,16711935,252645135,858993459,1431655935,2863311530],[]),([6,65535,16711935,252645135,858993459,1431690717],[(2,191),(61,1),(77,5),(101,17),(133,63),(6,143),(10,95),(14,47),(18,66)]),([6,65535,16711935,252645135,858993459,1431690717,3435973836],[(100,15),(168,191)]),([6,65535,16711935,252645135,858993459,1431699455,2863311530],[]),([6,65535,16711935,252645135,858993459,1431699455,3722304989],[(100,15),(172,63),(180,67),(188,79)]),([6,65535,16711935,252645135,858993459,1431699455,4008636142],[(204,63)]),([6,65535,16711935,252645135,858993459,1431699455,4294923605],[(172,63),(180,207),(188,211),(196,223)]),([6,65535,16711935,252645135,858993459,1431699455,4294945450],[(128,35)])]
noncomputable def K_20 : List (List ℕ × List (ℕ × ℕ)) := [([6,65535,16711935,252645135,858993459,1442840575,2863311530],[]),([6,65535,16711935,252645135,858993459,2863311530],[(2,35),(6,23),(10,11)]),([6,65535,16711935,252645135,858993459,2863311530,2863311615],[(56,31),(140,1),(180,1),(188,5),(196,17)]),([6,65535,16711935,252645135,858993459,2863311530,2863333375],[(180,1),(188,5),(196,17)]),([6,65535,16711935,252645135,858993459,2863311530,2868903935],[(188,5),(196,17)]),([6,65535,16711935,252645135,858993459,2863311530,3435973836],[]),([6,65535,16711935,252645135,858993459,2863311530,3435986943],[(180,49),(188,53),(204,226)]),([6,65535,16711935,252645135,858993459,2863311530,3722304989],[(172,63),(180,67),(188,79)]),([6,65535,16711935,252645135,858993459,2863311530,4008636142],[]),([6,65535,16711935,252645135,858993459,2863311530,4244438268],[]),([6,65535,16711935,252645135,858993459,2863311530,4294967295],[]),([6,65535,16711935,252645135,859028411,2863311530],[(2,35),(61,1),(77,5),(101,15),(129,35),(6,23),(10,11),(14,18),(18,47)])]
noncomputable def K_21 : List (List ℕ × List (ℕ × ℕ)) := [([6,65535,16711935,252645135,859045887,2863311530,3149642683],[(172,15),(180,19),(188,31),(156,210)]),([6,65535,16711935,252645135,859045887,2863311530,3435973836],[]),([6,65535,16711935,252645135,2004318071,2863311530,3149642683],[(172,15),(180,19),(188,31),(156,17)]),([6,65535,16711935,252645135,2004318071,2863311530,3435973836],[]),([6,65535,16711935,252645135,2004318071,4008636142],[(2,191),(6,143),(106,1),(142,1),(10,95),(114,5),(150,5),(14,128),(18,127)]),([6,65535,16711935,252645135,2863311530,2863333375,3435973836],[(140,1),(148,5),(204,224)]),([6,65535,16711935,252645135,2863311530,3149642683,3435973836],[(132,15),(140,19),(148,31)]),([6,65535,16711935,252645135,2863311530,3435973836],[(2,120),(6,132),(10,180),(14,47)]),([6,65535,16711935,252645135,2863311530,3435973836,4042322160],[]),([6,65535,16711935,252645135,2863311530,3435973836,4294967295],[]),([7,0,65535,16711935,252645135,858993459,1431655765],[(73,1),(97,5),(129,17),(169,65),(6,191),(10,143),(14,95),(18,47)])]
noncomputable def K_22 : List (List ℕ × List (ℕ × ℕ)) := [([7,0,65535,16711935,252645135,858993459,1431655765,2863311530],[]),([7,0,65535,16711935,252645135,858993459,2863311530],[(73,1),(97,5),(129,17),(169,66),(6,35),(10,23),(14,11)]),([7,15,255,65535,16711935,252645135,858993459,1431655765],[(144,1)]),([7,15,65535,16711935,252645135,858993459,1431655765],[(2,127),(73,1),(97,5),(129,17),(169,65),(173,47),(6,7),(80,5),(82,3),(81,7),(104,1),(105,9),(137,7),(177,55),(10,3),(114,1),(113,5),(145,3),(185,51),(193,47),(18,47)]),([7,255,255,65535,16711935,252645135,858993459,1431655765],[]),([7,255,3855,65535,16711935,252645135,858993459,1431655765],[(72,3),(96,3),(128,3),(112,3)]),([7,255,65535,65535,16711935,252645135,858993459,1431655765],[])]
noncomputable def K_23 : List (List ℕ × List (ℕ × ℕ)) := [([7,255,65535,16711935,16777215,252645135,858993459,1431655765],[(60,1),(104,1)]),([7,255,65535,16711935,50529027,252645135,858993459,1431655765],[(56,31),(72,31),(96,5),(128,33),(168,31),(80,31),(104,1),(136,13),(176,1),(144,11)]),([7,255,65535,16711935,252645135,252645135,858993459,1431655765],[(56,5),(72,5),(96,5),(104,1)]),([7,255,65535,16711935,252645135,252645375,858993459,1431655765],[(56,5),(72,5),(128,5),(136,1)]),([7,255,65535,16711935,252645135,252706815,858993459,1431655765],[(56,3),(60,1),(72,3),(128,3),(136,1)]),([7,255,65535,16711935,252645135,858993459,1061109567,1431655765],[(56,31),(72,31),(132,11),(168,31),(176,1)]),([7,255,65535,16711935,252645135,858993459,1431655765],[(2,179),(73,1),(97,5),(129,17),(133,11),(169,65),(173,59),(6,1),(81,1),(105,1),(137,13),(177,61),(145,11),(185,59),(14,95),(18,47)])]
noncomputable def K_24 : List (List ℕ × List (ℕ × ℕ)) := [([7,255,65535,16711935,252645135,858993459,1431655765,2863311530],[(172,59),(176,1),(236,1)]),([7,255,65535,16711935,252645135,858993459,1431655765,4278255360],[(56,143),(72,143),(216,143)]),([7,255,65535,16711935,252645135,858993459,1431655765,4294967040],[(56,179),(72,179),(236,1)]),([7,255,65535,16711935,252645135,858993459,2863311530],[(2,31),(73,1),(97,5),(129,17),(133,11),(6,1),(81,1),(105,1),(137,13),(145,11),(189,1),(14,11)]),([7,255,65535,16777215,252645135,858993459,1431655765],[(2,143),(101,3),(133,15),(173,63),(6,1),(109,3),(137,11),(141,15),(177,59),(181,63),(145,11),(185,59),(14,95),(18,47)]),([7,255,65535,252645135,268374015,858993459,1431655765],[(2,179),(77,5),(133,15),(173,63),(6,1),(105,1),(137,1),(177,49),(10,95),(149,11),(189,59),(14,95),(193,47),(18,47)]),([7,255,65535,252645135,858993459,1431655765,4278255360],[(2,179),(56,143),(57,143),(73,5),(77,3),(97,17),(101,15),(129,65),(133,63),(169,143),(173,143),(105,11),(137,59),(10,95),(14,47),(194,11),(202,59)]),([7,255,16777215,252645135,858993459,1431655765],[(2,179),(77,5),(99,11),(101,17),(103,11),(131,59),(133,65),(135,59),(105,11),(107,11),(111,11),(137,59),(139,59),(143,59),(10,95),(11,95),(119,31),(147,47),(151,79),(13,11),(14,47),(15,47),(155,95),(159,127),(17,59)])]
noncomputable def K_25 : List (List ℕ × List (ℕ × ℕ)) := [([7,255,2863311530,3435973836,4042322160,4278255360,4294901760],[(2,0),(57,186),(73,182),(77,47),(97,180),(101,95),(130,1),(129,192),(133,0),(169,144),(173,0),(6,59),(142,210),(182,162),(10,11),(150,198),(190,150),(158,194),(198,146),(18,1),(204,0),(206,2),(205,0)]),([7,255,2863311530,3435973836,4042322160,4278255360,4294901760,4294967040],[(128,144),(168,192),(216,0),(220,0),(204,0)]),([7,4095,65535,16711935,252645135,268374015,858993459,1431655765],[(56,7),(100,3),(128,7),(116,7)]),([7,4095,65535,16711935,252645135,858993459,1431655765],[(2,223),(73,1),(97,5),(101,3),(129,17),(133,15),(169,65),(173,63),(105,3),(177,47),(10,3),(18,47)]),([7,43690,65535,16711935,252645135,858993459,1431655765],[(2,209),(72,143),(74,23),(73,1),(96,95),(98,11),(97,5),(101,3),(128,47),(129,17),(133,15),(169,63),(109,3),(141,15),(181,63),(10,23),(14,11),(194,3),(202,15)]),([7,43690,65535,16711935,252645135,858993459,1431655765,2863311530],[(72,143),(96,95),(128,47),(180,63)]),([7,43690,65535,16711935,252645135,858993459,2863311530],[(2,35),(72,23),(74,23),(73,1),(96,11),(98,11),(97,5),(101,3),(129,17),(133,15),(169,66),(6,210),(109,3),(141,15),(177,210),(10,23),(14,11),(194,3),(202,15)])]
noncomputable def K_26 : List (List ℕ × List (ℕ × ℕ)) := [([7,65535,65535,65535,16711935,252645135,858993459,1431655765],[]),([7,65535,65535,16711935,16711935,252645135,858993459,1431655765],[(48,1),(52,1)]),([7,65535,65535,16711935,16777215,252645135,858993459,1431655765],[]),([7,65535,65535,16711935,252645135,268374015,858993459,1431655765],[(48,7),(52,7),(100,3),(116,7)]),([7,65535,65535,16711935,252645135,858993459,1431655765],[(2,191),(97,3),(101,3),(129,15),(133,15),(169,63),(173,63),(10,143),(14,95),(18,47)]),([7,65535,65535,16711935,252645135,858993459,1431655765,2863311530],[(172,63)]),([7,65535,65535,16711935,252645135,858993459,1431655765,4294901760],[(48,191),(52,191)])]
noncomputable def K_27 : List (List ℕ × List (ℕ × ℕ)) := [([7,65535,65535,16711935,252645135,858993459,2863311530],[(2,35),(97,3),(101,3),(129,15),(133,15),(10,23),(14,11)]),([7,65535,65535,2863311530,3435973836,4042322160,4278255360],[(2,192),(48,192),(52,192),(73,210),(77,210),(97,198),(101,198),(129,194),(133,194),(169,192),(173,192),(10,63),(14,15),(18,3)]),([7,65535,65535,2863311530,3435973836,4042322160,4278255360,4294901760],[(48,192),(52,192),(216,192),(220,192)]),([7,65535,1048575,16711935,252645135,858993459,1431655765],[(2,191),(77,1),(101,5),(133,17),(173,65),(6,0),(85,1),(105,3),(109,5),(137,15),(141,17),(177,63),(181,65),(10,3),(18,47)]),([7,65535,16711935,16777215,16777215,252645135,858993459,1431655765],[]),([7,65535,16711935,16777215,252645135,252706815,858993459,1431655765],[(76,3),(100,3),(84,3),(108,7),(140,1),(116,5)]),([7,65535,16711935,16777215,252645135,268435455,858993459,1431655765],[(100,3),(108,7),(116,5)])]
noncomputable def K_28 : List (List ℕ × List (ℕ × ℕ)) := [([7,65535,16711935,16777215,252645135,858993459,1061109567,1431655765],[(76,31),(100,3),(132,15),(172,23),(84,31),(108,7),(140,19),(180,35),(116,5),(148,17),(156,31)]),([7,65535,16711935,16777215,252645135,858993459,1431655765],[(2,191),(61,1),(101,5),(133,17),(173,65),(6,143),(86,1),(109,9),(141,21),(181,69),(10,0),(117,5),(145,11),(149,17),(185,59),(189,65),(14,95),(18,47)]),([7,65535,16711935,16777215,252645135,858993459,1431655765,2863311530],[(172,63),(216,191),(180,67),(224,143),(188,65),(236,186)]),([7,65535,16711935,16777215,252645135,858993459,1431655765,4278255360],[(76,143),(216,191),(80,143),(84,143),(236,143)]),([7,65535,16711935,16777215,252645135,858993459,2863311530],[(2,35),(61,1),(101,5),(133,17),(169,35),(6,23),(86,1),(109,9),(141,21),(177,23),(10,60),(117,5),(145,11),(149,17),(189,186),(14,11)]),([7,65535,16711935,252645135,268435455,858993459,1431655765],[(2,191),(61,1),(76,3),(78,3),(77,5),(133,17),(173,65),(6,143),(84,7),(86,7),(85,9),(110,1),(141,21),(181,69),(10,95),(118,5),(149,33),(189,81),(14,0),(157,17),(193,47),(197,65),(18,47)]),([7,65535,16711935,252645135,858993459,1431655765],[(2,191),(3,191),(75,3),(79,3),(99,15),(103,15),(131,63),(135,63),(5,1),(6,143),(7,143),(83,7),(87,7),(107,19),(111,19),(139,67),(143,67),(9,5),(10,95),(11,95),(115,31),(119,31),(147,79),(151,79),(13,17),(14,47),(15,47),(155,127),(159,127),(17,65)]),([7,65535,16711935,252645135,858993459,1431655765,2863311530],[(2,191),(134,63),(6,143),(138,1),(142,67),(178,1),(182,1),(10,95),(146,5),(150,79),(186,5),(190,5),(14,47),(154,17),(158,127),(194,17),(198,17),(18,66),(22,65)])]
noncomputable def K_29 : List (List ℕ × List (ℕ × ℕ)) := [([7,65535,16711935,252645135,858993459,1431655765,2863311530,2863333375],[(128,35),(228,1),(236,5),(244,17),(252,63)]),([7,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836],[(156,127),(192,47),(196,17),(252,65),(260,128)]),([7,65535,16711935,252645135,858993459,1431655765,2863311530,4294967295],[]),([7,65535,16711935,252645135,858993459,1431655765,2863333375],[(2,191),(57,191),(73,193),(97,197),(129,209),(134,63),(6,143),(142,67),(180,1),(182,1),(181,1),(10,95),(150,79),(186,3),(188,5),(190,5),(189,5),(14,47),(158,127),(194,15),(196,17),(198,17),(197,17),(206,63),(205,63),(22,209)]),([7,65535,16711935,252645135,858993459,1431655765,4008636142],[(2,191),(98,47),(6,143),(106,49),(138,1),(178,1),(182,1),(10,95),(114,53),(146,5),(186,5),(190,5),(14,47),(154,17),(153,65),(198,17),(197,17),(206,65),(205,65),(22,127)]),([7,65535,16711935,252645135,858993459,1431655765,4294967295],[(2,191),(6,143),(182,1),(10,95),(190,5),(14,47),(198,17),(206,65)]),([7,65535,16711935,252645135,858993459,1431699455,2863311530],[(2,35),(61,1),(77,5),(101,17),(169,35),(6,143),(142,61),(182,1),(10,95),(146,3),(150,73),(190,5),(14,47),(154,15),(158,121),(198,17),(18,66),(22,63)]),([7,65535,16711935,252645135,858993459,2863311530],[(2,35),(3,35),(75,3),(79,3),(99,15),(103,15),(5,1),(6,23),(7,23),(83,7),(87,7),(107,19),(111,19),(139,1),(143,1),(9,5),(10,11),(11,11),(115,31),(119,31),(147,5),(151,5),(13,17),(155,17),(159,17),(17,66)])]
noncomputable def K_30 : List (List ℕ × List (ℕ × ℕ)) := [([7,65535,16711935,252645135,858993459,2863311530,2863333375],[(2,35),(57,35),(73,37),(97,41),(133,210),(6,23),(142,1),(180,1),(182,1),(181,1),(10,11),(150,5),(186,3),(188,5),(190,5),(189,5),(158,17),(194,15),(196,17),(198,17),(197,17),(206,66),(22,209)]),([7,65535,16711935,252645135,858993459,2863311530,3435973836],[(2,35),(102,15),(174,47),(6,23),(106,1),(110,19),(178,1),(182,49),(10,11),(114,5),(118,31),(186,5),(190,53),(14,128),(157,66),(18,47),(206,130),(22,17)]),([7,65535,16711935,252645135,858993459,2863311530,4294967295],[(2,35),(6,23),(182,1),(10,11),(190,5),(198,17),(206,66)]),([7,65535,16711935,252645135,2863311530,3435973836],[(2,120),(3,7),(75,3),(79,3),(131,47),(135,47),(5,1),(6,132),(7,3),(83,7),(87,7),(107,1),(111,1),(139,49),(143,49),(9,5),(10,180),(115,5),(119,5),(147,53),(151,53),(13,130),(14,47),(15,47),(155,128),(159,128),(17,128)]),([8,255,65535,16711935,252645135,858993459,1431655765],[(2,179),(73,1),(75,1),(97,5),(129,17),(131,11),(133,11),(135,11),(169,65),(171,59),(173,59),(175,59),(6,1),(7,1),(81,1),(105,1),(137,13),(139,11),(143,11),(177,61),(179,59),(183,59),(9,1),(115,1),(119,1),(145,11),(147,13),(151,13),(185,59),(187,61),(191,61),(14,95),(15,95),(195,47),(199,47),(17,11),(18,47),(19,47),(203,95),(207,95),(21,59)]),([8,65535,65535,16711935,252645135,858993459,1431655765],[(2,191),(97,3),(99,3),(101,3),(103,3),(129,15),(131,15),(133,15),(135,15),(169,63),(171,63),(173,63),(175,63),(10,143),(11,143),(119,7),(147,11),(151,19),(187,59),(191,67),(13,3),(14,95),(15,95),(155,23),(159,31),(195,71),(199,79),(17,15),(18,47),(19,47),(203,119),(207,127),(21,63)]),([8,65535,16711935,16777215,252645135,858993459,1431655765],[(2,191),(3,1),(61,1),(101,5),(103,3),(131,11),(133,17),(135,15),(171,59),(173,65),(175,63),(5,1),(6,143),(86,1),(87,1),(107,1),(109,9),(111,7),(139,13),(141,21),(143,19),(179,61),(181,69),(183,67),(10,0),(11,0),(117,5),(119,5),(145,11),(147,11),(149,17),(151,17),(185,59),(187,59),(189,65),(191,65),(13,5),(14,95),(15,95),(159,31),(195,47),(199,79),(17,17),(18,47),(19,47),(203,95),(207,127),(21,65)]),([8,65535,16711935,252645135,858993459,1431655765],[(2,191),(3,191),(75,3),(79,3),(99,15),(103,15),(131,63),(135,63),(5,1),(6,143),(7,143),(83,7),(87,7),(107,19),(111,19),(139,67),(143,67),(9,5),(10,95),(11,95),(115,31),(119,31),(147,79),(151,79),(13,17),(14,47),(15,47),(155,127),(159,127),(17,65)]),([8,65535,16711935,252645135,858993459,1431655765,2863311530],[(2,191),(3,35),(75,3),(79,3),(99,15),(103,15),(131,63),(134,63),(135,63),(5,1),(6,143),(7,23),(83,7),(87,7),(107,19),(111,19),(138,1),(139,67),(142,67),(143,67),(178,1),(179,1),(182,1),(183,1),(9,5),(10,95),(11,11),(115,31),(119,31),(146,5),(147,79),(150,79),(151,79),(186,5),(187,5),(190,5),(191,5),(13,17),(14,47),(154,17),(155,127),(158,127),(159,127),(194,17),(195,17),(198,17),(199,17),(17,65),(18,66),(19,66),(21,66),(22,65),(23,65)])]
noncomputable def K_31 : List (List ℕ × List (ℕ × ℕ)) := [([8,65535,16711935,252645135,858993459,2863311530],[(2,35),(3,35),(75,3),(79,3),(99,15),(103,15),(5,1),(6,23),(7,23),(83,7),(87,7),(107,19),(111,19),(139,1),(143,1),(9,5),(10,11),(11,11),(115,31),(119,31),(147,5),(151,5),(13,17),(155,17),(159,17),(17,66)]),([9,65535,16711935,252645135,858993459,1431655765],[(2,191),(3,191),(75,3),(79,3),(99,15),(103,15),(131,63),(135,63),(5,1),(6,143),(7,143),(83,7),(87,7),(107,19),(111,19),(139,67),(143,67),(9,5),(10,95),(11,95),(115,31),(119,31),(147,79),(151,79),(13,17),(14,47),(15,47),(155,127),(159,127),(17,65)])]
theorem c_0 : K_0.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_1 : K_1.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_2 : K_2.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_3 : K_3.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_4 : K_4.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_5 : K_5.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_6 : K_6.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_7 : K_7.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_8 : K_8.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_9 : K_9.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_10 : K_10.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_11 : K_11.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_12 : K_12.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_13 : K_13.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_14 : K_14.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_15 : K_15.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_16 : K_16.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_17 : K_17.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_18 : K_18.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_19 : K_19.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_20 : K_20.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_21 : K_21.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_22 : K_22.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_23 : K_23.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_24 : K_24.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_25 : K_25.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_26 : K_26.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_27 : K_27.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_28 : K_28.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_29 : K_29.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_30 : K_30.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
theorem c_31 : K_31.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hK_cert : T_cert.toList = (((((K_0 ++ K_1) ++ (K_2 ++ K_3)) ++ ((K_4 ++ K_5) ++ (K_6 ++ K_7))) ++ (((K_8 ++ K_9) ++ (K_10 ++ K_11)) ++ ((K_12 ++ K_13) ++ (K_14 ++ K_15)))) ++ ((((K_16 ++ K_17) ++ (K_18 ++ K_19)) ++ ((K_20 ++ K_21) ++ (K_22 ++ K_23))) ++ (((K_24 ++ K_25) ++ (K_26 ++ K_27)) ++ ((K_28 ++ K_29) ++ (K_30 ++ K_31))))).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover (p := stepOK M_ Y_ PD_ PM_ G_ T_cert) T_cert _ hK_cert ((all_app (all_app (all_app (all_app (all_app c_0 c_1) (all_app c_2 c_3)) (all_app (all_app c_4 c_5) (all_app c_6 c_7))) (all_app (all_app (all_app c_8 c_9) (all_app c_10 c_11)) (all_app (all_app c_12 c_13) (all_app c_14 c_15)))) (all_app (all_app (all_app (all_app c_16 c_17) (all_app c_18 c_19)) (all_app (all_app c_20 c_21) (all_app c_22 c_23))) (all_app (all_app (all_app c_24 c_25) (all_app c_26 c_27)) (all_app (all_app c_28 c_29) (all_app c_30 c_31))))))

theorem lb : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun v : Fin 5 → Bool => (List.ofFn v).all id || (List.ofFn v).all (fun b => !b)) s → 10 ≤ s :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 0, pt 5 1, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.L_meta_115634_aux

set_option maxRecDepth 100000 in
open PEqualNP.Outside.L_meta_115634_aux in
theorem PEqualNP.Outside.L_meta_115634 : ¬ PEqualNP.MetaComplexity.HasCircuitSize 5
    (fun v : Fin 5 → Bool => (List.ofFn v).all id || (List.ofFn v).all (fun b => !b))
    9 :=
  fun h => absurd (lb _ h) (by decide)
