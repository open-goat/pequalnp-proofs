import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104279__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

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

def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)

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
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) &&
    (ws.length != t + 1 || monoOK pM ws) && distOK pD ws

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

def table : ℕ := 18446744043644779256 * 18446744073709551616 + 18446743798831644672

def target (x : Fin 7 → Bool) : Bool := table.testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩,
    ⟨.or, [1, 3]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [4, 13]⟩,
    ⟨.and, [6, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 10 := by
  refine ⟨witness, ?_, by decide +kernel, by intro x; revert x; decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def nodesOK (p : List ℕ → Bool) : BT → Bool
  | .lf => true
  | .nd l k r => p k && (nodesOK p l && nodesOK p r)

theorem nodesGood {p : List ℕ → Bool} (T : BT) {x : List ℕ}
    (h : nodesOK p T = true) (hx : T.mem x = true) : p x = true := by
  induction T with
  | lf => simp [BT.mem] at hx
  | nd l k r ihl ihr =>
    simp only [nodesOK, Bool.and_eq_true] at h
    simp only [BT.mem, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · rw [leqL_eq x k hx]
      exact h.1
    · split at hx
      · exact ihl h.2.1 hx
      · exact ihr h.2.2 hx

theorem nodesBranch {p : List ℕ → Bool} {l r : BT} {k : List ℕ}
    (hk : p k = true) (hl : nodesOK p l = true) (hr : nodesOK p r = true) :
    nodesOK p (BT.nd l k r) = true := by
  simp [nodesOK, hk, hl, hr]

def word (lo hi : ℕ) : ℕ := lo + hi * 2 ^ 64

def w0 : ℕ := 0
def w1 : ℕ := 4294967295
def w2 : ℕ := 281470681808895
def w3 : ℕ := 71777214294589695
def w4 : ℕ := 1085102592571150095
def w5 : ℕ := 3689348814741910323
def w6 : ℕ := 6148914691236517205
def w7 : ℕ := 12297829382473034410
def w8 : ℕ := 14757395258967641292
def w9 : ℕ := 17361641481138401520
def w10 : ℕ := 18374966859414961920
def w11 : ℕ := 18446462603027742720
def w12 : ℕ := 18446744069414584320
def w13 : ℕ := 18446744073709551615
def w14 : ℕ := word 65535 65535
def w15 : ℕ := word 16711935 16711935
def w16 : ℕ := word 252645135 252645135
def w17 : ℕ := word 858993459 858993459
def w18 : ℕ := word 1431655765 1431655765
def w19 : ℕ := word 2863311530 2863311530
def w20 : ℕ := word 3435973836 3435973836
def w21 : ℕ := word 4042322160 4042322160
def w22 : ℕ := word 4278255360 4278255360
def w23 : ℕ := word 4294901760 4294901760
def w24 : ℕ := word 0 4294967295
def w25 : ℕ := word 4294967295 4294967295
def w26 : ℕ := word 18446744073709551615 4294967295
def w27 : ℕ := word 876173328588 876173328588
def w28 : ℕ := word 1095216660735 1095216660735
def w29 : ℕ := word 11038065953290 11038065953290
def w30 : ℕ := word 16557098929935 16557098929935
def w31 : ℕ := word 56294136361779 56294136361779
def w32 : ℕ := word 93823560602965 93823560602965
def w33 : ℕ := word 0 187647121205930
def w34 : ℕ := word 187647121205930 187647121205930
def w35 : ℕ := word 12297829382473034410 187647121205930
def w36 : ℕ := word 187649984473770 187649984473770
def w37 : ℕ := word 225176545447116 225176545447116
def w38 : ℕ := word 14757395258967641292 225176545447116
def w39 : ℕ := word 225179981368524 225179981368524
def w40 : ℕ := word 264913582878960 264913582878960
def w41 : ℕ := word 17361641481138401520 264913582878960
def w42 : ℕ := word 264917625139440 264917625139440
def w43 : ℕ := word 275951648832250 275951648832250
def w44 : ℕ := word 280375465148160 280375465148160
def w45 : ℕ := word 18374966859414961920 280375465148160
def w46 : ℕ := word 280379743338240 280379743338240
def w47 : ℕ := word 281251638476748 281251638476748
def w48 : ℕ := word 281470681743360 281470681743360
def w49 : ℕ := word 18446744069414584320 281470681743360
def w50 : ℕ := word 0 281470681808895
def w51 : ℕ := word 281470681808895 281470681808895
def w52 : ℕ := word 18446744073709551615 281470681808895
def w53 : ℕ := word 0 281474976710655
def w54 : ℕ := word 281474976710655 281474976710655
def w55 : ℕ := word 4222189076152335 4222189076152335
def w56 : ℕ := word 14355442858917939 14355442858917939
def w57 : ℕ := word 23925738098196565 23925738098196565
def w58 : ℕ := word 47851476196393130 47851476196393130
def w59 : ℕ := word 47851479048563370 47851479048563370
def w60 : ℕ := word 48038393173158570 48038393173158570
def w61 : ℕ := word 57421771435671756 57421771435671756
def w62 : ℕ := word 14757395258967641292 57421771435671756
def w63 : ℕ := word 57421774858276044 57421774858276044
def w64 : ℕ := word 57646071807790284 57646071807790284
def w65 : ℕ := word 67555025218437360 67555025218437360
def w66 : ℕ := word 67555029245030640 67555029245030640
def w67 : ℕ := word 67818908009165040 67818908009165040
def w68 : ℕ := word 71776119077928960 71776119077928960
def w69 : ℕ := word 71776123356119040 71776123356119040
def w70 : ℕ := word 71776995251257548 71776995251257548
def w71 : ℕ := word 71777214277877760 71777214277877760
def w72 : ℕ := word 0 71777214294589695
def w73 : ℕ := word 71777214294589695 71777214294589695
def w74 : ℕ := word 18446744073709551615 71777214294589695
def w75 : ℕ := word 0 71777218572845055
def w76 : ℕ := word 71777218572845055 71777218572845055
def w77 : ℕ := word 72057589759737855 72057589759737855
def w78 : ℕ := word 217020518514230019 217020518514230019
def w79 : ℕ := word 361700864190383365 361700864190383365
def w80 : ℕ := word 0 723401728380766730
def w81 : ℕ := word 723401728380766730 723401728380766730
def w82 : ℕ := word 12297829382473034410 723401728380766730
def w83 : ℕ := word 723401731075648170 723401731075648170
def w84 : ℕ := word 723578337436019370 723578337436019370
def w85 : ℕ := word 768438411859724970 768438411859724970
def w86 : ℕ := word 868082074056920076 868082074056920076
def w87 : ℕ := word 14757395258967641292 868082074056920076
def w88 : ℕ := word 868294004923223244 868294004923223244
def w89 : ℕ := word 922126094231669964 922126094231669964
def w90 : ℕ := word 1080880403494997760 1080880403494997760
def w91 : ℕ := word 18374966859414961920 1080880403494997760
def w92 : ℕ := word 1081144286285725440 1081144286285725440
def w93 : ℕ := word 1085086035472220160 1085086035472220160
def w94 : ℕ := word 18446462603027742720 1085086035472220160
def w95 : ℕ := word 1085097073538173450 1085097073538173450
def w96 : ℕ := word 1085102592318504960 1085102592318504960
def w97 : ℕ := word 18446744069414584320 1085102592318504960
def w98 : ℕ := word 0 1085102592571150095
def w99 : ℕ := word 1085102592571150095 1085102592571150095
def w100 : ℕ := word 18446744073709551615 1085102592571150095
def w101 : ℕ := word 1085102596613472255 1085102596613472255
def w102 : ℕ := word 1085367506154029055 1085367506154029055
def w103 : ℕ := word 1152640029898506240 1152640029898506240
def w104 : ℕ := word 1152657617789587455 1152657617789587455
def w105 : ℕ := word 1229782938247303441 1229782938247303441
def w106 : ℕ := word 2459565876494606882 2459565876494606882
def w107 : ℕ := word 2459715994191571626 2459715994191571626
def w108 : ℕ := word 3038287259199220266 3038287259199220266
def w109 : ℕ := word 3472328296227680304 3472328296227680304
def w110 : ℕ := word 3472540227093983472 3472540227093983472
def w111 : ℕ := word 3674993371882992384 3674993371882992384
def w112 : ℕ := word 3675217672255110912 3675217672255110912
def w113 : ℕ := word 3689292520605548544 3689292520605548544
def w114 : ℕ := word 3689348813882916864 3689348813882916864
def w115 : ℕ := word 0 3689348814741910323
def w116 : ℕ := word 3689348814741910323 3689348814741910323
def w117 : ℕ := word 18446744073709551615 3689348814741910323
def w118 : ℕ := word 3689348818177884159 3689348818177884159
def w119 : ℕ := word 3689573991287357439 3689573991287357439
def w120 : ℕ := word 3746770586177582079 3746770586177582079
def w121 : ℕ := word 4539697694678990592 4539697694678990592
def w122 : ℕ := word 4557361348983324672 4557361348983324672
def w123 : ℕ := word 4557430888798830399 4557430888798830399
def w124 : ℕ := word 4919131752989213764 4919131752989213764
def w125 : ℕ := word 4919281870686178508 4919281870686178508
def w126 : ℕ := word 4957412933946328268 4957412933946328268
def w127 : ℕ := word 5787213827046133840 5787213827046133840
def w128 : ℕ := word 5787390436101386480 5787390436101386480
def w129 : ℕ := word 5832250510525092080 5832250510525092080
def w130 : ℕ := word 6124988953138320640 6124988953138320640
def w131 : ℕ := word 6125175870115086080 6125175870115086080
def w132 : ℕ := word 6148820867675914240 6148820867675914240
def w133 : ℕ := word 6148914689804861440 6148914689804861440
def w134 : ℕ := word 18446744069414584320 6148914689804861440
def w135 : ℕ := word 0 6148914691236517205
def w136 : ℕ := word 6148914691236517205 6148914691236517205
def w137 : ℕ := word 18446744073709551615 6148914691236517205
def w138 : ℕ := word 6148914694099828735 6148914694099828735
def w139 : ℕ := word 6149102338357723135 6149102338357723135
def w140 : ℕ := word 6196671613727866880 6196671613727866880
def w141 : ℕ := word 6196766167432910335 6196766167432910335
def w142 : ℕ := word 6872316419617283935 6872316419617283935
def w143 : ℕ := word 8608480567731124087 8608480567731124087
def w144 : ℕ := word 9259542123273814144 9259542123273814144
def w145 : ℕ := word 9799982325021313024 9799982325021313024
def w146 : ℕ := word 9838113388281462784 9838113388281462784
def w147 : ℕ := word 9838263503687778304 9838263503687778304
def w148 : ℕ := word 0 9838263505978427528
def w149 : ℕ := word 9838263505978427528 9838263505978427528
def w150 : ℕ := word 14757395258967641292 9838263505978427528
def w151 : ℕ := word 9838263506551089834 9838263506551089834
def w152 : ℕ := word 9838301035402668714 9838301035402668714
def w153 : ℕ := word 9838338564826909900 9838338564826909900
def w154 : ℕ := word 9857404096456984780 9857404096456984780
def w155 : ℕ := word 9982943851654580874 9982943851654580874
def w156 : ℕ := word 11529390970613309440 11529390970613309440
def w157 : ℕ := word 11574251045037015040 11574251045037015040
def w158 : ℕ := word 11574427651397386240 11574427651397386240
def w159 : ℕ := word 0 11574427654092267680
def w160 : ℕ := word 11574427654092267680 11574427654092267680
def w161 : ℕ := word 11574438692158220970 11574438692158220970
def w162 : ℕ := word 11574515958619894000 11574515958619894000
def w163 : ℕ := word 12153149036796881064 12153149036796881064
def w164 : ℕ := word 12249790989299875840 12249790989299875840
def w165 : ℕ := word 12249977903424471040 12249977903424471040
def w166 : ℕ := word 0 12249977906276641280
def w167 : ℕ := word 12249977906276641280 12249977906276641280
def w168 : ℕ := word 12249978636421081770 12249978636421081770
def w169 : ℕ := word 12250071364765024000 12250071364765024000
def w170 : ℕ := word 12252792698994076170 12252792698994076170
def w171 : ℕ := word 0 12288259087233755784
def w172 : ℕ := word 9838263505978427528 12288259087233755784
def w173 : ℕ := word 12249977906276641280 12288259087233755784
def w174 : ℕ := word 12288259087233755784 12288259087233755784
def w175 : ℕ := word 18432388630850633676 12288259087233755784
def w176 : ℕ := word 12295014589755599520 12295014589755599520
def w177 : ℕ := word 12297266423929547432 12297266423929547432
def w178 : ℕ := word 12297641732488560640 12297641732488560640
def w179 : ℕ := word 0 12297641735351828480
def w180 : ℕ := word 12297641735351828480 12297641735351828480
def w181 : ℕ := word 12297652773417781770 12297652773417781770
def w182 : ℕ := word 12297791853048793224 12297791853048793224
def w183 : ℕ := word 12297818344407081120 12297818344407081120
def w184 : ℕ := word 12297828652328593920 12297828652328593920
def w185 : ℕ := word 12297829236444146312 12297829236444146312
def w186 : ℕ := word 0 12297829379609722880
def w187 : ℕ := word 12297829379609722880 12297829379609722880
def w188 : ℕ := word 12297829379609766570 12297829379609766570
def w189 : ℕ := word 12297829379778152970 12297829379778152970
def w190 : ℕ := word 12297829381900372104 12297829381900372104
def w191 : ℕ := word 12297829382304604320 12297829382304604320
def w192 : ℕ := word 12297829382461893120 12297829382461893120
def w193 : ℕ := word 12297829382470806152 12297829382470806152
def w194 : ℕ := word 12297829382472990720 12297829382472990720
def w195 : ℕ := word 0 12297829382473034410
def w196 : ℕ := word 2863311530 12297829382473034410
def w197 : ℕ := word 187647121205930 12297829382473034410
def w198 : ℕ := word 47851476196393130 12297829382473034410
def w199 : ℕ := word 723401728380766730 12297829382473034410
def w200 : ℕ := word 2459565876494606882 12297829382473034410
def w201 : ℕ := word 9259542123273814144 12297829382473034410
def w202 : ℕ := word 9799982325021313024 12297829382473034410
def w203 : ℕ := word 9838113388281462784 12297829382473034410
def w204 : ℕ := word 9838263503687778304 12297829382473034410
def w205 : ℕ := word 9838263505978427528 12297829382473034410
def w206 : ℕ := word 11529390970613309440 12297829382473034410
def w207 : ℕ := word 11574251045037015040 12297829382473034410
def w208 : ℕ := word 11574427651397386240 12297829382473034410
def w209 : ℕ := word 11574427654092267680 12297829382473034410
def w210 : ℕ := word 12153149036796881064 12297829382473034410
def w211 : ℕ := word 12249790989299875840 12297829382473034410
def w212 : ℕ := word 12249977903424471040 12297829382473034410
def w213 : ℕ := word 12249977906276641280 12297829382473034410
def w214 : ℕ := word 12288259087233755784 12297829382473034410
def w215 : ℕ := word 12295014589755599520 12297829382473034410
def w216 : ℕ := word 12297641732488560640 12297829382473034410
def w217 : ℕ := word 12297641735351828480 12297829382473034410
def w218 : ℕ := word 12297791853048793224 12297829382473034410
def w219 : ℕ := word 12297818344407081120 12297829382473034410
def w220 : ℕ := word 12297828652328593920 12297829382473034410
def w221 : ℕ := word 12297829379609722880 12297829382473034410
def w222 : ℕ := word 12297829381900372104 12297829382473034410
def w223 : ℕ := word 12297829382304604320 12297829382473034410
def w224 : ℕ := word 12297829382461893120 12297829382473034410
def w225 : ℕ := word 12297829382472990720 12297829382473034410
def w226 : ℕ := word 12297829382473034410 12297829382473034410
def w227 : ℕ := word 12297829383904690175 12297829382473034410
def w228 : ℕ := word 12297923206033637375 12297829382473034410
def w229 : ℕ := word 12321755120571230975 12297829382473034410
def w230 : ℕ := word 12659530246663417775 12297829382473034410
def w231 : ℕ := word 13527612320720337851 12297829382473034410
def w232 : ℕ := word 17216961135462248174 12297829382473034410
def w233 : ℕ := word 18085043209519168250 12297829382473034410
def w234 : ℕ := word 18422818335611355050 12297829382473034410
def w235 : ℕ := word 18446650250148948650 12297829382473034410
def w236 : ℕ := word 18446744072277895850 12297829382473034410
def w237 : ℕ := word 18446744073709551615 12297829382473034410
def w238 : ℕ := word 12297829383820475130 12297829383820475130
def w239 : ℕ := word 12297829383904668330 12297829383904668330
def w240 : ℕ := word 12297829383904690175 12297829383904690175
def w241 : ℕ := word 12297917687000660730 12297917687000660730
def w242 : ℕ := word 12297923206033637375 12297923206033637375
def w243 : ℕ := word 12302614530092673723 12302614530092673723
def w244 : ℕ := word 12320347724212513530 12320347724212513530
def w245 : ℕ := word 12321754755499010730 12321754755499010730
def w246 : ℕ := word 12321755120571230975 12321755120571230975
def w247 : ℕ := word 12659524727630441130 12659524727630441130
def w248 : ℕ := word 12659530246663417775 12659530246663417775
def w249 : ℕ := word 13455272147882261178 13455272147882261178
def w250 : ℕ := word 13527593556008217258 13527593556008217258
def w251 : ℕ := word 13527612320434006698 13527612320434006698
def w252 : ℕ := word 13527612320720337851 13527612320720337851
def w253 : ℕ := word 13835269164735971328 13835269164735971328
def w254 : ℕ := word 13889101254044418048 13889101254044418048
def w255 : ℕ := word 13889313181676863488 13889313181676863488
def w256 : ℕ := word 0 13889313184910721216
def w257 : ℕ := word 13889313184910721216 13889313184910721216
def w258 : ℕ := word 13889326430589865164 13889326430589865164
def w259 : ℕ := word 13889366167627297008 13889366167627297008
def w260 : ℕ := word 13892690936171643084 13892690936171643084
def w261 : ℕ := word 14468034566537382024 14468034566537382024
def w262 : ℕ := word 13889313184910721216 14468034567615334600
def w263 : ℕ := word 14468034567615334600 14468034567615334600
def w264 : ℕ := word 14699749187159851008 14699749187159851008
def w265 : ℕ := word 14699973484109365248 14699973484109365248
def w266 : ℕ := word 0 14699973487531969536
def w267 : ℕ := word 14699973487531969536 14699973487531969536
def w268 : ℕ := word 14699974363705298124 14699974363705298124
def w269 : ℕ := word 14700029562624999168 14700029562624999168
def w270 : ℕ := word 14738254668489084040 14738254668489084040
def w271 : ℕ := word 14754017507706719424 14754017507706719424
def w272 : ℕ := word 14756269341880667336 14756269341880667336
def w273 : ℕ := word 14757170078986272768 14757170078986272768
def w274 : ℕ := word 0 14757170082422194176
def w275 : ℕ := word 14757170082422194176 14757170082422194176
def w276 : ℕ := word 14757170958595522764 14757170958595522764
def w277 : ℕ := word 14757320200119158920 14757320200119158920
def w278 : ℕ := word 14757382013288497344 14757382013288497344
def w279 : ℕ := word 14757390843741259976 14757390843741259976
def w280 : ℕ := word 14757394382794312704 14757394382794312704
def w281 : ℕ := word 0 14757395255531667456
def w282 : ℕ := word 14757395255531667456 14757395255531667456
def w283 : ℕ := word 14757395255531719884 14757395255531719884
def w284 : ℕ := word 14757395255545037004 14757395255545037004
def w285 : ℕ := word 14757395255733783564 14757395255733783564
def w286 : ℕ := word 14757395255531667456 14757395257822316680
def w287 : ℕ := word 14757395257822316680 14757395257822316680
def w288 : ℕ := word 14757395258765525184 14757395258765525184
def w289 : ℕ := word 14757395258900269256 14757395258900269256
def w290 : ℕ := word 14757395258954271744 14757395258954271744
def w291 : ℕ := word 14757395258963184776 14757395258963184776
def w292 : ℕ := word 14757395258967588864 14757395258967588864
def w293 : ℕ := word 14757395258967623816 14757395258967623816
def w294 : ℕ := word 0 14757395258967641292
def w295 : ℕ := word 225176545447116 14757395258967641292
def w296 : ℕ := word 57421771435671756 14757395258967641292
def w297 : ℕ := word 9838263505978427528 14757395258967641292
def w298 : ℕ := word 13889313181676863488 14757395258967641292
def w299 : ℕ := word 13889313184910721216 14757395258967641292
def w300 : ℕ := word 14468034567615334600 14757395258967641292
def w301 : ℕ := word 14699973487531969536 14757395258967641292
def w302 : ℕ := word 14754017507706719424 14757395258967641292
def w303 : ℕ := word 14757170082422194176 14757395258967641292
def w304 : ℕ := word 14757382013288497344 14757395258967641292
def w305 : ℕ := word 14757395255531667456 14757395258967641292
def w306 : ℕ := word 14757395257822316680 14757395258967641292
def w307 : ℕ := word 14757395258765525184 14757395258967641292
def w308 : ℕ := word 14757395258954271744 14757395258967641292
def w309 : ℕ := word 14757395258967588864 14757395258967641292
def w310 : ℕ := word 14757395258967641292 14757395258967641292
def w311 : ℕ := word 14757395259826634751 14757395258967641292
def w312 : ℕ := word 14974415777481871311 14757395258967641292
def w313 : ℕ := word 18432388630850633676 14757395258967641292
def w314 : ℕ := word 18446687779573189836 14757395258967641292
def w315 : ℕ := word 18446744073709551615 14757395258967641292
def w316 : ℕ := word 14757395259253972445 14757395259253972445
def w317 : ℕ := word 14757395259776105724 14757395259776105724
def w318 : ℕ := word 14757395259823292364 14757395259823292364
def w319 : ℕ := word 14757395259826621644 14757395259826621644
def w320 : ℕ := word 14757395259826634751 14757395259826634751
def w321 : ℕ := word 14757451334060670924 14757451334060670924
def w322 : ℕ := word 14757451553104003071 14757451553104003071
def w323 : ℕ := word 14771750482783227084 14771750482783227084
def w324 : ℕ := word 14771750701826559231 14771750701826559231
def w325 : ℕ := word 14829735431805717965 14829735431805717965
def w326 : ℕ := word 14973571339666640844 14973571339666640844
def w327 : ℕ := word 14974412466062085324 14974412466062085324
def w328 : ℕ := word 14974415777481871311 14974415777481871311
def w329 : ℕ := word 15982393049595305420 15982393049595305420
def w330 : ℕ := word 15987159432502824140 15987159432502824140
def w331 : ℕ := word 14757395258967641292 15987178197214944733
def w332 : ℕ := word 15987178197214944733 15987178197214944733
def w333 : ℕ := word 16204198715729174752 16204198715729174752
def w334 : ℕ := word 16909585770718358186 16909585770718358186
def w335 : ℕ := word 16918030148870662856 16918030148870662856
def w336 : ℕ := word 16927529800487840426 16927529800487840426
def w337 : ℕ := word 16927600443031988906 16927600443031988906
def w338 : ℕ := word 0 16927600444109941482
def w339 : ℕ := word 12297829382473034410 16927600444109941482
def w340 : ℕ := word 13889313184910721216 16927600444109941482
def w341 : ℕ := word 16927600444109941482 16927600444109941482
def w342 : ℕ := word 17063273453090303180 17063273453090303180
def w343 : ℕ := word 17072245467975044300 17072245467975044300
def w344 : ℕ := word 14757395258967641292 17072280789786094828
def w345 : ℕ := word 17072280789786094828 17072280789786094828
def w346 : ℕ := word 17149969068787297792 17149969068787297792
def w347 : ℕ := word 17197745778192984746 17197745778192984746
def w348 : ℕ := word 17197820543842822826 17197820543842822826
def w349 : ℕ := word 17197820544983690922 17197820544983690922
def w350 : ℕ := word 17207353456827616460 17207353456827616460
def w351 : ℕ := word 17207390839652535500 17207390839652535500
def w352 : ℕ := word 14757395258967641292 17207390840222969548
def w353 : ℕ := word 17207390840222969548 17207390840222969548
def w354 : ℕ := word 17216698429492559872 17216698429492559872
def w355 : ℕ := word 17216886075468458666 17216886075468458666
def w356 : ℕ := word 0 17216886076613765802
def w357 : ℕ := word 12297829382473034410 17216886076613765802
def w358 : ℕ := word 14757170082422194176 17216886076613765802
def w359 : ℕ := word 17216886076613765802 17216886076613765802
def w360 : ℕ := word 17216923605465353420 17216923605465353420
def w361 : ℕ := word 14757395258967641292 17216923606038006988
def w362 : ℕ := word 17216923606038006988 17216923606038006988
def w363 : ℕ := word 17216956720235866858 17216956720235866858
def w364 : ℕ := word 17216960989433360076 17216960989433360076
def w365 : ℕ := word 17216961131453612032 17216961131453612032
def w366 : ℕ := word 17216961134316923562 17216961134316923562
def w367 : ℕ := word 17216961134889585868 17216961134889585868
def w368 : ℕ := word 0 17216961135462248174
def w369 : ℕ := word 12297829382473034410 17216961135462248174
def w370 : ℕ := word 14757395258967641292 17216961135462248174
def w371 : ℕ := word 17216961135462248174 17216961135462248174
def w372 : ℕ := word 17293822573129236480 17293822573129236480
def w373 : ℕ := word 17294086451893370880 17294086451893370880
def w374 : ℕ := word 0 17294086455919964160
def w375 : ℕ := word 17294086455919964160 17294086455919964160
def w376 : ℕ := word 17294087486712115440 17294087486712115440
def w377 : ℕ := word 17294102948594384640 17294102948594384640
def w378 : ℕ := word 17339123139398922400 17339123139398922400
def w379 : ℕ := word 17348130476094714048 17348130476094714048
def w380 : ℕ := word 17361376563513262080 17361376563513262080
def w381 : ℕ := word 0 17361376567555522560
def w382 : ℕ := word 17361376567555522560 17361376567555522560
def w383 : ℕ := word 17361553176610775200 17361553176610775200
def w384 : ℕ := word 17361588498421825728 17361588498421825728
def w385 : ℕ := word 17361640450346250240 17361640450346250240
def w386 : ℕ := word 0 17361641477096079360
def w387 : ℕ := word 17361641477096079360 17361641477096079360
def w388 : ℕ := word 17361641477096141040 17361641477096141040
def w389 : ℕ := word 17361641479790960800 17361641479790960800
def w390 : ℕ := word 17361641480329937088 17361641480329937088
def w391 : ℕ := word 17361641481122672640 17361641481122672640
def w392 : ℕ := word 17361641481138339840 17361641481138339840
def w393 : ℕ := word 0 17361641481138401520
def w394 : ℕ := word 264913582878960 17361641481138401520
def w395 : ℕ := word 67555025218437360 17361641481138401520
def w396 : ℕ := word 11574427654092267680 17361641481138401520
def w397 : ℕ := word 13889313181676863488 17361641481138401520
def w398 : ℕ := word 13889313184910721216 17361641481138401520
def w399 : ℕ := word 16204198715729174752 17361641481138401520
def w400 : ℕ := word 17294086455919964160 17361641481138401520
def w401 : ℕ := word 17348130476094714048 17361641481138401520
def w402 : ℕ := word 17361376567555522560 17361641481138401520
def w403 : ℕ := word 17361588498421825728 17361641481138401520
def w404 : ℕ := word 17361641477096079360 17361641481138401520
def w405 : ℕ := word 17361641479790960800 17361641481138401520
def w406 : ℕ := word 17361641480329937088 17361641481138401520
def w407 : ℕ := word 17361641481122672640 17361641481138401520
def w408 : ℕ := word 17361641481138339840 17361641481138401520
def w409 : ℕ := word 17361641481138401520 17361641481138401520
def w410 : ℕ := word 17361641481391046655 17361641481138401520
def w411 : ℕ := word 17578661999652631539 17361641481138401520
def w412 : ℕ := word 18442521884633399280 17361641481138401520
def w413 : ℕ := word 18446727516610621680 17361641481138401520
def w414 : ℕ := word 18446744073709551615 17361641481138401520
def w415 : ℕ := word 17361641481391042800 17361641481391042800
def w416 : ℕ := word 17361641481391046655 17361641481391046655
def w417 : ℕ := word 17361652519204354810 17361652519204354810
def w418 : ℕ := word 17361658038237331455 17361658038237331455
def w419 : ℕ := word 17365863605790044400 17365863605790044400
def w420 : ℕ := word 17365863670214553855 17365863670214553855
def w421 : ℕ := word 17578658688232845552 17578658688232845552
def w422 : ℕ := word 17578661999652631539 17578661999652631539
def w423 : ℕ := word 17723336826295808240 17723336826295808240
def w424 : ℕ := word 17723342345328784885 17723342345328784885
def w425 : ℕ := word 17938111029669066992 17938111029669066992
def w426 : ℕ := word 17940354033390252272 17940354033390252272
def w427 : ℕ := word 17361641481138401520 17940362863843014904
def w428 : ℕ := word 17940362863843014904 17940362863843014904
def w429 : ℕ := word 18014673391583296000 18014673391583296000
def w430 : ℕ := word 18062436906849446570 18062436906849446570
def w431 : ℕ := word 18062524866437491370 18062524866437491370
def w432 : ℕ := word 0 18062524867779689130
def w433 : ℕ := word 12297829382473034410 18062524867779689130
def w434 : ℕ := word 17294086455919964160 18062524867779689130
def w435 : ℕ := word 18062524867779689130 18062524867779689130
def w436 : ℕ := word 18070969244585601672 18070969244585601672
def w437 : ℕ := word 14468034567615334600 18070969245931993800
def w438 : ℕ := word 17348130476094714048 18070969245931993800
def w439 : ℕ := word 18070969245931993800 18070969245931993800
def w440 : ℕ := word 18080539541171272426 18080539541171272426
def w441 : ℕ := word 18082217421685453040 18082217421685453040
def w442 : ℕ := word 18082228416633958640 18082228416633958640
def w443 : ℕ := word 17361641481138401520 18082228416801733360
def w444 : ℕ := word 18082228416801733360 18082228416801733360
def w445 : ℕ := word 17361641481138401520 18084480250975681272
def w446 : ℕ := word 18082228416801733360 18084480250975681272
def w447 : ℕ := word 18084480250975681272 18084480250975681272
def w448 : ℕ := word 18084767257870336000 18084767257870336000
def w449 : ℕ := word 18084954903644121770 18084954903644121770
def w450 : ℕ := word 0 18084954904991541930
def w451 : ℕ := word 12297829382473034410 18084954904991541930
def w452 : ℕ := word 17361376567555522560 18084954904991541930
def w453 : ℕ := word 18084954904991541930 18084954904991541930
def w454 : ℕ := word 18084988019189401800 18084988019189401800
def w455 : ℕ := word 18085025548613642986 18085025548613642986
def w456 : ℕ := word 18085032171284787440 18085032171284787440
def w457 : ℕ := word 17361641481138401520 18085032171453214960
def w458 : ℕ := word 18085032171453214960 18085032171453214960
def w459 : ℕ := word 18085042865921784490 18085042865921784490
def w460 : ℕ := word 18085042994770803400 18085042994770803400
def w461 : ℕ := word 18085043166569495280 18085043166569495280
def w462 : ℕ := word 18085043205308416000 18085043205308416000
def w463 : ℕ := word 0 18085043208171727530
def w464 : ℕ := word 12297829382473034410 18085043208171727530
def w465 : ℕ := word 17361641477096079360 18085043208171727530
def w466 : ℕ := word 18085043208171727530 18085043208171727530
def w467 : ℕ := word 18085043209249680106 18085043209249680106
def w468 : ℕ := word 18085043209350738160 18085043209350738160
def w469 : ℕ := word 18085043209513925290 18085043209513925290
def w470 : ℕ := word 18085043209519147690 18085043209519147690
def w471 : ℕ := word 0 18085043209519168250
def w472 : ℕ := word 12297829382473034410 18085043209519168250
def w473 : ℕ := word 14468034567615334600 18085043209519168250
def w474 : ℕ := word 16927600444109941482 18085043209519168250
def w475 : ℕ := word 17361641481138401520 18085043209519168250
def w476 : ℕ := word 17940362863843014904 18085043209519168250
def w477 : ℕ := word 18014673391583296000 18085043209519168250
def w478 : ℕ := word 18062524867779689130 18085043209519168250
def w479 : ℕ := word 18082228416801733360 18085043209519168250
def w480 : ℕ := word 18084767257870336000 18085043209519168250
def w481 : ℕ := word 18084954904991541930 18085043209519168250
def w482 : ℕ := word 18085032171453214960 18085043209519168250
def w483 : ℕ := word 18085043205308416000 18085043209519168250
def w484 : ℕ := word 18085043208171727530 18085043209519168250
def w485 : ℕ := word 18085043209350738160 18085043209519168250
def w486 : ℕ := word 18085043209519168250 18085043209519168250
def w487 : ℕ := word 18446744073709551615 18085043209519168250
def w488 : ℕ := word 18158790778715962368 18158790778715962368
def w489 : ℕ := word 18216159773593488588 18216159773593488588
def w490 : ℕ := word 18216212549346315468 18216212549346315468
def w491 : ℕ := word 14757395258967641292 18216212550151634124
def w492 : ℕ := word 18216212550151634124 18216212550151634124
def w493 : ℕ := word 18226332609794863344 18226332609794863344
def w494 : ℕ := word 18226345803733070064 18226345803733070064
def w495 : ℕ := word 18226345803934399728 18226345803934399728
def w496 : ℕ := word 18229445395933298688 18229445395933298688
def w497 : ℕ := word 18229670571670293708 18229670571670293708
def w498 : ℕ := word 14757395258967641292 18229670572478745804
def w499 : ℕ := word 18229670572478745804 18229670572478745804
def w500 : ℕ := word 18229710309314064624 18229710309314064624
def w501 : ℕ := word 17361641481138401520 18229710309516177648
def w502 : ℕ := word 18229710309516177648 18229710309516177648
def w503 : ℕ := word 18229723349036891340 18229723349036891340
def w504 : ℕ := word 18229723550950883328 18229723550950883328
def w505 : ℕ := word 14757395258967641292 18229723554386857164
def w506 : ℕ := word 18229723554386857164 18229723554386857164
def w507 : ℕ := word 18229723554993205488 18229723554993205488
def w508 : ℕ := word 0 18229723555195321596
def w509 : ℕ := word 14757395258967641292 18229723555195321596
def w510 : ℕ := word 17361641481138401520 18229723555195321596
def w511 : ℕ := word 18216212550151634124 18229723555195321596
def w512 : ℕ := word 18229670572478745804 18229723555195321596
def w513 : ℕ := word 18229723555195321596 18229723555195321596
def w514 : ℕ := word 18360329937284300492 18360329937284300492
def w515 : ℕ := word 18374311181117467306 18374311181117467306
def w516 : ℕ := word 18374348710541708492 18374348710541708492
def w517 : ℕ := word 18374388447579140336 18374388447579140336
def w518 : ℕ := word 18374399485645093626 18374399485645093626
def w519 : ℕ := word 18374403900871474942 18374403900871474942
def w520 : ℕ := word 18374686479671623680 18374686479671623680
def w521 : ℕ := word 0 18374686483949813760
def w522 : ℕ := word 18374686483949813760 18374686483949813760
def w523 : ℕ := word 18374873400926579200 18374873400926579200
def w524 : ℕ := word 18374910784321932288 18374910784321932288
def w525 : ℕ := word 18374950366740541440 18374950366740541440
def w526 : ℕ := word 0 18374966855136706560
def w527 : ℕ := word 18374966855136706560 18374966855136706560
def w528 : ℕ := word 18446744069414584320 18374966855136706560
def w529 : ℕ := word 18374966855136771840 18374966855136771840
def w530 : ℕ := word 18374966855388368640 18374966855388368640
def w531 : ℕ := word 18374966855992357632 18374966855992357632
def w532 : ℕ := word 18374966855136706560 18374966857988876800
def w533 : ℕ := word 18374966857988876800 18374966857988876800
def w534 : ℕ := word 18374966858559310848 18374966858559310848
def w535 : ℕ := word 18374966859129744896 18374966859129744896
def w536 : ℕ := word 18374966859163299840 18374966859163299840
def w537 : ℕ := word 18374966859331074560 18374966859331074560
def w538 : ℕ := word 18374966859414896640 18374966859414896640
def w539 : ℕ := word 18374966859414940160 18374966859414940160
def w540 : ℕ := word 0 18374966859414961920
def w541 : ℕ := word 280375465148160 18374966859414961920
def w542 : ℕ := word 12249977906276641280 18374966859414961920
def w543 : ℕ := word 14699973487531969536 18374966859414961920
def w544 : ℕ := word 17294086455919964160 18374966859414961920
def w545 : ℕ := word 18374686483949813760 18374966859414961920
def w546 : ℕ := word 18374966855136706560 18374966859414961920
def w547 : ℕ := word 18374966857988876800 18374966859414961920
def w548 : ℕ := word 18374966858559310848 18374966859414961920
def w549 : ℕ := word 18374966859163299840 18374966859414961920
def w550 : ℕ := word 18374966859414896640 18374966859414961920
def w551 : ℕ := word 18374966859414961920 18374966859414961920
def w552 : ℕ := word 18374966859431673855 18374966859414961920
def w553 : ℕ := word 18446742978492890880 18374966859414961920
def w554 : ℕ := word 18446744073709551615 18374966859414961920
def w555 : ℕ := word 18374966859420532565 18374966859420532565
def w556 : ℕ := word 18374966859428331468 18374966859428331468
def w557 : ℕ := word 18374966859430690800 18374966859430690800
def w558 : ℕ := word 18374966859431673600 18374966859431673600
def w559 : ℕ := word 18374966859431673855 18374966859431673855
def w560 : ℕ := word 18374967735588290508 18374967735588290508
def w561 : ℕ := word 18374967954631622655 18374967954631622655
def w562 : ℕ := word 18379188984066604800 18379188984066604800
def w563 : ℕ := word 18379189048491114255 18379189048491114255
def w564 : ℕ := word 18389322083230547712 18389322083230547712
def w565 : ℕ := word 18389322302273879859 18389322302273879859
def w566 : ℕ := word 18398892232440938240 18398892232440938240
def w567 : ℕ := word 18398892597513158485 18398892597513158485
def w568 : ℕ := word 18410996206198128512 18410996206198128512
def w569 : ℕ := word 18413247456256524032 18413247456256524032
def w570 : ℕ := word 18374966859414961920 18413248040372076424
def w571 : ℕ := word 18413248040372076424 18413248040372076424
def w572 : ℕ := word 18420002855699152640 18420002855699152640
def w573 : ℕ := word 18374966859414961920 18420003542893920160
def w574 : ℕ := word 18420003542893920160 18420003542893920160
def w575 : ℕ := word 18422537230001766400 18422537230001766400
def w576 : ℕ := word 18422724875696908970 18422724875696908970
def w577 : ℕ := word 0 18422724877122972330
def w578 : ℕ := word 12297829382473034410 18422724877122972330
def w579 : ℕ := word 18374686483949813760 18422724877122972330
def w580 : ℕ := word 18422724877122972330 18422724877122972330
def w581 : ℕ := word 18422812838053214890 18422812838053214890
def w582 : ℕ := word 18422817605455773440 18422817605455773440
def w583 : ℕ := word 18374966859414961920 18422817605466914560
def w584 : ℕ := word 18422817605466914560 18422817605466914560
def w585 : ℕ := word 18422818331321958400 18422818331321958400
def w586 : ℕ := word 0 18422818334185269930
def w587 : ℕ := word 12297829382473034410 18422818334185269930
def w588 : ℕ := word 18374966855136706560 18422818334185269930
def w589 : ℕ := word 18422818334185269930 18422818334185269930
def w590 : ℕ := word 18422818335527467690 18422818335527467690
def w591 : ℕ := word 18422818335600213760 18422818335600213760
def w592 : ℕ := word 18422818335611333290 18422818335611333290
def w593 : ℕ := word 0 18422818335611355050
def w594 : ℕ := word 12297829382473034410 18422818335611355050
def w595 : ℕ := word 18374966859414961920 18422818335611355050
def w596 : ℕ := word 18422818335611355050 18422818335611355050
def w597 : ℕ := word 18429010054955990784 18429010054955990784
def w598 : ℕ := word 18429010879577128704 18429010879577128704
def w599 : ℕ := word 18374966859414961920 18429010879589711808
def w600 : ℕ := word 18429010879589711808 18429010879589711808
def w601 : ℕ := word 18431262713679772360 18431262713679772360
def w602 : ℕ := word 18429010879589711808 18431262713763659720
def w603 : ℕ := word 18431262713763659720 18431262713763659720
def w604 : ℕ := word 18432107379212156928 18432107379212156928
def w605 : ℕ := word 18432294880304474760 18432294880304474760
def w606 : ℕ := word 18432332554901966028 18432332554901966028
def w607 : ℕ := word 14757395258967641292 18432332555757604044
def w608 : ℕ := word 18432332555757604044 18432332555757604044
def w609 : ℕ := word 18432369939152957132 18432369939152957132
def w610 : ℕ := word 18432383116112624328 18432383116112624328
def w611 : ℕ := word 18432385332315749580 18432385332315749580
def w612 : ℕ := word 18432387754663935744 18432387754663935744
def w613 : ℕ := word 18374966859414961920 18432387754677305088
def w614 : ℕ := word 18432387754677305088 18432387754677305088
def w615 : ℕ := word 18432388579311026112 18432388579311026112
def w616 : ℕ := word 18432388626559008768 18432388626559008768
def w617 : ℕ := word 18432388629420092040 18432388629420092040
def w618 : ℕ := word 14757395258967641292 18432388629994982604
def w619 : ℕ := word 18432388629994982604 18432388629994982604
def w620 : ℕ := word 18432388630565416652 18432388630565416652
def w621 : ℕ := word 18432388630800301260 18432388630800301260
def w622 : ℕ := word 18432388630837264128 18432388630837264128
def w623 : ℕ := word 18432388630846177160 18432388630846177160
def w624 : ℕ := word 18432388630850620620 18432388630850620620
def w625 : ℕ := word 0 18432388630850633676
def w626 : ℕ := word 14757395258967641292 18432388630850633676
def w627 : ℕ := word 17207390840222969548 18432388630850633676
def w628 : ℕ := word 17348130476094714048 18432388630850633676
def w629 : ℕ := word 18216212550151634124 18432388630850633676
def w630 : ℕ := word 18374966859414961920 18432388630850633676
def w631 : ℕ := word 18429010879589711808 18432388630850633676
def w632 : ℕ := word 18432332555757604044 18432388630850633676
def w633 : ℕ := word 18432388626559008768 18432388630850633676
def w634 : ℕ := word 18432388629994982604 18432388630850633676
def w635 : ℕ := word 18432388630837264128 18432388630850633676
def w636 : ℕ := word 18432388630850633676 18432388630850633676
def w637 : ℕ := word 18441865175543753386 18441865175543753386
def w638 : ℕ := word 18441902704967994572 18441902704967994572
def w639 : ℕ := word 18441957903887695616 18441957903887695616
def w640 : ℕ := word 18441958780061024204 18441958780061024204
def w641 : ℕ := word 18441958926089912302 18441958926089912302
def w642 : ℕ := word 18442240478376099840 18442240478376099840
def w643 : ℕ := word 18442505391707320560 18442505391707320560
def w644 : ℕ := word 17361641481138401520 18442505391958978800
def w645 : ℕ := word 18442505391958978800 18442505391958978800
def w646 : ℕ := word 18442516387075259120 18442516387075259120
def w647 : ℕ := word 18442520853825519360 18442520853825519360
def w648 : ℕ := word 18374966859414961920 18442520853841248000
def w649 : ℕ := word 18442520853841248000 18442520853841248000
def w650 : ℕ := word 18442521678474969024 18442521678474969024
def w651 : ℕ := word 18442521880339415040 18442521880339415040
def w652 : ℕ := word 17361641481138401520 18442521884381737200
def w653 : ℕ := word 18442521884381737200 18442521884381737200
def w654 : ℕ := word 18442521884549511920 18442521884549511920
def w655 : ℕ := word 18374966859414961920 18442521884617670400
def w656 : ℕ := word 18442521884617670400 18442521884617670400
def w657 : ℕ := word 18442521884633395440 18442521884633395440
def w658 : ℕ := word 0 18442521884633399280
def w659 : ℕ := word 17361641481138401520 18442521884633399280
def w660 : ℕ := word 18374966859414961920 18442521884633399280
def w661 : ℕ := word 18429010879589711808 18442521884633399280
def w662 : ℕ := word 18442520853841248000 18442521884633399280
def w663 : ℕ := word 18442521884633399280 18442521884633399280
def w664 : ℕ := word 18445242875265067690 18445242875265067690
def w665 : ℕ := word 18445320141726740720 18445320141726740720
def w666 : ℕ := word 18445331179792694010 18445331179792694010
def w667 : ℕ := word 18445335603609009920 18445335603609009920
def w668 : ℕ := word 18445336675919506090 18445336675919506090
def w669 : ℕ := word 18445336677266946810 18445336677266946810
def w670 : ℕ := word 18445336677350834170 18445336677350834170
def w671 : ℕ := word 18445843354642861260 18445843354642861260
def w672 : ℕ := word 18445883091680293104 18445883091680293104
def w673 : ℕ := word 18445898553562562304 18445898553562562304
def w674 : ℕ := word 18445899429735890892 18445899429735890892
def w675 : ℕ := word 14757395258967641292 18445899635894321148
def w676 : ℕ := word 18432388630850633676 18445899635894321148
def w677 : ℕ := word 18445899635894321148 18445899635894321148
def w678 : ℕ := word 0 18446462598732840960
def w679 : ℕ := word 18446462598732840960 18446462598732840960
def w680 : ℕ := word 18446462598985482240 18446462598985482240
def w681 : ℕ := word 18446462601596108800 18446462601596108800
def w682 : ℕ := word 18446462602168762368 18446462602168762368
def w683 : ℕ := word 18446462602775101440 18446462602775101440
def w684 : ℕ := word 18446462603011031040 18446462603011031040
def w685 : ℕ := word 0 18446462603027742720
def w686 : ℕ := word 71776119077928960 18446462603027742720
def w687 : ℕ := word 12297641735351828480 18446462603027742720
def w688 : ℕ := word 14757170082422194176 18446462603027742720
def w689 : ℕ := word 17361376567555522560 18446462603027742720
def w690 : ℕ := word 18374686483949813760 18446462603027742720
def w691 : ℕ := word 18446462598732840960 18446462603027742720
def w692 : ℕ := word 18446462601596108800 18446462603027742720
def w693 : ℕ := word 18446462602168762368 18446462603027742720
def w694 : ℕ := word 18446462602775101440 18446462603027742720
def w695 : ℕ := word 18446462603011031040 18446462603027742720
def w696 : ℕ := word 18446462603027742720 18446462603027742720
def w697 : ℕ := word 18446462603027808255 18446462603027742720
def w698 : ℕ := word 18446742978492890880 18446462603027742720
def w699 : ℕ := word 18446744073709551615 18446462603027742720
def w700 : ℕ := word 18446462603027804400 18446462603027804400
def w701 : ℕ := word 18446462603027808255 18446462603027808255
def w702 : ℕ := word 18446463479201071308 18446463479201071308
def w703 : ℕ := word 18446463698244403455 18446463698244403455
def w704 : ℕ := word 18446473641093696010 18446473641093696010
def w705 : ℕ := word 18446479160126672655 18446479160126672655
def w706 : ℕ := word 18446518897164104499 18446518897164104499
def w707 : ℕ := word 18446556426588345685 18446556426588345685
def w708 : ℕ := word 18446603890271944832 18446603890271944832
def w709 : ℕ := word 18446612136609155072 18446612136609155072
def w710 : ℕ := word 18446462603027742720 18446612720724707464
def w711 : ℕ := word 18446612720724707464 18446612720724707464
def w712 : ℕ := word 18446638524888227840 18446638524888227840
def w713 : ℕ := word 18446462603027742720 18446639212082995360
def w714 : ℕ := word 18446639212082995360 18446639212082995360
def w715 : ℕ := word 18446649520004464640 18446649520004464640
def w716 : ℕ := word 18446462603027742720 18446649520004508160
def w717 : ℕ := word 18446649520004508160 18446649520004508160
def w718 : ℕ := word 18446462603027742720 18446650104120060552
def w719 : ℕ := word 18446649520004508160 18446650104120060552
def w720 : ℕ := word 18446650104120060552 18446650104120060552
def w721 : ℕ := word 18446650245854003200 18446650245854003200
def w722 : ℕ := word 0 18446650248717314730
def w723 : ℕ := word 12297829382473034410 18446650248717314730
def w724 : ℕ := word 18446462598732840960 18446650248717314730
def w725 : ℕ := word 18446650248717314730 18446650248717314730
def w726 : ℕ := word 18446650249862621866 18446650249862621866
def w727 : ℕ := word 18446650250064734890 18446650250064734890
def w728 : ℕ := word 18446650250143378090 18446650250143378090
def w729 : ℕ := word 18446650250148904960 18446650250148904960
def w730 : ℕ := word 0 18446650250148948650
def w731 : ℕ := word 12297829382473034410 18446650250148948650
def w732 : ℕ := word 14757320200119158920 18446650250148948650
def w733 : ℕ := word 17216886076613765802 18446650250148948650
def w734 : ℕ := word 17361553176610775200 18446650250148948650
def w735 : ℕ := word 18084954904991541930 18446650250148948650
def w736 : ℕ := word 18374873400926579200 18446650250148948650
def w737 : ℕ := word 18422724877122972330 18446650250148948650
def w738 : ℕ := word 18446462603027742720 18446650250148948650
def w739 : ℕ := word 18446612720724707464 18446650250148948650
def w740 : ℕ := word 18446639212082995360 18446650250148948650
def w741 : ℕ := word 18446649520004508160 18446650250148948650
def w742 : ℕ := word 18446650245854003200 18446650250148948650
def w743 : ℕ := word 18446650248717314730 18446650250148948650
def w744 : ℕ := word 18446650250148904960 18446650250148948650
def w745 : ℕ := word 18446650250148948650 18446650250148948650
def w746 : ℕ := word 18446744073709551615 18446650250148948650
def w747 : ℕ := word 18446673709260324864 18446673709260324864
def w748 : ℕ := word 18446674533893996544 18446674533893996544
def w749 : ℕ := word 18446462603027742720 18446674533894045888
def w750 : ℕ := word 18446674533894045888 18446674533894045888
def w751 : ℕ := word 18446674533894045888 18446683364346808520
def w752 : ℕ := word 18446683364346808520 18446683364346808520
def w753 : ℕ := word 18446686903399809024 18446686903399809024
def w754 : ℕ := word 18446686903399861248 18446686903399861248
def w755 : ℕ := word 18446687775278235648 18446687775278235648
def w756 : ℕ := word 18446687778141538440 18446687778141538440
def w757 : ℕ := word 14757395258967641292 18446687778714209484
def w758 : ℕ := word 18446687778714209484 18446687778714209484
def w759 : ℕ := word 18446687779286863052 18446687779286863052
def w760 : ℕ := word 18446687779522661580 18446687779522661580
def w761 : ℕ := word 18446687779569847500 18446687779569847500
def w762 : ℕ := word 18446687779573137408 18446687779573137408
def w763 : ℕ := word 18446687779573172360 18446687779573172360
def w764 : ℕ := word 0 18446687779573189836
def w765 : ℕ := word 14757395258967641292 18446687779573189836
def w766 : ℕ := word 17216923606038006988 18446687779573189836
def w767 : ℕ := word 17361588498421825728 18446687779573189836
def w768 : ℕ := word 18229670572478745804 18446687779573189836
def w769 : ℕ := word 18432332555757604044 18446687779573189836
def w770 : ℕ := word 18446462603027742720 18446687779573189836
def w771 : ℕ := word 18446674533894045888 18446687779573189836
def w772 : ℕ := word 18446687775278235648 18446687779573189836
def w773 : ℕ := word 18446687778714209484 18446687779573189836
def w774 : ℕ := word 18446687779573137408 18446687779573189836
def w775 : ℕ := word 18446687779573189836 18446687779573189836
def w776 : ℕ := word 18446720893771049706 18446720893771049706
def w777 : ℕ := word 18446725162968542924 18446725162968542924
def w778 : ℕ := word 18446725308997431022 18446725308997431022
def w779 : ℕ := word 18446726485818408960 18446726485818408960
def w780 : ℕ := word 18446462603027742720 18446726485818470400
def w781 : ℕ := word 18446726485818470400 18446726485818470400
def w782 : ℕ := word 18446727310452191424 18446727310452191424
def w783 : ℕ := word 18446727512315658240 18446727512315658240
def w784 : ℕ := word 17361641481138401520 18446727516357980400
def w785 : ℕ := word 18446727516357980400 18446727516357980400
def w786 : ℕ := word 18446727516526407920 18446727516526407920
def w787 : ℕ := word 18446727516560093424 18446727516560093424
def w788 : ℕ := word 18446727516609638640 18446727516609638640
def w789 : ℕ := word 18446462603027742720 18446727516610560000
def w790 : ℕ := word 18446727516610560000 18446727516610560000
def w791 : ℕ := word 0 18446727516610621680
def w792 : ℕ := word 14757382013288497344 18446727516610621680
def w793 : ℕ := word 17361641481138401520 18446727516610621680
def w794 : ℕ := word 18085032171453214960 18446727516610621680
def w795 : ℕ := word 18229710309516177648 18446727516610621680
def w796 : ℕ := word 18442505391958978800 18446727516610621680
def w797 : ℕ := word 18446462603027742720 18446727516610621680
def w798 : ℕ := word 18446674533893996544 18446727516610621680
def w799 : ℕ := word 18446674533894045888 18446727516610621680
def w800 : ℕ := word 18446726485818470400 18446727516610621680
def w801 : ℕ := word 18446727310452191424 18446727516610621680
def w802 : ℕ := word 18446727512315658240 18446727516610621680
def w803 : ℕ := word 18446727516357980400 18446727516610621680
def w804 : ℕ := word 18446727516610560000 18446727516610621680
def w805 : ℕ := word 18446727516610621680 18446727516610621680
def w806 : ℕ := word 18446737480934750720 18446737480934750720
def w807 : ℕ := word 18446738211079191210 18446738211079191210
def w808 : ℕ := word 18446727310452191424 18446738339928210120
def w809 : ℕ := word 18446738339928210120 18446738339928210120
def w810 : ℕ := word 18446738511726902000 18446738511726902000
def w811 : ℕ := word 18446738553244920490 18446738553244920490
def w812 : ℕ := word 18446738554592361210 18446738554592361210
def w813 : ℕ := word 18446738554676554410 18446738554676554410
def w814 : ℕ := word 0 18446738554676574970
def w815 : ℕ := word 12297829382473034410 18446738554676574970
def w816 : ℕ := word 17361641481138401520 18446738554676574970
def w817 : ℕ := word 18085043209519168250 18446738554676574970
def w818 : ℕ := word 18446462598732840960 18446738554676574970
def w819 : ℕ := word 18446462603027742720 18446738554676574970
def w820 : ℕ := word 18446650250148948650 18446738554676574970
def w821 : ℕ := word 18446720893771049706 18446738554676574970
def w822 : ℕ := word 18446727516610621680 18446738554676574970
def w823 : ℕ := word 18446738554676574970 18446738554676574970
def w824 : ℕ := word 18446740556131335372 18446740556131335372
def w825 : ℕ := word 14757395258967641292 18446740762289765628
def w826 : ℕ := word 18446687779573189836 18446740762289765628
def w827 : ℕ := word 18446740762289765628 18446740762289765628
def w828 : ℕ := word 18446742974197923840 18446742974197923840
def w829 : ℕ := word 18446742977061235200 18446742977061235200
def w830 : ℕ := word 18374966859414961920 18446742978476179200
def w831 : ℕ := word 18446742978476179200 18446742978476179200
def w832 : ℕ := word 18446742978487320320 18446742978487320320
def w833 : ℕ := word 18446742978489548544 18446742978489548544
def w834 : ℕ := word 18446742978491907840 18446742978491907840
def w835 : ℕ := word 18446462603027742720 18446742978492825600
def w836 : ℕ := word 18446742978492825600 18446742978492825600
def w837 : ℕ := word 18446742978492825600 18446742978492869120
def w838 : ℕ := word 18446742978492869120 18446742978492869120
def w839 : ℕ := word 18446742978492887040 18446742978492887040
def w840 : ℕ := word 18446742978492889600 18446742978492889600
def w841 : ℕ := word 0 18446742978492890880
def w842 : ℕ := word 18374966859414961920 18446742978492890880
def w843 : ℕ := word 18422817605466914560 18446742978492890880
def w844 : ℕ := word 18432387754677305088 18446742978492890880
def w845 : ℕ := word 18442520853841248000 18446742978492890880
def w846 : ℕ := word 18446462603027742720 18446742978492890880
def w847 : ℕ := word 18446742974197923840 18446742978492890880
def w848 : ℕ := word 18446742978476179200 18446742978492890880
def w849 : ℕ := word 18446742978492825600 18446742978492890880
def w850 : ℕ := word 18446742978492890880 18446742978492890880
def w851 : ℕ := word 18446743707205675690 18446743707205675690
def w852 : ℕ := word 18446743708637309610 18446743708637309610
def w853 : ℕ := word 18446743708637331370 18446743708637331370
def w854 : ℕ := word 18446743803126611904 18446743803126611904
def w855 : ℕ := word 18446743850371252224 18446743850371252224
def w856 : ℕ := word 18446743853807226060 18446743853807226060
def w857 : ℕ := word 18446743854662877132 18446743854662877132
def w858 : ℕ := word 18446743854666206412 18446743854666206412
def w859 : ℕ := word 18446743854666215116 18446743854666215116
def w860 : ℕ := word 14757395258967641292 18446743854666219468
def w861 : ℕ := word 18432388630850633676 18446743854666219468
def w862 : ℕ := word 18446687779573189836 18446743854666219468
def w863 : ℕ := word 18446743854666219468 18446743854666219468
def w864 : ℕ := word 18446744004990074880 18446744004990074880
def w865 : ℕ := word 18446744009032397040 18446744009032397040
def w866 : ℕ := word 18446744009285038320 18446744009285038320
def w867 : ℕ := word 18446744009285040880 18446744009285040880
def w868 : ℕ := word 18374966859414961920 18446744009285042160
def w869 : ℕ := word 18446742978492890880 18446744009285042160
def w870 : ℕ := word 18446743803126611904 18446744009285042160
def w871 : ℕ := word 18446744009285042160 18446744009285042160
def w872 : ℕ := word 0 18446744069414584320
def w873 : ℕ := word 12297829379609722880 18446744069414584320
def w874 : ℕ := word 14757395255531667456 18446744069414584320
def w875 : ℕ := word 17361641477096079360 18446744069414584320
def w876 : ℕ := word 18374966855136706560 18446744069414584320
def w877 : ℕ := word 18446462598732840960 18446744069414584320
def w878 : ℕ := word 18446744069414584320 18446744069414584320
def w879 : ℕ := word 18446744073709551615 18446744069414584320
def w880 : ℕ := word 18446744069414649855 18446744069414649855
def w881 : ℕ := word 18446744069414584320 18446744069431296255
def w882 : ℕ := word 18446744069431296255 18446744069431296255
def w883 : ℕ := word 18446744069667229455 18446744069667229455
def w884 : ℕ := word 18446744070273577779 18446744070273577779
def w885 : ℕ := word 18446744070846240085 18446744070846240085
def w886 : ℕ := word 18446744069414584320 18446744071705233544
def w887 : ℕ := word 18446744071705233544 18446744071705233544
def w888 : ℕ := word 18446744069414584320 18446744072109465760
def w889 : ℕ := word 18446744072109465760 18446744072109465760
def w890 : ℕ := word 18446744069414584320 18446744072266754560
def w891 : ℕ := word 18446744072266754560 18446744072266754560
def w892 : ℕ := word 18446744069414584320 18446744072277852160
def w893 : ℕ := word 18446744072277852160 18446744072277852160
def w894 : ℕ := word 0 18446744072277895850
def w895 : ℕ := word 12297829382473034410 18446744072277895850
def w896 : ℕ := word 18446744069414584320 18446744072277895850
def w897 : ℕ := word 18446744072277895850 18446744072277895850
def w898 : ℕ := word 18446744069414584320 18446744072648442048
def w899 : ℕ := word 18446744072648442048 18446744072648442048
def w900 : ℕ := word 18446744072837188608 18446744072837188608
def w901 : ℕ := word 18446744069414584320 18446744072850505728
def w902 : ℕ := word 18446744072850505728 18446744072850505728
def w903 : ℕ := word 0 18446744072850558156
def w904 : ℕ := word 14757395258967641292 18446744072850558156
def w905 : ℕ := word 18446744069414584320 18446744072850558156
def w906 : ℕ := word 18446744072850558156 18446744072850558156
def w907 : ℕ := word 18446744073423220462 18446744073423220462
def w908 : ℕ := word 18446744069414584320 18446744073441177600
def w909 : ℕ := word 18446744073441177600 18446744073441177600
def w910 : ℕ := word 18446744069414584320 18446744073456844800
def w911 : ℕ := word 18446744073456844800 18446744073456844800
def w912 : ℕ := word 0 18446744073456906480
def w913 : ℕ := word 17361641481138401520 18446744073456906480
def w914 : ℕ := word 18446744069414584320 18446744073456906480
def w915 : ℕ := word 18446744073456906480 18446744073456906480
def w916 : ℕ := word 18446744069414584320 18446744073625336570
def w917 : ℕ := word 18446744073625336570 18446744073625336570
def w918 : ℕ := word 18446744073659022588 18446744073659022588
def w919 : ℕ := word 18446744069414584320 18446744073692774400
def w920 : ℕ := word 18446744073692774400 18446744073692774400
def w921 : ℕ := word 0 18446744073692839680
def w922 : ℕ := word 18374966859414961920 18446744073692839680
def w923 : ℕ := word 18446744069414584320 18446744073692839680
def w924 : ℕ := word 18446744073692839680 18446744073692839680
def w925 : ℕ := word 18446744073703980970 18446744073703980970
def w926 : ℕ := word 18446744073706209228 18446744073706209228
def w927 : ℕ := word 18446744073708568560 18446744073708568560
def w928 : ℕ := word 0 18446744073709486080
def w929 : ℕ := word 18446462603027742720 18446744073709486080
def w930 : ℕ := word 18446744069414584320 18446744073709486080
def w931 : ℕ := word 18446744073709486080 18446744073709486080
def w932 : ℕ := word 18446744069414584320 18446744073709529770
def w933 : ℕ := word 18446744073709529770 18446744073709529770
def w934 : ℕ := word 18446744073709538508 18446744073709538508
def w935 : ℕ := word 18446744069414584320 18446744073709547760
def w936 : ℕ := word 18446744073709547760 18446744073709547760
def w937 : ℕ := word 18446744069414584320 18446744073709550330
def w938 : ℕ := word 18446744073709551360 18446744073709551360
def w939 : ℕ := word 0 18446744073709551615
def w940 : ℕ := word 4294967295 18446744073709551615
def w941 : ℕ := word 281470681808895 18446744073709551615
def w942 : ℕ := word 71777214294589695 18446744073709551615
def w943 : ℕ := word 1085102592571150095 18446744073709551615
def w944 : ℕ := word 3689348814741910323 18446744073709551615
def w945 : ℕ := word 6148914691236517205 18446744073709551615
def w946 : ℕ := word 9838263505978427528 18446744073709551615
def w947 : ℕ := word 11574427654092267680 18446744073709551615
def w948 : ℕ := word 12249977903424471040 18446744073709551615
def w949 : ℕ := word 12249977906276641280 18446744073709551615
def w950 : ℕ := word 12297641732488560640 18446744073709551615
def w951 : ℕ := word 12297641735351828480 18446744073709551615
def w952 : ℕ := word 12297829379609722880 18446744073709551615
def w953 : ℕ := word 12297829382473034410 18446744073709551615
def w954 : ℕ := word 13889313181676863488 18446744073709551615
def w955 : ℕ := word 13889313184910721216 18446744073709551615
def w956 : ℕ := word 14699973484109365248 18446744073709551615
def w957 : ℕ := word 14699973487531969536 18446744073709551615
def w958 : ℕ := word 14757170078986272768 18446744073709551615
def w959 : ℕ := word 14757170082422194176 18446744073709551615
def w960 : ℕ := word 14757395255531667456 18446744073709551615
def w961 : ℕ := word 14757395258967641292 18446744073709551615
def w962 : ℕ := word 17216961135462248174 18446744073709551615
def w963 : ℕ := word 17294086451893370880 18446744073709551615
def w964 : ℕ := word 17294086455919964160 18446744073709551615
def w965 : ℕ := word 17361376563513262080 18446744073709551615
def w966 : ℕ := word 17361376567555522560 18446744073709551615
def w967 : ℕ := word 17361641477096079360 18446744073709551615
def w968 : ℕ := word 17361641481138401520 18446744073709551615
def w969 : ℕ := word 18085043209519168250 18446744073709551615
def w970 : ℕ := word 18229723555195321596 18446744073709551615
def w971 : ℕ := word 18374686479671623680 18446744073709551615
def w972 : ℕ := word 18374686483949813760 18446744073709551615
def w973 : ℕ := word 18374966855136706560 18446744073709551615
def w974 : ℕ := word 18374966859414961920 18446744073709551615
def w975 : ℕ := word 18422818335611355050 18446744073709551615
def w976 : ℕ := word 18432388630850633676 18446744073709551615
def w977 : ℕ := word 18442521884633399280 18446744073709551615
def w978 : ℕ := word 18446462598732840960 18446744073709551615
def w979 : ℕ := word 18446462603027742720 18446744073709551615
def w980 : ℕ := word 18446650250148948650 18446744073709551615
def w981 : ℕ := word 18446687779573189836 18446744073709551615
def w982 : ℕ := word 18446727516610621680 18446744073709551615
def w983 : ℕ := word 18446742974197923840 18446744073709551615
def w984 : ℕ := word 18446742978492890880 18446744073709551615
def w985 : ℕ := word 18446744069414584320 18446744073709551615
def w986 : ℕ := word 18446744072277895850 18446744073709551615
def w987 : ℕ := word 18446744072850558156 18446744073709551615
def w988 : ℕ := word 18446744073456906480 18446744073709551615
def w989 : ℕ := word 18446744073692839680 18446744073709551615
def w990 : ℕ := word 18446744073709486080 18446744073709551615
def w991 : ℕ := word 18446744073709551615 18446744073709551615

def rows : List ℕ := List.range 128

def full : ℕ := w991

def inputWords : List ℕ := [w226, w310, w409, w551, w696, w878, w939]

def distances : List (ℕ × ℕ) :=
  [(32, word 5742371274688 1280),
  (16, word 362258569900326912 30065231111),
  (64, 244813134584),
  (4, word 8070450789945966592 31943820631),
  (8, word 504403432069660672 30182212866),
  (2, word 13835058261440593920 28991030342),
  (1, word 9223372174293729280 19327354756),
  (12, word 5796132995236626432 30072112391),
  (7, word 1008806589261414400 30299653389),
  (15, word 724516864922746880 30065689863),
  (14, word 1449033454967586816 30066607367),
  (3, word 16140901305014026240 33822868903),
  (31, word 11209864642432 4294968585),
  (63, 18446744288457913841),
  (6, word 2017612903644921856 30534534419),
  (30, word 22144851377920 12884903195),
  (62, 55340232375747472355),
  (28, word 88304527604736 30064772471),
  (60, word 343597363087 7),
  (24, word 1415346342838272 30064771591),
  (56, word 7971458971903 7),
  (48, word 1970599630536703 1287)]

def negatives : List (ℕ × ℕ) :=
  [(31, table),
  (35, table),
  (37, table),
  (74, table),
  (97, table),
  (98, table)]

noncomputable def certTreeLLLLLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [3, w310, w814, w870, w878] BT.lf) [3, w814, w863, w871, w878] (BT.nd BT.lf [4, w174, w551, w799, w878, w939] BT.lf)) [4, w174, w551, w801, w878, w939] (BT.nd (BT.nd BT.lf [4, w174, w551, w805, w855, w939] BT.lf) [4, w185, w551, w805, w855, w939] (BT.nd BT.lf [4, w185, w805, w850, w855, w939] BT.lf))) [4, w226, w805, w863, w864, w939] (BT.nd (BT.nd (BT.nd BT.lf [4, w226, w859, w867, w878, w939] BT.lf) [4, w226, w863, w866, w878, w939] (BT.nd BT.lf [4, w263, w409, w814, w850, w878] BT.lf)) [4, w263, w409, w838, w878, w939] (BT.nd (BT.nd BT.lf [4, w263, w409, w840, w878, w939] BT.lf) [4, w279, w409, w814, w850, w878] BT.lf)))

noncomputable def certTreeLLLLLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4, w310, w409, w471, w850, w930] BT.lf) [4, w310, w409, w814, w850, w878] (BT.nd BT.lf [4, w310, w409, w814, w850, w937] BT.lf)) [4, w310, w409, w814, w869, w878] (BT.nd (BT.nd BT.lf [4, w310, w551, w799, w814, w878] BT.lf) [4, w310, w551, w805, w818, w878] (BT.nd BT.lf [4, w310, w551, w805, w819, w937] BT.lf))) [4, w310, w663, w814, w850, w878] (BT.nd (BT.nd (BT.nd BT.lf [4, w310, w793, w814, w850, w878] BT.lf) [4, w310, w805, w814, w831, w878] (BT.nd BT.lf [4, w310, w805, w814, w850, w878] BT.lf)) [4, w310, w805, w814, w850, w937] (BT.nd (BT.nd BT.lf [4, w310, w814, w850, w871, w878] BT.lf) [4, w310, w821, w870, w878, w939] BT.lf)))

noncomputable def certTreeLLLLLLL : BT :=
  BT.nd certTreeLLLLLLLL [4, w279, w805, w814, w850, w878] certTreeLLLLLLLR

noncomputable def certTreeLLLLLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4, w409, w551, w751, w896, w939] BT.lf) [4, w409, w551, w808, w878, w939] (BT.nd BT.lf [4, w409, w602, w696, w896, w939] BT.lf)) [4, w409, w636, w814, w850, w878] (BT.nd (BT.nd BT.lf [4, w409, w720, w850, w855, w939] BT.lf) [4, w409, w745, w863, w864, w939] (BT.nd BT.lf [4, w409, w775, w814, w850, w878] BT.lf))) [4, w409, w809, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [4, w409, w814, w850, w863, w878] BT.lf) [4, w439, w805, w850, w878, w939] (BT.nd BT.lf [4, w447, w551, w750, w878, w939] BT.lf)) [4, w447, w551, w782, w878, w939] (BT.nd (BT.nd BT.lf [4, w447, w600, w696, w878, w939] BT.lf) [4, w460, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLLLLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4, w551, w758, w805, w814, w878] BT.lf) [4, w551, w775, w805, w814, w878] (BT.nd BT.lf [4, w551, w775, w805, w814, w937] BT.lf)) [4, w551, w775, w814, w871, w878] (BT.nd (BT.nd BT.lf [4, w551, w805, w809, w878, w939] BT.lf) [4, w551, w805, w814, w863, w878] (BT.nd BT.lf [4, w601, w653, w696, w878, w939] BT.lf))) [4, w610, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [4, w636, w663, w696, w814, w878] BT.lf) [4, w636, w696, w814, w871, w878] (BT.nd BT.lf [4, w636, w805, w814, w850, w878] BT.lf)) [4, w745, w863, w865, w878, w939] (BT.nd (BT.nd BT.lf [4, w775, w805, w814, w850, w878] BT.lf) [4, w805, w809, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLLLLLR : BT :=
  BT.nd certTreeLLLLLLRL [4, w551, w752, w805, w814, w878] certTreeLLLLLLRR

noncomputable def certTreeLLLLLL : BT :=
  BT.nd certTreeLLLLLLL [4, w409, w439, w836, w878, w939] certTreeLLLLLLR

noncomputable def certTreeLLLLLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4, w823, w863, w871, w878, w939] BT.lf) [5, w27, w226, w805, w850, w878, w939] (BT.nd BT.lf [5, w27, w409, w745, w850, w878, w939] BT.lf)) [5, w29, w310, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w29, w551, w775, w805, w878, w939] BT.lf) [5, w34, w310, w805, w850, w878, w939] (BT.nd BT.lf [5, w34, w551, w775, w805, w878, w939] BT.lf))) [5, w37, w226, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w37, w409, w745, w850, w878, w939] BT.lf) [5, w40, w310, w745, w850, w878, w939] (BT.nd BT.lf [5, w44, w226, w775, w805, w878, w939] BT.lf)) [5, w61, w226, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w61, w409, w745, w850, w878, w939] BT.lf) [5, w70, w226, w551, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLLLLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w81, w551, w775, w805, w878, w939] BT.lf) [5, w95, w310, w409, w850, w878, w939] (BT.nd BT.lf [5, w149, w226, w551, w799, w878, w939] BT.lf)) [5, w149, w310, w409, w838, w878, w939] (BT.nd (BT.nd BT.lf [5, w174, w310, w409, w836, w878, w939] BT.lf) [5, w174, w310, w805, w850, w878, w939] (BT.nd BT.lf [5, w174, w398, w551, w696, w878, w939] BT.lf))) [5, w174, w401, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w174, w409, w551, w696, w855, w939] BT.lf) [5, w174, w409, w551, w750, w878, w939] (BT.nd BT.lf [5, w174, w409, w551, w782, w878, w939] BT.lf)) [5, w174, w409, w600, w696, w878, w939] (BT.nd (BT.nd BT.lf [5, w174, w409, w636, w836, w878, w939] BT.lf) [5, w174, w551, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLLLLRL : BT :=
  BT.nd certTreeLLLLLRLL [5, w81, w310, w805, w850, w878, w939] certTreeLLLLLRLR

noncomputable def certTreeLLLLLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w174, w636, w653, w696, w878, w939] BT.lf) [5, w174, w636, w805, w850, w878, w939] (BT.nd BT.lf [5, w175, w409, w551, w696, w878, w939] BT.lf)) [5, w185, w310, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w185, w409, w551, w696, w855, w939] BT.lf) [5, w185, w409, w696, w850, w855, w939] (BT.nd BT.lf [5, w185, w551, w775, w805, w878, w939] BT.lf))) [5, w185, w551, w805, w863, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w185, w805, w850, w863, w878, w939] BT.lf) [5, w195, w310, w409, w791, w850, w878] (BT.nd BT.lf [5, w195, w310, w409, w837, w878, w939] BT.lf)) [5, w195, w310, w409, w837, w896, w939] (BT.nd (BT.nd BT.lf [5, w195, w310, w409, w838, w878, w939] BT.lf) [5, w195, w310, w409, w850, w930, w939] BT.lf)))

noncomputable def certTreeLLLLLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w195, w310, w551, w805, w878, w978] BT.lf) [5, w195, w310, w791, w805, w850, w878] (BT.nd BT.lf [5, w195, w310, w793, w850, w878, w939] BT.lf)) [5, w195, w310, w805, w831, w878, w939] (BT.nd (BT.nd BT.lf [5, w195, w310, w805, w850, w878, w939] BT.lf) [5, w195, w310, w805, w850, w896, w939] BT.lf)) [5, w195, w409, w551, w751, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w195, w409, w602, w696, w878, w939] BT.lf) [5, w195, w409, w636, w836, w878, w939] (BT.nd BT.lf [5, w195, w551, w758, w805, w878, w939] BT.lf)) [5, w195, w551, w775, w791, w805, w878] (BT.nd (BT.nd BT.lf [5, w195, w551, w775, w805, w878, w939] BT.lf) [5, w195, w551, w775, w805, w896, w939] BT.lf)))

noncomputable def certTreeLLLLLRR : BT :=
  BT.nd certTreeLLLLLRRL [5, w195, w310, w551, w799, w878, w939] certTreeLLLLLRRR

noncomputable def certTreeLLLLLR : BT :=
  BT.nd certTreeLLLLLRL [5, w174, w551, w805, w863, w878, w939] certTreeLLLLLRR

noncomputable def certTreeLLLLL : BT :=
  BT.nd certTreeLLLLLL [4, w805, w814, w850, w863, w878] certTreeLLLLLR

noncomputable def certTreeLLLLRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w195, w636, w653, w696, w878, w939] BT.lf) [5, w195, w636, w805, w850, w878, w939] (BT.nd BT.lf [5, w195, w775, w805, w850, w878, w939] BT.lf)) [5, w195, w805, w850, w863, w878, w939] (BT.nd (BT.nd BT.lf [5, w205, w310, w551, w799, w878, w939] BT.lf) [5, w205, w310, w805, w850, w878, w939] (BT.nd BT.lf [5, w205, w551, w775, w805, w878, w939] BT.lf))) [5, w209, w310, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w209, w551, w775, w805, w878, w939] BT.lf) [5, w213, w310, w805, w850, w878, w939] (BT.nd BT.lf [5, w213, w551, w775, w805, w878, w939] BT.lf)) [5, w216, w310, w551, w805, w878, w978] (BT.nd (BT.nd BT.lf [5, w217, w310, w805, w850, w878, w939] BT.lf) [5, w217, w551, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLLLRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w219, w310, w805, w850, w878, w939] BT.lf) [5, w219, w551, w775, w805, w878, w939] (BT.nd BT.lf [5, w220, w310, w805, w850, w878, w939] BT.lf)) [5, w221, w310, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w221, w551, w775, w805, w878, w939] BT.lf) [5, w226, w263, w805, w850, w878, w939] (BT.nd BT.lf [5, w226, w279, w805, w850, w878, w939] BT.lf))) [5, w226, w287, w409, w838, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w287, w805, w850, w878, w939] BT.lf) [5, w226, w294, w551, w799, w878, w939] (BT.nd BT.lf [5, w226, w299, w805, w850, w878, w939] BT.lf)) [5, w226, w304, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w305, w805, w850, w878, w939] BT.lf) [5, w226, w310, w409, w814, w850, w878] BT.lf)))

noncomputable def certTreeLLLLRLL : BT :=
  BT.nd certTreeLLLLRLLL [5, w218, w551, w775, w805, w878, w939] certTreeLLLLRLLR

noncomputable def certTreeLLLLRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w409, w837, w896, w939] BT.lf) [5, w226, w310, w409, w838, w878, w939] (BT.nd BT.lf [5, w226, w310, w409, w838, w939, w985] BT.lf)) [5, w226, w310, w409, w840, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w310, w409, w848, w930, w939] BT.lf) [5, w226, w310, w409, w850, w930, w939] (BT.nd BT.lf [5, w226, w310, w409, w850, w932, w939] BT.lf))) [5, w226, w310, w409, w850, w935, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w415, w850, w878, w939] BT.lf) [5, w226, w310, w423, w850, w878, w939] (BT.nd BT.lf [5, w226, w310, w444, w836, w878, w939] BT.lf)) [5, w226, w310, w551, w798, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w310, w551, w799, w878, w939] BT.lf) [5, w226, w310, w551, w801, w878, w939] BT.lf)))

noncomputable def certTreeLLLLRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w551, w805, w855, w939] BT.lf) [5, w226, w310, w551, w805, w878, w978] (BT.nd BT.lf [5, w226, w310, w551, w805, w878, w983] BT.lf)) [5, w226, w310, w553, w805, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w310, w564, w805, w878, w939] BT.lf) [5, w226, w310, w600, w797, w878, w939] (BT.nd BT.lf [5, w226, w310, w654, w838, w878, w939] BT.lf))) [5, w226, w310, w661, w799, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w792, w850, w878, w939] BT.lf) [5, w226, w310, w793, w831, w878, w939] (BT.nd BT.lf [5, w226, w310, w793, w850, w878, w939] BT.lf)) [5, w226, w310, w793, w850, w930, w939] (BT.nd (BT.nd BT.lf [5, w226, w310, w794, w850, w878, w939] BT.lf) [5, w226, w310, w795, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLLLRLR : BT :=
  BT.nd certTreeLLLLRLRL [5, w226, w310, w551, w803, w878, w978] certTreeLLLLRLRR

noncomputable def certTreeLLLLRL : BT :=
  BT.nd certTreeLLLLRLL [5, w226, w310, w409, w837, w878, w939] certTreeLLLLRLR

noncomputable def certTreeLLLLRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w799, w850, w878, w939] BT.lf) [5, w226, w310, w799, w870, w878, w939] (BT.nd BT.lf [5, w226, w310, w802, w850, w878, w939] BT.lf)) [5, w226, w310, w803, w848, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w310, w803, w850, w878, w939] BT.lf) [5, w226, w310, w804, w850, w878, w939] (BT.nd BT.lf [5, w226, w310, w805, w814, w850, w878] BT.lf))) [5, w226, w310, w805, w829, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w805, w831, w878, w939] BT.lf) [5, w226, w310, w805, w831, w878, w978] (BT.nd BT.lf [5, w226, w310, w805, w832, w878, w939] BT.lf)) [5, w226, w310, w805, w833, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w310, w805, w834, w878, w939] BT.lf) [5, w226, w310, w805, w838, w878, w939] BT.lf)))

noncomputable def certTreeLLLLRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w805, w848, w878, w939] BT.lf) [5, w226, w310, w805, w849, w878, w939] (BT.nd BT.lf [5, w226, w310, w805, w850, w855, w939] BT.lf)) [5, w226, w310, w805, w850, w864, w939] (BT.nd (BT.nd BT.lf [5, w226, w310, w805, w850, w878, w939] BT.lf) [5, w226, w310, w805, w850, w878, w973] (BT.nd BT.lf [5, w226, w310, w805, w850, w878, w978] BT.lf))) [5, w226, w310, w805, w850, w878, w983] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w805, w850, w896, w939] BT.lf) [5, w226, w310, w805, w850, w914, w939] (BT.nd BT.lf [5, w226, w310, w805, w850, w930, w939] BT.lf)) [5, w226, w310, w805, w850, w935, w939] (BT.nd (BT.nd BT.lf [5, w226, w310, w805, w854, w878, w939] BT.lf) [5, w226, w310, w805, w869, w878, w939] BT.lf)))

noncomputable def certTreeLLLLRRL : BT :=
  BT.nd certTreeLLLLRRLL [5, w226, w310, w805, w847, w878, w939] certTreeLLLLRRLR

noncomputable def certTreeLLLLRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w310, w838, w867, w878, w939] BT.lf) [5, w226, w310, w850, w866, w878, w939] (BT.nd BT.lf [5, w226, w314, w551, w805, w878, w939] BT.lf)) [5, w226, w323, w551, w805, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w353, w409, w836, w878, w939] BT.lf) [5, w226, w353, w805, w850, w878, w939] (BT.nd BT.lf [5, w226, w362, w805, w850, w878, w939] BT.lf))) [5, w226, w364, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w409, w551, w751, w878, w939] BT.lf) [5, w226, w409, w602, w696, w878, w939] (BT.nd BT.lf [5, w226, w409, w620, w838, w878, w939] BT.lf)) [5, w226, w409, w626, w836, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w409, w636, w696, w864, w939] BT.lf) [5, w226, w409, w636, w836, w878, w939] BT.lf)))

noncomputable def certTreeLLLLRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w409, w636, w836, w939, w985] BT.lf) [5, w226, w409, w636, w838, w878, w939] (BT.nd BT.lf [5, w226, w409, w636, w839, w878, w939] BT.lf)) [5, w226, w409, w636, w850, w930, w939] (BT.nd (BT.nd BT.lf [5, w226, w409, w696, w863, w864, w939] BT.lf) [5, w226, w409, w702, w850, w878, w939] BT.lf)) [5, w226, w409, w752, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w409, w763, w850, w878, w939] BT.lf) [5, w226, w409, w765, w850, w930, w939] (BT.nd BT.lf [5, w226, w409, w775, w838, w878, w939] BT.lf)) [5, w226, w409, w775, w850, w930, w939] (BT.nd (BT.nd BT.lf [5, w226, w409, w836, w863, w878, w939] BT.lf) [5, w226, w409, w838, w859, w878, w939] BT.lf)))

noncomputable def certTreeLLLLRRR : BT :=
  BT.nd certTreeLLLLRRRL [5, w226, w409, w636, w836, w878, w973] certTreeLLLLRRRR

noncomputable def certTreeLLLLRR : BT :=
  BT.nd certTreeLLLLRRL [5, w226, w310, w810, w850, w878, w939] certTreeLLLLRRR

noncomputable def certTreeLLLLR : BT :=
  BT.nd certTreeLLLLRL [5, w226, w310, w796, w850, w878, w939] certTreeLLLLRR

noncomputable def certTreeLLLL : BT :=
  BT.nd certTreeLLLLL [5, w195, w551, w805, w863, w878, w939] certTreeLLLLR

noncomputable def certTreeLLLRLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w428, w551, w750, w878, w939] BT.lf) [5, w226, w428, w600, w696, w878, w939] (BT.nd BT.lf [5, w226, w492, w805, w850, w878, w939] BT.lf)) [5, w226, w499, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w503, w805, w850, w878, w939] BT.lf) [5, w226, w509, w551, w799, w878, w939] (BT.nd BT.lf [5, w226, w509, w805, w850, w878, w939] BT.lf))) [5, w226, w513, w551, w799, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w527, w805, w863, w878, w939] BT.lf) [5, w226, w533, w775, w805, w878, w939] (BT.nd BT.lf [5, w226, w546, w775, w805, w878, w939] BT.lf)) [5, w226, w551, w636, w799, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w551, w636, w801, w878, w939] BT.lf) [5, w226, w551, w636, w805, w855, w939] BT.lf)))

noncomputable def certTreeLLLRLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w551, w702, w805, w878, w939] BT.lf) [5, w226, w551, w752, w805, w878, w939] (BT.nd BT.lf [5, w226, w551, w756, w805, w878, w939] BT.lf)) [5, w226, w551, w758, w805, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w551, w758, w805, w878, w978] BT.lf) [5, w226, w551, w759, w805, w878, w939] (BT.nd BT.lf [5, w226, w551, w760, w805, w878, w939] BT.lf))) [5, w226, w551, w761, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w551, w763, w805, w878, w939] BT.lf) [5, w226, w551, w771, w805, w878, w939] (BT.nd BT.lf [5, w226, w551, w772, w805, w878, w939] BT.lf)) [5, w226, w551, w773, w803, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w551, w773, w805, w878, w939] BT.lf) [5, w226, w551, w774, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLLRLLL : BT :=
  BT.nd certTreeLLLRLLLL [5, w226, w551, w636, w805, w878, w978] certTreeLLLRLLLR

noncomputable def certTreeLLLRLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w551, w775, w802, w878, w939] BT.lf) [5, w226, w551, w775, w803, w878, w939] (BT.nd BT.lf [5, w226, w551, w775, w804, w878, w939] BT.lf)) [5, w226, w551, w775, w805, w814, w878] (BT.nd (BT.nd BT.lf [5, w226, w551, w775, w805, w855, w939] BT.lf) [5, w226, w551, w775, w805, w864, w939] (BT.nd BT.lf [5, w226, w551, w775, w805, w878, w939] BT.lf))) [5, w226, w551, w775, w805, w878, w973] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w551, w775, w805, w878, w978] BT.lf) [5, w226, w551, w775, w805, w896, w939] (BT.nd BT.lf [5, w226, w551, w775, w805, w914, w939] BT.lf)) [5, w226, w551, w775, w805, w930, w939] (BT.nd (BT.nd BT.lf [5, w226, w551, w775, w805, w935, w939] BT.lf) [5, w226, w551, w775, w810, w878, w939] BT.lf)))

noncomputable def certTreeLLLRLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w551, w777, w805, w878, w939] BT.lf) [5, w226, w551, w777, w810, w878, w939] (BT.nd BT.lf [5, w226, w551, w799, w826, w878, w939] BT.lf)) [5, w226, w551, w805, w824, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w551, w805, w826, w878, w939] BT.lf) [5, w226, w551, w805, w855, w863, w939] (BT.nd BT.lf [5, w226, w551, w805, w856, w878, w939] BT.lf))) [5, w226, w551, w805, w857, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w551, w805, w858, w878, w939] BT.lf) [5, w226, w551, w805, w862, w878, w939] (BT.nd BT.lf [5, w226, w551, w805, w863, w878, w939] BT.lf)) [5, w226, w551, w858, w866, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w584, w775, w805, w878, w939] BT.lf) [5, w226, w600, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLLRLLR : BT :=
  BT.nd certTreeLLLRLLRL [5, w226, w551, w775, w866, w878, w939] certTreeLLLRLLRR

noncomputable def certTreeLLLRLL : BT :=
  BT.nd certTreeLLLRLLL [5, w226, w551, w775, w799, w878, w939] certTreeLLLRLLR

noncomputable def certTreeLLLRLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w611, w805, w850, w878, w939] BT.lf) [5, w226, w614, w775, w805, w878, w939] (BT.nd BT.lf [5, w226, w615, w775, w805, w878, w939] BT.lf)) [5, w226, w619, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w620, w654, w696, w878, w939] BT.lf) [5, w226, w626, w805, w850, w878, w939] (BT.nd BT.lf [5, w226, w636, w653, w696, w878, w939] BT.lf))) [5, w226, w636, w653, w696, w878, w973] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w636, w653, w696, w939, w985] BT.lf) [5, w226, w636, w653, w836, w878, w939] (BT.nd BT.lf [5, w226, w636, w654, w696, w878, w939] BT.lf)) [5, w226, w636, w657, w696, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w636, w663, w696, w914, w939] BT.lf) [5, w226, w636, w663, w797, w878, w939] BT.lf)))

noncomputable def certTreeLLLRLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w636, w696, w865, w878, w939] BT.lf) [5, w226, w636, w696, w866, w878, w939] (BT.nd BT.lf [5, w226, w636, w793, w850, w878, w939] BT.lf)) [5, w226, w636, w805, w828, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w636, w805, w831, w878, w939] BT.lf) [5, w226, w636, w805, w836, w878, w939] (BT.nd BT.lf [5, w226, w636, w805, w850, w878, w939] BT.lf))) [5, w226, w636, w836, w866, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w649, w775, w805, w878, w939] BT.lf) [5, w226, w650, w775, w805, w878, w939] (BT.nd BT.lf [5, w226, w653, w696, w863, w878, w939] BT.lf)) [5, w226, w660, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w663, w805, w863, w878, w939] BT.lf) [5, w226, w696, w863, w865, w878, w939] BT.lf)))

noncomputable def certTreeLLLRLRL : BT :=
  BT.nd certTreeLLLRLRLL [5, w226, w636, w696, w805, w864, w939] certTreeLLLRLRLR

noncomputable def certTreeLLLRLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w758, w805, w850, w878, w939] BT.lf) [5, w226, w765, w793, w850, w878, w939] (BT.nd BT.lf [5, w226, w765, w805, w850, w878, w939] BT.lf)) [5, w226, w775, w793, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w775, w805, w831, w878, w939] BT.lf) [5, w226, w775, w805, w842, w878, w939] (BT.nd BT.lf [5, w226, w775, w805, w850, w878, w939] BT.lf))) [5, w226, w775, w805, w854, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w775, w805, w868, w878, w939] BT.lf) [5, w226, w793, w850, w863, w878, w939] (BT.nd BT.lf [5, w226, w805, w824, w850, w878, w939] BT.lf)) [5, w226, w805, w825, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w226, w805, w828, w863, w878, w939] BT.lf) [5, w226, w805, w831, w857, w878, w939] BT.lf)))

noncomputable def certTreeLLLRLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w226, w805, w850, w856, w878, w939] BT.lf) [5, w226, w805, w850, w860, w878, w939] (BT.nd BT.lf [5, w226, w805, w850, w863, w878, w939] BT.lf)) [5, w226, w805, w863, w871, w878, w939] (BT.nd (BT.nd BT.lf [5, w237, w310, w805, w850, w878, w939] BT.lf) [5, w237, w551, w775, w805, w878, w939] BT.lf)) [5, w239, w310, w409, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w247, w310, w409, w850, w878, w939] BT.lf) [5, w257, w447, w551, w696, w878, w939] (BT.nd BT.lf [5, w262, w409, w551, w696, w896, w939] BT.lf)) [5, w263, w409, w533, w696, w878, w939] (BT.nd (BT.nd BT.lf [5, w263, w409, w537, w696, w878, w939] BT.lf) [5, w263, w409, w551, w696, w814, w878] BT.lf)))

noncomputable def certTreeLLLRLRR : BT :=
  BT.nd certTreeLLLRLRRL [5, w226, w805, w850, w855, w863, w939] certTreeLLLRLRRR

noncomputable def certTreeLLLRLR : BT :=
  BT.nd certTreeLLLRLRL [5, w226, w758, w805, w831, w878, w939] certTreeLLLRLRR

noncomputable def certTreeLLLRL : BT :=
  BT.nd certTreeLLLRLL [5, w226, w608, w805, w850, w878, w939] certTreeLLLRLR

noncomputable def certTreeLLLRRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w263, w409, w551, w696, w916, w939] BT.lf) [5, w263, w409, w551, w717, w878, w939] (BT.nd BT.lf [5, w263, w409, w551, w806, w878, w939] BT.lf)) [5, w263, w409, w745, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w263, w409, w823, w850, w878, w939] BT.lf) [5, w263, w444, w551, w696, w878, w939] (BT.nd BT.lf [5, w263, w486, w805, w850, w878, w939] BT.lf))) [5, w279, w409, w551, w696, w814, w878] (BT.nd (BT.nd (BT.nd BT.lf [5, w279, w409, w745, w850, w878, w939] BT.lf) [5, w279, w409, w823, w850, w878, w939] (BT.nd BT.lf [5, w279, w551, w696, w805, w814, w878] BT.lf)) [5, w279, w805, w823, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w287, w409, w745, w850, w878, w939] BT.lf) [5, w293, w409, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLLRRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w305, w409, w745, w850, w878, w939] BT.lf) [5, w310, w341, w805, w850, w878, w939] (BT.nd BT.lf [5, w310, w359, w805, w850, w878, w939] BT.lf)) [5, w310, w363, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w393, w409, w730, w850, w878] BT.lf) [5, w310, w398, w745, w850, w878, w939] (BT.nd BT.lf [5, w310, w404, w745, w850, w878, w939] BT.lf))) [5, w310, w409, w471, w551, w691, w878] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w471, w551, w696, w930] BT.lf) [5, w310, w409, w471, w685, w850, w878] (BT.nd BT.lf [5, w310, w409, w486, w814, w850, w878] BT.lf)) [5, w310, w409, w486, w838, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w486, w840, w878, w939] BT.lf) [5, w310, w409, w486, w850, w930, w939] BT.lf)))

noncomputable def certTreeLLLRRLL : BT :=
  BT.nd certTreeLLLRRLLL [5, w299, w409, w745, w850, w878, w939] certTreeLLLRRLLR

noncomputable def certTreeLLLRRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w551, w696, w814, w937] BT.lf) [5, w310, w409, w551, w710, w896, w939] (BT.nd BT.lf [5, w310, w409, w551, w718, w878, w939] BT.lf)) [5, w310, w409, w551, w719, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w551, w797, w814, w878] BT.lf) [5, w310, w409, w551, w814, w850, w878] (BT.nd BT.lf [5, w310, w409, w570, w696, w896, w939] BT.lf))) [5, w310, w409, w589, w838, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w696, w814, w850, w878] BT.lf) [5, w310, w409, w704, w850, w878, w939] (BT.nd BT.lf [5, w310, w409, w720, w850, w878, w939] BT.lf)) [5, w310, w409, w730, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w730, w850, w932, w939] BT.lf) [5, w310, w409, w731, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLLRRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w732, w850, w878, w939] BT.lf) [5, w310, w409, w733, w850, w878, w939] (BT.nd BT.lf [5, w310, w409, w734, w850, w878, w939] BT.lf)) [5, w310, w409, w735, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w736, w850, w878, w939] BT.lf) [5, w310, w409, w737, w850, w878, w939] BT.lf)) [5, w310, w409, w738, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w738, w850, w896, w939] BT.lf) [5, w310, w409, w739, w850, w878, w939] (BT.nd BT.lf [5, w310, w409, w740, w850, w878, w939] BT.lf)) [5, w310, w409, w741, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w742, w850, w878, w939] BT.lf) [5, w310, w409, w743, w848, w878, w939] BT.lf)))

noncomputable def certTreeLLLRRLR : BT :=
  BT.nd certTreeLLLRRLRL [5, w310, w409, w731, w850, w930, w939] certTreeLLLRRLRR

noncomputable def certTreeLLLRRL : BT :=
  BT.nd certTreeLLLRRLL [5, w310, w409, w551, w696, w814, w878] certTreeLLLRRLR

noncomputable def certTreeLLLRRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w744, w850, w878, w939] BT.lf) [5, w310, w409, w745, w814, w850, w878] (BT.nd BT.lf [5, w310, w409, w745, w838, w878, w939] BT.lf)) [5, w310, w409, w745, w847, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w745, w848, w878, w939] BT.lf) [5, w310, w409, w745, w849, w878, w939] (BT.nd BT.lf [5, w310, w409, w745, w850, w855, w939] BT.lf))) [5, w310, w409, w745, w850, w864, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w745, w850, w878, w939] BT.lf) [5, w310, w409, w745, w850, w878, w973] (BT.nd BT.lf [5, w310, w409, w745, w850, w878, w978] BT.lf)) [5, w310, w409, w745, w850, w878, w983] (BT.nd (BT.nd BT.lf [5, w310, w409, w745, w850, w896, w939] BT.lf) [5, w310, w409, w745, w850, w914, w939] BT.lf)))

noncomputable def certTreeLLLRRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w745, w850, w932, w939] BT.lf) [5, w310, w409, w745, w854, w878, w939] (BT.nd BT.lf [5, w310, w409, w745, w869, w878, w939] BT.lf)) [5, w310, w409, w746, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w776, w850, w878, w939] BT.lf) [5, w310, w409, w776, w854, w878, w939] (BT.nd BT.lf [5, w310, w409, w805, w814, w850, w878] BT.lf))) [5, w310, w409, w807, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w813, w850, w878, w939] BT.lf) [5, w310, w409, w814, w823, w850, w878] (BT.nd BT.lf [5, w310, w409, w814, w850, w878] BT.lf)) [5, w310, w409, w814, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w815, w850, w878, w939] BT.lf) [5, w310, w409, w816, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLLRRRL : BT :=
  BT.nd certTreeLLLRRRLL [5, w310, w409, w745, w850, w930, w939] certTreeLLLRRRLR

noncomputable def certTreeLLLRRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w409, w819, w850, w878, w939] BT.lf) [5, w310, w409, w820, w850, w878, w939] (BT.nd BT.lf [5, w310, w409, w820, w869, w878, w939] BT.lf)) [5, w310, w409, w822, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w409, w823, w850, w878, w939] BT.lf) [5, w310, w409, w838, w852, w878, w939] (BT.nd BT.lf [5, w310, w409, w850, w852, w878, w939] BT.lf))) [5, w310, w427, w551, w696, w896, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w435, w805, w850, w878, w939] BT.lf) [5, w310, w444, w745, w850, w878, w939] (BT.nd BT.lf [5, w310, w445, w551, w696, w878, w939] BT.lf)) [5, w310, w446, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w453, w805, w850, w878, w939] BT.lf) [5, w310, w458, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLLRRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w461, w745, w850, w878, w939] BT.lf) [5, w310, w466, w805, w850, w878, w939] (BT.nd BT.lf [5, w310, w471, w805, w850, w878, w939] BT.lf)) [5, w310, w472, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w474, w551, w799, w878, w939] BT.lf) [5, w310, w474, w661, w696, w878, w939] BT.lf)) [5, w310, w475, w551, w797, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w475, w660, w696, w878, w939] BT.lf) [5, w310, w475, w805, w850, w878, w939] (BT.nd BT.lf [5, w310, w486, w551, w799, w878, w939] BT.lf)) [5, w310, w486, w551, w805, w878, w978] (BT.nd (BT.nd BT.lf [5, w310, w486, w661, w696, w878, w939] BT.lf) [5, w310, w486, w663, w696, w878, w973] BT.lf)))

noncomputable def certTreeLLLRRRR : BT :=
  BT.nd certTreeLLLRRRRL [5, w310, w459, w805, w850, w878, w939] certTreeLLLRRRRR

noncomputable def certTreeLLLRRR : BT :=
  BT.nd certTreeLLLRRRL [5, w310, w409, w817, w850, w878, w939] certTreeLLLRRRR

noncomputable def certTreeLLLRR : BT :=
  BT.nd certTreeLLLRRL [5, w310, w409, w743, w850, w878, w939] certTreeLLLRRR

noncomputable def certTreeLLLR : BT :=
  BT.nd certTreeLLLRL [5, w263, w409, w551, w696, w896, w939] certTreeLLLRR

noncomputable def certTreeLLL : BT :=
  BT.nd certTreeLLLL [5, w226, w409, w850, w863, w930, w939] certTreeLLLR

noncomputable def certTreeLLRLLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w486, w793, w850, w878, w939] BT.lf) [5, w310, w486, w805, w831, w878, w939] (BT.nd BT.lf [5, w310, w486, w805, w850, w878, w939] BT.lf)) [5, w310, w502, w745, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w551, w663, w696, w814, w878] BT.lf) [5, w310, w551, w679, w805, w814, w878] (BT.nd BT.lf [5, w310, w551, w696, w793, w814, w878] BT.lf))) [5, w310, w551, w696, w805, w814, w878] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w551, w696, w805, w814, w937] BT.lf) [5, w310, w551, w696, w814, w871, w878] (BT.nd BT.lf [5, w310, w551, w704, w805, w878, w939] BT.lf)) [5, w310, w551, w720, w805, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w551, w724, w805, w878, w939] BT.lf) [5, w310, w551, w725, w805, w878, w978] BT.lf)))

noncomputable def certTreeLLRLLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w551, w738, w805, w896, w939] BT.lf) [5, w310, w551, w739, w805, w878, w939] (BT.nd BT.lf [5, w310, w551, w741, w805, w878, w939] BT.lf)) [5, w310, w551, w745, w799, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w551, w745, w805, w878, w978] BT.lf) [5, w310, w551, w775, w805, w814, w878] (BT.nd BT.lf [5, w310, w551, w799, w821, w878, w939] BT.lf))) [5, w310, w551, w805, w814, w819, w878] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w551, w805, w814, w850, w878] BT.lf) [5, w310, w551, w805, w814, w878, w979] (BT.nd BT.lf [5, w310, w551, w805, w819, w878, w939] BT.lf)) [5, w310, w551, w805, w823, w878, w978] (BT.nd (BT.nd BT.lf [5, w310, w580, w805, w850, w878, w939] BT.lf) [5, w310, w581, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLRLLLL : BT :=
  BT.nd certTreeLLRLLLLL [5, w310, w551, w738, w805, w878, w939] certTreeLLRLLLLR

noncomputable def certTreeLLRLLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w645, w745, w850, w878, w939] BT.lf) [5, w310, w646, w745, w850, w878, w939] (BT.nd BT.lf [5, w310, w653, w745, w850, w878, w939] BT.lf)) [5, w310, w663, w823, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w696, w805, w814, w850, w878] BT.lf) [5, w310, w725, w805, w831, w878, w939] (BT.nd BT.lf [5, w310, w725, w805, w850, w878, w939] BT.lf))) [5, w310, w730, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w731, w793, w850, w878, w939] BT.lf) [5, w310, w731, w805, w850, w878, w939] (BT.nd BT.lf [5, w310, w738, w805, w850, w878, w939] BT.lf)) [5, w310, w745, w785, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w745, w793, w850, w878, w939] BT.lf) [5, w310, w745, w805, w831, w878, w939] BT.lf)))

noncomputable def certTreeLLRLLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w745, w810, w850, w878, w939] BT.lf) [5, w310, w745, w850, w865, w878, w939] (BT.nd BT.lf [5, w310, w793, w817, w850, w878, w939] BT.lf)) [5, w310, w805, w807, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w805, w811, w850, w878, w939] BT.lf) [5, w310, w805, w814, w823, w850, w878] (BT.nd BT.lf [5, w310, w805, w814, w850, w878] BT.lf))) [5, w310, w805, w814, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w310, w805, w815, w850, w878, w939] BT.lf) [5, w310, w805, w822, w850, w878, w939] (BT.nd BT.lf [5, w310, w805, w823, w831, w878, w939] BT.lf)) [5, w310, w805, w823, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w310, w805, w850, w851, w878, w939] BT.lf) [5, w310, w823, w850, w871, w878, w939] BT.lf)))

noncomputable def certTreeLLRLLLR : BT :=
  BT.nd certTreeLLRLLLRL [5, w310, w745, w805, w850, w878, w939] certTreeLLRLLLRR

noncomputable def certTreeLLRLLL : BT :=
  BT.nd certTreeLLRLLLL [5, w310, w589, w805, w850, w878, w939] certTreeLLRLLLR

noncomputable def certTreeLLRLLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w341, w551, w775, w805, w878, w939] BT.lf) [5, w353, w409, w745, w850, w878, w939] (BT.nd BT.lf [5, w359, w551, w775, w805, w878, w939] BT.lf)) [5, w362, w409, w745, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w363, w551, w775, w805, w878, w939] BT.lf) [5, w364, w409, w745, w850, w878, w939] (BT.nd BT.lf [5, w379, w447, w551, w696, w878, w939] BT.lf))) [5, w409, w436, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w437, w551, w696, w878, w939] BT.lf) [5, w409, w438, w551, w696, w878, w939] (BT.nd BT.lf [5, w409, w439, w527, w696, w878, w939] BT.lf)) [5, w409, w439, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [5, w409, w439, w696, w850, w878, w939] BT.lf) [5, w409, w460, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRLLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w475, w551, w751, w878, w939] BT.lf) [5, w409, w475, w602, w696, w878, w939] (BT.nd BT.lf [5, w409, w486, w636, w836, w878, w939] BT.lf)) [5, w409, w486, w752, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w409, w492, w745, w850, w878, w939] BT.lf) [5, w409, w499, w745, w850, w878, w939] (BT.nd BT.lf [5, w409, w503, w745, w850, w878, w939] BT.lf))) [5, w409, w509, w745, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w551, w610, w696, w878, w939] BT.lf) [5, w409, w551, w636, w696, w814, w878] (BT.nd BT.lf [5, w409, w551, w636, w718, w878, w939] BT.lf)) [5, w409, w551, w696, w775, w814, w878] (BT.nd (BT.nd BT.lf [5, w409, w551, w696, w809, w878, w939] BT.lf) [5, w409, w551, w738, w775, w878, w939] BT.lf)))

noncomputable def certTreeLLRLLRL : BT :=
  BT.nd certTreeLLRLLRLL [5, w409, w460, w696, w850, w878, w939] certTreeLLRLLRLR

noncomputable def certTreeLLRLLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w551, w738, w863, w878, w939] BT.lf) [5, w409, w551, w740, w775, w878, w939] (BT.nd BT.lf [5, w409, w551, w741, w775, w878, w939] BT.lf)) [5, w409, w551, w745, w771, w878, w939] (BT.nd (BT.nd BT.lf [5, w409, w551, w745, w775, w878, w978] BT.lf) [5, w409, w551, w775, w805, w814, w878] (BT.nd BT.lf [5, w409, w551, w775, w819, w878, w939] BT.lf))) [5, w409, w551, w775, w822, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w588, w636, w696, w878, w939] BT.lf) [5, w409, w589, w636, w696, w878, w973] (BT.nd BT.lf [5, w409, w589, w636, w836, w878, w939] BT.lf)) [5, w409, w595, w636, w696, w896, w939] (BT.nd (BT.nd BT.lf [5, w409, w608, w745, w850, w878, w939] BT.lf) [5, w409, w609, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLRLLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w626, w745, w850, w878, w939] BT.lf) [5, w409, w636, w720, w850, w878, w939] (BT.nd BT.lf [5, w409, w636, w730, w850, w878, w939] BT.lf)) [5, w409, w636, w731, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w409, w636, w738, w850, w878, w939] BT.lf) [5, w409, w636, w745, w836, w878, w939] BT.lf)) [5, w409, w636, w745, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w636, w823, w850, w878, w939] BT.lf) [5, w409, w636, w836, w852, w878, w939] (BT.nd BT.lf [5, w409, w720, w850, w863, w878, w939] BT.lf)) [5, w409, w730, w775, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w409, w730, w850, w863, w878, w939] BT.lf) [5, w409, w731, w765, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLRLLRR : BT :=
  BT.nd certTreeLLRLLRRL [5, w409, w619, w745, w850, w878, w939] certTreeLLRLLRRR

noncomputable def certTreeLLRLLR : BT :=
  BT.nd certTreeLLRLLRL [5, w409, w551, w738, w775, w896, w939] certTreeLLRLLRR

noncomputable def certTreeLLRLL : BT :=
  BT.nd certTreeLLRLLL [5, w335, w409, w551, w696, w878, w939] certTreeLLRLLR

noncomputable def certTreeLLRLRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w731, w850, w863, w878, w939] BT.lf) [5, w409, w738, w775, w850, w878, w939] (BT.nd BT.lf [5, w409, w738, w850, w863, w878, w939] BT.lf)) [5, w409, w745, w758, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w409, w745, w765, w850, w878, w939] BT.lf) [5, w409, w745, w775, w831, w878, w939] (BT.nd BT.lf [5, w409, w745, w775, w850, w878, w939] BT.lf))) [5, w409, w745, w777, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w745, w828, w863, w878, w939] BT.lf) [5, w409, w745, w850, w855, w863, w939] (BT.nd BT.lf [5, w409, w745, w850, w856, w878, w939] BT.lf)) [5, w409, w745, w850, w860, w878, w939] (BT.nd (BT.nd BT.lf [5, w409, w745, w850, w863, w878, w939] BT.lf) [5, w409, w745, w863, w871, w878, w939] BT.lf)))

noncomputable def certTreeLLRLRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w409, w823, w850, w863, w878, w939] BT.lf) [5, w435, w551, w775, w805, w878, w939] (BT.nd BT.lf [5, w439, w551, w696, w805, w878, w939] BT.lf)) [5, w445, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [5, w447, w636, w663, w696, w878, w939] BT.lf) [5, w453, w551, w775, w805, w878, w939] (BT.nd BT.lf [5, w455, w551, w775, w805, w878, w939] BT.lf))) [5, w466, w551, w775, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w471, w551, w775, w805, w878, w939] BT.lf) [5, w471, w636, w663, w696, w878, w939] (BT.nd BT.lf [5, w472, w551, w775, w805, w878, w939] BT.lf)) [5, w472, w636, w663, w696, w878, w939] (BT.nd (BT.nd BT.lf [5, w475, w509, w551, w696, w878, w939] BT.lf) [5, w475, w551, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLRLRLL : BT :=
  BT.nd certTreeLLRLRLLL [5, w409, w775, w823, w850, w878, w939] certTreeLLRLRLLR

noncomputable def certTreeLLRLRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w486, w513, w551, w750, w878, w939] BT.lf) [5, w486, w513, w600, w696, w878, w939] (BT.nd BT.lf [5, w486, w551, w752, w805, w878, w939] BT.lf)) [5, w486, w551, w758, w805, w878, w939] (BT.nd (BT.nd BT.lf [5, w486, w551, w775, w805, w878, w939] BT.lf) [5, w486, w551, w805, w863, w878, w939] (BT.nd BT.lf [5, w486, w603, w663, w696, w878, w939] BT.lf))) [5, w486, w619, w663, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w486, w636, w653, w696, w878, w939] BT.lf) [5, w486, w636, w663, w696, w878, w939] (BT.nd BT.lf [5, w486, w636, w696, w871, w878, w939] BT.lf)) [5, w486, w636, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [5, w486, w663, w696, w863, w878, w939] BT.lf) [5, w486, w696, w863, w871, w878, w939] BT.lf)))

noncomputable def certTreeLLRLRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w486, w805, w850, w863, w878, w939] BT.lf) [5, w551, w580, w775, w805, w878, w939] (BT.nd BT.lf [5, w551, w581, w775, w805, w878, w939] BT.lf)) [5, w551, w589, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [5, w551, w610, w696, w805, w878, w939] BT.lf) [5, w551, w636, w696, w805, w814, w878] (BT.nd BT.lf [5, w551, w636, w720, w805, w878, w939] BT.lf))) [5, w551, w636, w738, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w551, w696, w775, w805, w814, w878] BT.lf) [5, w551, w725, w758, w805, w878, w939] (BT.nd BT.lf [5, w551, w725, w775, w805, w878, w939] BT.lf)) [5, w551, w730, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [5, w551, w731, w775, w805, w878, w939] BT.lf) [5, w551, w738, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLRLRLR : BT :=
  BT.nd certTreeLLRLRLRL [5, w486, w775, w805, w850, w878, w939] certTreeLLRLRLRR

noncomputable def certTreeLLRLRL : BT :=
  BT.nd certTreeLLRLRLL [5, w475, w636, w663, w696, w878, w939] certTreeLLRLRLR

noncomputable def certTreeLLRLRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w551, w745, w775, w785, w878, w939] BT.lf) [5, w551, w745, w775, w805, w878, w939] (BT.nd BT.lf [5, w551, w745, w805, w863, w878, w939] BT.lf)) [5, w551, w752, w805, w823, w878, w939] (BT.nd (BT.nd BT.lf [5, w551, w758, w805, w823, w878, w939] BT.lf) [5, w551, w775, w776, w805, w878, w939] (BT.nd BT.lf [5, w551, w775, w805, w811, w878, w939] BT.lf))) [5, w551, w775, w805, w814, w823, w878] (BT.nd (BT.nd (BT.nd BT.lf [5, w551, w775, w805, w814, w878] BT.lf) [5, w551, w775, w805, w814, w878, w939] (BT.nd BT.lf [5, w551, w775, w805, w815, w878, w939] BT.lf)) [5, w551, w775, w805, w822, w878, w939] (BT.nd (BT.nd BT.lf [5, w551, w775, w805, w823, w878, w939] BT.lf) [5, w551, w775, w823, w871, w878, w939] BT.lf)))

noncomputable def certTreeLLRLRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w589, w636, w653, w696, w878, w939] BT.lf) [5, w636, w653, w669, w696, w878, w939] (BT.nd BT.lf [5, w636, w653, w696, w745, w878, w939] BT.lf)) [5, w636, w663, w696, w823, w878, w939] (BT.nd (BT.nd BT.lf [5, w636, w696, w823, w871, w878, w939] BT.lf) [5, w636, w745, w805, w850, w878, w939] (BT.nd BT.lf [5, w636, w805, w823, w850, w878, w939] BT.lf))) [5, w745, w775, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [5, w745, w805, w850, w863, w878, w939] BT.lf) [5, w775, w805, w823, w850, w878, w939] (BT.nd BT.lf [5, w805, w823, w850, w863, w878, w939] BT.lf)) [6, w11, w226, w310, w551, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w13, w226, w310, w805, w850, w878] BT.lf) [6, w13, w226, w310, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLRLRRL : BT :=
  BT.nd certTreeLLRLRRLL [5, w551, w805, w823, w863, w878, w939] certTreeLLRLRRLR

noncomputable def certTreeLLRLRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w13, w226, w551, w775, w805, w878, w939] BT.lf) [6, w13, w310, w409, w745, w850, w878] (BT.nd BT.lf [6, w13, w310, w409, w745, w850, w878, w939] BT.lf)) [6, w23, w226, w310, w409, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w25, w226, w310, w805, w850, w878, w939] BT.lf) [6, w25, w226, w310, w805, w850, w939] (BT.nd BT.lf [6, w25, w226, w551, w775, w805, w878, w939] BT.lf))) [6, w25, w226, w551, w775, w805, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w25, w310, w409, w745, w850, w878, w939] BT.lf) [6, w25, w310, w409, w745, w850, w939] (BT.nd BT.lf [6, w27, w226, w409, w551, w696, w878, w939] BT.lf)) [6, w27, w226, w409, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w28, w226, w310, w805, w850, w878, w939] BT.lf) [6, w28, w226, w310, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLRLRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w28, w310, w409, w745, w878, w939] BT.lf) [6, w29, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w29, w310, w551, w696, w805, w878, w939] BT.lf)) [6, w30, w226, w310, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w30, w226, w310, w850, w878, w939] BT.lf) [6, w30, w226, w551, w775, w805, w878, w939] BT.lf)) [6, w30, w226, w551, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w31, w226, w551, w775, w805, w878, w939] BT.lf) [6, w31, w226, w551, w805, w878, w939] (BT.nd BT.lf [6, w32, w310, w409, w745, w850, w878, w939] BT.lf)) [6, w32, w310, w409, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w33, w310, w409, w551, w696, w878, w939] BT.lf) [6, w34, w37, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRLRRR : BT :=
  BT.nd certTreeLLRLRRRL [6, w28, w310, w409, w745, w850, w878, w939] certTreeLLRLRRRR

noncomputable def certTreeLLRLRR : BT :=
  BT.nd certTreeLLRLRRL [6, w13, w226, w551, w775, w805, w878] certTreeLLRLRRR

noncomputable def certTreeLLRLR : BT :=
  BT.nd certTreeLLRLRL [5, w551, w745, w758, w805, w878, w939] certTreeLLRLRR

noncomputable def certTreeLLRL : BT :=
  BT.nd certTreeLLRLL [5, w409, w731, w775, w850, w878, w939] certTreeLLRLR

noncomputable def certTreeLLRRLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w34, w44, w310, w409, w696, w878, w939] BT.lf) [6, w34, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w34, w310, w409, w696, w850, w878, w939] BT.lf)) [6, w34, w310, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w34, w409, w551, w636, w696, w878, w939] BT.lf) [6, w34, w409, w551, w696, w775, w878, w939] (BT.nd BT.lf [6, w35, w310, w409, w551, w696, w878, w939] BT.lf))) [6, w36, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w37, w40, w226, w551, w696, w878, w939] BT.lf) [6, w37, w44, w226, w409, w696, w878, w939] (BT.nd BT.lf [6, w37, w195, w409, w551, w696, w878, w939] BT.lf)) [6, w37, w226, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w37, w226, w409, w696, w850, w878, w939] BT.lf) [6, w37, w226, w551, w696, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLRRLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w37, w409, w551, w696, w745, w878, w939] BT.lf) [6, w38, w226, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w39, w226, w409, w551, w696, w878, w939] BT.lf)) [6, w40, w44, w226, w310, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w40, w195, w310, w551, w696, w878, w939] BT.lf) [6, w40, w226, w310, w551, w696, w878, w939] (BT.nd BT.lf [6, w40, w226, w310, w696, w850, w878, w939] BT.lf))) [6, w40, w226, w551, w636, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w40, w226, w551, w696, w775, w878, w939] BT.lf) [6, w40, w241, w310, w551, w696, w878, w939] (BT.nd BT.lf [6, w40, w310, w486, w551, w696, w878, w939] BT.lf)) [6, w40, w310, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [6, w41, w226, w310, w551, w696, w878, w939] BT.lf) [6, w42, w226, w310, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRRLLL : BT :=
  BT.nd certTreeLLRRLLLL [6, w37, w409, w486, w551, w696, w878, w939] certTreeLLRRLLLR

noncomputable def certTreeLLRRLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w44, w195, w310, w409, w696, w878, w939] BT.lf) [6, w44, w226, w310, w409, w696, w878, w939] (BT.nd BT.lf [6, w44, w226, w310, w696, w805, w878, w939] BT.lf)) [6, w44, w226, w321, w409, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w44, w226, w409, w636, w696, w878, w939] BT.lf) [6, w44, w226, w409, w696, w775, w878, w939] (BT.nd BT.lf [6, w44, w310, w409, w486, w696, w878, w939] BT.lf))) [6, w44, w310, w409, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w45, w226, w310, w409, w696, w878, w939] BT.lf) [6, w46, w226, w310, w409, w696, w878, w939] (BT.nd BT.lf [6, w47, w226, w409, w551, w696, w878, w939] BT.lf)) [6, w49, w226, w310, w409, w551, w696, w939] (BT.nd (BT.nd BT.lf [6, w51, w226, w310, w805, w850, w878, w939] BT.lf) [6, w51, w226, w551, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLRRLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w53, w226, w310, w409, w551, w696, w878] BT.lf) [6, w59, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w60, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w61, w195, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w61, w226, w409, w551, w696, w878, w939] BT.lf) [6, w61, w226, w409, w696, w850, w878, w939] (BT.nd BT.lf [6, w61, w226, w551, w696, w805, w878, w939] BT.lf))) [6, w61, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w61, w409, w551, w696, w745, w878, w939] BT.lf) [6, w62, w226, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w63, w226, w409, w551, w696, w878, w939] BT.lf)) [6, w64, w226, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w65, w310, w486, w551, w696, w878, w939] BT.lf) [6, w66, w226, w310, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRRLLR : BT :=
  BT.nd certTreeLLRRLLRL [6, w51, w310, w409, w745, w850, w878, w939] certTreeLLRRLLRR

noncomputable def certTreeLLRRLL : BT :=
  BT.nd certTreeLLRRLLL [6, w43, w310, w409, w551, w696, w878, w939] certTreeLLRRLLR

noncomputable def certTreeLLRRLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w68, w226, w310, w551, w805, w878, w939] BT.lf) [6, w68, w310, w409, w551, w745, w878, w939] (BT.nd BT.lf [6, w69, w226, w310, w409, w551, w878, w939] BT.lf)) [6, w70, w226, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w73, w226, w310, w805, w850, w878, w939] BT.lf) [6, w73, w226, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w73, w226, w775, w805, w878, w939] BT.lf))) [6, w73, w310, w409, w745, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w75, w226, w310, w409, w551, w696, w878] BT.lf) [6, w80, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w81, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w81, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w81, w310, w551, w696, w805, w878, w939] BT.lf) [6, w81, w409, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRRLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w82, w310, w409, w551, w696, w878, w939] BT.lf) [6, w83, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w84, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w85, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w87, w226, w409, w551, w696, w878, w939] BT.lf) [6, w88, w226, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w89, w226, w409, w551, w696, w878, w939] BT.lf))) [6, w90, w226, w409, w636, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w91, w226, w310, w409, w696, w878, w939] BT.lf) [6, w92, w226, w310, w409, w696, w878, w939] (BT.nd BT.lf [6, w93, w226, w310, w409, w850, w878, w939] BT.lf)) [6, w93, w226, w409, w551, w775, w878, w939] (BT.nd (BT.nd BT.lf [6, w94, w226, w310, w409, w551, w878, w939] BT.lf) [6, w95, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRRLRL : BT :=
  BT.nd certTreeLLRRLRLL [6, w81, w409, w551, w696, w775, w878, w939] certTreeLLRRLRLR

noncomputable def certTreeLLRRLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w99, w226, w310, w805, w850, w878, w939] BT.lf) [6, w99, w226, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w99, w310, w409, w745, w850, w878, w939] BT.lf)) [6, w99, w310, w745, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w103, w226, w310, w409, w551, w878, w939] BT.lf) [6, w107, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w108, w310, w409, w551, w696, w878, w939] BT.lf))) [6, w110, w226, w310, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w112, w226, w310, w409, w696, w878, w939] BT.lf) [6, w113, w226, w310, w551, w805, w878, w939] (BT.nd BT.lf [6, w116, w226, w310, w805, w850, w878, w939] BT.lf)) [6, w116, w226, w551, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w116, w226, w805, w850, w878, w939] BT.lf) [6, w116, w310, w409, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLRRLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w121, w226, w310, w409, w696, w878, w939] BT.lf) [6, w122, w226, w310, w409, w551, w878, w939] (BT.nd BT.lf [6, w125, w226, w409, w551, w696, w878, w939] BT.lf)) [6, w126, w226, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w128, w226, w310, w551, w696, w878, w939] BT.lf) [6, w129, w226, w310, w551, w696, w878, w939] BT.lf)) [6, w131, w226, w310, w409, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w132, w226, w310, w409, w850, w878, w939] BT.lf) [6, w134, w195, w310, w409, w551, w696, w939] (BT.nd BT.lf [6, w134, w226, w310, w409, w551, w696, w939] BT.lf)) [6, w135, w195, w310, w409, w551, w696, w878] (BT.nd (BT.nd BT.lf [6, w136, w226, w310, w805, w850, w878, w939] BT.lf) [6, w136, w226, w551, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLRRLRR : BT :=
  BT.nd certTreeLLRRLRRL [6, w116, w409, w745, w850, w878, w939] certTreeLLRRLRRR

noncomputable def certTreeLLRRLR : BT :=
  BT.nd certTreeLLRRLRL [6, w97, w226, w310, w409, w551, w696, w939] certTreeLLRRLRR

noncomputable def certTreeLLRRL : BT :=
  BT.nd certTreeLLRRLL [6, w67, w226, w310, w551, w696, w878, w939] certTreeLLRRLR

noncomputable def certTreeLLRRRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w136, w310, w805, w850, w878, w939] BT.lf) [6, w136, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w140, w226, w310, w409, w551, w878, w939] BT.lf)) [6, w148, w310, w409, w551, w696, w896, w939] (BT.nd (BT.nd BT.lf [6, w149, w226, w310, w805, w850, w878, w939] BT.lf) [6, w149, w226, w398, w551, w696, w878, w939] (BT.nd BT.lf [6, w149, w226, w409, w551, w750, w878, w939] BT.lf))) [6, w149, w226, w409, w600, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w149, w226, w551, w775, w805, w878, w939] BT.lf) [6, w149, w310, w409, w533, w696, w878, w939] (BT.nd BT.lf [6, w149, w310, w409, w551, w696, w896, w939] BT.lf)) [6, w149, w310, w409, w551, w717, w878, w939] (BT.nd (BT.nd BT.lf [6, w149, w310, w409, w745, w850, w878, w939] BT.lf) [6, w149, w310, w444, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRRRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w150, w237, w409, w551, w696, w878, w939] BT.lf) [6, w151, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w152, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w153, w226, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w154, w226, w409, w551, w696, w878, w939] BT.lf) [6, w155, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w160, w226, w310, w805, w850, w878, w939] BT.lf))) [6, w160, w226, w551, w775, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w160, w310, w409, w745, w850, w878, w939] BT.lf) [6, w161, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w162, w226, w310, w551, w696, w878, w939] BT.lf)) [6, w167, w226, w310, w409, w836, w878, w939] (BT.nd (BT.nd BT.lf [6, w167, w226, w310, w805, w850, w878, w939] BT.lf) [6, w167, w226, w551, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLLRRRLL : BT :=
  BT.nd certTreeLLRRRLLL [6, w150, w226, w409, w551, w696, w878, w939] certTreeLLRRRLLR

noncomputable def certTreeLLRRRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w167, w310, w409, w745, w850, w878, w939] BT.lf) [6, w168, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w169, w226, w310, w409, w696, w878, w939] BT.lf)) [6, w170, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w171, w310, w409, w551, w696, w878, w939] BT.lf) [6, w171, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [6, w172, w310, w409, w551, w696, w878, w939] BT.lf))) [6, w172, w409, w551, w626, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w173, w310, w409, w551, w696, w878, w939] BT.lf) [6, w174, w257, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w174, w282, w409, w551, w696, w878, w939] BT.lf)) [6, w174, w310, w409, w527, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w174, w310, w409, w551, w696, w878, w939] BT.lf) [6, w174, w310, w409, w696, w850, w878, w939] BT.lf)))

noncomputable def certTreeLLRRRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w174, w353, w409, w551, w696, w878, w939] BT.lf) [6, w174, w379, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w174, w409, w527, w636, w696, w878, w939] BT.lf)) [6, w174, w409, w551, w616, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w174, w409, w551, w636, w696, w878, w939] BT.lf) [6, w174, w409, w551, w696, w775, w878, w939] BT.lf)) [6, w174, w409, w551, w696, w863, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w174, w409, w551, w696, w878, w939, w961] BT.lf) [6, w174, w409, w551, w696, w878, w939, w976] (BT.nd BT.lf [6, w174, w409, w636, w663, w696, w878, w939] BT.lf)) [6, w174, w409, w636, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w174, w551, w636, w696, w805, w878, w939] BT.lf) [6, w177, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRRRLR : BT :=
  BT.nd certTreeLLRRRLRL [6, w174, w310, w551, w696, w805, w878, w939] certTreeLLRRRLRR

noncomputable def certTreeLLRRRL : BT :=
  BT.nd certTreeLLRRRLL [6, w167, w263, w409, w551, w696, w878, w939] certTreeLLRRRLR

noncomputable def certTreeLLRRRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w180, w226, w310, w805, w850, w878, w939] BT.lf) [6, w180, w226, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w180, w310, w409, w745, w850, w878, w939] BT.lf)) [6, w181, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w182, w226, w551, w775, w805, w878, w939] BT.lf) [6, w183, w226, w310, w805, w850, w878, w939] (BT.nd BT.lf [6, w183, w226, w551, w775, w805, w878, w939] BT.lf))) [6, w184, w226, w310, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w184, w310, w409, w745, w850, w878, w939] BT.lf) [6, w185, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w185, w310, w409, w696, w850, w878, w939] BT.lf)) [6, w185, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w185, w409, w551, w696, w775, w878, w939] BT.lf) [6, w185, w409, w551, w696, w863, w878, w939] BT.lf)))

noncomputable def certTreeLLRRRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w187, w226, w310, w805, w850, w878, w939] BT.lf) [6, w187, w226, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w187, w310, w409, w745, w850, w878, w939] BT.lf)) [6, w188, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w189, w310, w409, w551, w696, w878, w939] BT.lf) [6, w193, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w193, w409, w551, w636, w696, w878, w939] BT.lf))) [6, w195, w226, w310, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w226, w551, w775, w805, w878, w939] BT.lf) [6, w195, w262, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w195, w263, w409, w551, w696, w878, w939] BT.lf)) [6, w195, w286, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w286, w409, w551, w696, w896, w939] BT.lf) [6, w195, w287, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLLRRRRL : BT :=
  BT.nd certTreeLLRRRRLL [6, w185, w409, w696, w850, w863, w878, w939] certTreeLLRRRRLR

noncomputable def certTreeLLRRRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w305, w409, w551, w696, w878, w939] BT.lf) [6, w195, w310, w398, w551, w696, w878, w939] (BT.nd BT.lf [6, w195, w310, w404, w551, w696, w878, w939] BT.lf)) [6, w195, w310, w409, w532, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w532, w696, w896, w939] BT.lf) [6, w195, w310, w409, w533, w696, w878, w939] (BT.nd BT.lf [6, w195, w310, w409, w546, w696, w878, w939] BT.lf))) [6, w195, w310, w409, w551, w691, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w551, w696, w791, w878] BT.lf) [6, w195, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w195, w310, w409, w551, w696, w878, w960] BT.lf)) [6, w195, w310, w409, w551, w696, w878, w973] (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w551, w696, w878, w978] BT.lf) [6, w195, w310, w409, w551, w696, w886, w939] BT.lf)))

noncomputable def certTreeLLRRRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w551, w696, w890, w939] BT.lf) [6, w195, w310, w409, w551, w696, w892, w939] (BT.nd BT.lf [6, w195, w310, w409, w551, w696, w896, w939] BT.lf)) [6, w195, w310, w409, w551, w696, w914, w939] (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w551, w696, w930, w939] BT.lf) [6, w195, w310, w409, w551, w710, w878, w939] BT.lf)) [6, w195, w310, w409, w551, w713, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w551, w716, w878, w939] BT.lf) [6, w195, w310, w409, w551, w717, w878, w939] (BT.nd BT.lf [6, w195, w310, w409, w551, w750, w878, w939] BT.lf)) [6, w195, w310, w409, w551, w781, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w551, w797, w878, w939] BT.lf) [6, w195, w310, w409, w551, w836, w878, w939] BT.lf)))

noncomputable def certTreeLLRRRRR : BT :=
  BT.nd certTreeLLRRRRRL [6, w195, w310, w409, w551, w696, w888, w939] certTreeLLRRRRRR

noncomputable def certTreeLLRRRR : BT :=
  BT.nd certTreeLLRRRRL [6, w195, w299, w409, w551, w696, w878, w939] certTreeLLRRRRR

noncomputable def certTreeLLRRR : BT :=
  BT.nd certTreeLLRRRL [6, w177, w409, w551, w636, w696, w878, w939] certTreeLLRRRR

noncomputable def certTreeLLRR : BT :=
  BT.nd certTreeLLRRL [6, w136, w310, w409, w745, w850, w878, w939] certTreeLLRRR

noncomputable def certTreeLLR : BT :=
  BT.nd certTreeLLRL [6, w34, w40, w310, w551, w696, w878, w939] certTreeLLRR

noncomputable def certTreeLL : BT :=
  BT.nd certTreeLLL [5, w310, w486, w663, w836, w878, w939] certTreeLLR

noncomputable def certTreeLRLLLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w573, w696, w878, w939] BT.lf) [6, w195, w310, w409, w583, w696, w878, w939] (BT.nd BT.lf [6, w195, w310, w409, w584, w696, w878, w939] BT.lf)) [6, w195, w310, w409, w600, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w614, w696, w878, w939] BT.lf) [6, w195, w310, w409, w649, w696, w878, w939] (BT.nd BT.lf [6, w195, w310, w409, w660, w696, w878, w939] BT.lf))) [6, w195, w310, w409, w685, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w696, w831, w878, w939] BT.lf) [6, w195, w310, w409, w696, w842, w878, w939] (BT.nd BT.lf [6, w195, w310, w409, w696, w850, w878, w939] BT.lf)) [6, w195, w310, w409, w696, w850, w896, w939] (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w738, w850, w878, w939] BT.lf) [6, w195, w310, w409, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRLLLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w310, w409, w850, w878, w931, w939] BT.lf) [6, w195, w310, w427, w551, w696, w878, w939] (BT.nd BT.lf [6, w195, w310, w443, w551, w696, w878, w939] BT.lf)) [6, w195, w310, w444, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w310, w457, w551, w696, w878, w939] BT.lf) [6, w195, w310, w458, w551, w696, w878, w939] (BT.nd BT.lf [6, w195, w310, w502, w551, w696, w878, w939] BT.lf))) [6, w195, w310, w551, w645, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w310, w551, w653, w696, w878, w939] BT.lf) [6, w195, w310, w551, w679, w805, w878, w939] (BT.nd BT.lf [6, w195, w310, w551, w696, w785, w878, w939] BT.lf)) [6, w195, w310, w551, w696, w791, w805, w878] (BT.nd (BT.nd BT.lf [6, w195, w310, w551, w696, w793, w878, w939] BT.lf) [6, w195, w310, w551, w696, w805, w878, w939] BT.lf)))

noncomputable def certTreeLRLLLLL : BT :=
  BT.nd certTreeLRLLLLLL [6, w195, w310, w409, w805, w850, w878, w939] certTreeLRLLLLLR

noncomputable def certTreeLRLLLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w310, w551, w738, w805, w878, w939] BT.lf) [6, w195, w310, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w195, w310, w551, w805, w850, w878, w939] BT.lf)) [6, w195, w310, w551, w805, w878, w939, w979] (BT.nd (BT.nd BT.lf [6, w195, w310, w696, w805, w850, w878, w939] BT.lf) [6, w195, w310, w805, w850, w878, w939] (BT.nd BT.lf [6, w195, w344, w409, w551, w696, w878, w939] BT.lf))) [6, w195, w352, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w353, w409, w551, w696, w878, w939] BT.lf) [6, w195, w361, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w195, w362, w409, w551, w696, w878, w939] BT.lf)) [6, w195, w409, w492, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w409, w499, w551, w696, w878, w939] BT.lf) [6, w195, w409, w509, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w409, w551, w608, w696, w878, w939] BT.lf) [6, w195, w409, w551, w619, w696, w878, w939] (BT.nd BT.lf [6, w195, w409, w551, w626, w696, w878, w939] BT.lf)) [6, w195, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w409, w551, w636, w696, w896, w939] BT.lf) [6, w195, w409, w551, w696, w758, w878, w939] (BT.nd BT.lf [6, w195, w409, w551, w696, w765, w878, w939] BT.lf))) [6, w195, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w409, w551, w696, w775, w896, w939] BT.lf) [6, w195, w409, w551, w696, w863, w878, w939] (BT.nd BT.lf [6, w195, w409, w551, w738, w775, w878, w939] BT.lf)) [6, w195, w409, w551, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w409, w595, w636, w696, w878, w939] BT.lf) [6, w195, w409, w636, w663, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLLLR : BT :=
  BT.nd certTreeLRLLLLRL [6, w195, w409, w527, w636, w696, w878, w939] certTreeLRLLLLRR

noncomputable def certTreeLRLLLL : BT :=
  BT.nd certTreeLRLLLLL [6, w195, w310, w551, w696, w805, w896, w939] certTreeLRLLLLR

noncomputable def certTreeLRLLLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w195, w409, w696, w775, w850, w878, w939] BT.lf) [6, w195, w409, w696, w850, w863, w878, w939] (BT.nd BT.lf [6, w195, w551, w636, w696, w805, w878, w939] BT.lf)) [6, w195, w551, w696, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w195, w551, w775, w805, w878, w939] BT.lf) [6, w196, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w197, w310, w409, w551, w696, w878, w939] BT.lf))) [6, w198, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w199, w310, w409, w551, w696, w878, w939] BT.lf) [6, w200, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w201, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w202, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w203, w310, w409, w551, w696, w878, w939] BT.lf) [6, w204, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w205, w310, w409, w551, w696, w878, w939] BT.lf) [6, w205, w310, w409, w696, w850, w878, w939] (BT.nd BT.lf [6, w205, w310, w551, w696, w805, w878, w939] BT.lf)) [6, w205, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w205, w409, w551, w696, w775, w878, w939] BT.lf) [6, w206, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w207, w310, w409, w551, w696, w878, w939] BT.lf))) [6, w208, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w209, w299, w409, w551, w696, w878, w939] BT.lf) [6, w209, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w209, w310, w409, w696, w850, w878, w939] BT.lf)) [6, w209, w310, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w209, w409, w551, w636, w696, w878, w939] BT.lf) [6, w209, w409, w551, w696, w775, w878, w939] BT.lf)))

noncomputable def certTreeLRLLLRL : BT :=
  BT.nd certTreeLRLLLRLL [6, w205, w310, w398, w551, w696, w878, w939] certTreeLRLLLRLR

noncomputable def certTreeLRLLLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w211, w310, w409, w551, w696, w878, w939] BT.lf) [6, w212, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w212, w310, w409, w551, w696, w878, w973] BT.lf)) [6, w213, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w213, w310, w409, w696, w850, w878, w939] BT.lf) [6, w213, w310, w551, w696, w805, w878, w939] (BT.nd BT.lf [6, w213, w409, w551, w636, w696, w878, w939] BT.lf))) [6, w213, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w214, w310, w409, w551, w696, w878, w939] BT.lf) [6, w214, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [6, w215, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w216, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w216, w310, w409, w551, w696, w878, w978] BT.lf) [6, w217, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w217, w310, w551, w696, w805, w878, w939] BT.lf) [6, w217, w310, w551, w805, w878, w939, w979] (BT.nd BT.lf [6, w217, w409, w551, w636, w696, w878, w939] BT.lf)) [6, w217, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [6, w218, w310, w409, w551, w696, w878, w939] BT.lf) [6, w218, w409, w551, w696, w775, w878, w939] BT.lf)) [6, w219, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w219, w310, w551, w696, w805, w878, w939] BT.lf) [6, w220, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w220, w310, w409, w696, w850, w878, w939] BT.lf)) [6, w221, w305, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w221, w310, w404, w551, w696, w878, w939] BT.lf) [6, w221, w310, w409, w546, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLLRR : BT :=
  BT.nd certTreeLRLLLRRL [6, w217, w310, w409, w696, w850, w878, w939] certTreeLRLLLRRR

noncomputable def certTreeLRLLLR : BT :=
  BT.nd certTreeLRLLLRL [6, w210, w310, w409, w551, w696, w878, w939] certTreeLRLLLRR

noncomputable def certTreeLRLLL : BT :=
  BT.nd certTreeLRLLLL [6, w195, w409, w636, w696, w850, w878, w939] certTreeLRLLLR

noncomputable def certTreeLRLLRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w221, w310, w409, w551, w696, w878, w939] BT.lf) [6, w221, w310, w409, w551, w696, w896, w939] (BT.nd BT.lf [6, w221, w310, w409, w696, w850, w878, w939] BT.lf)) [6, w221, w310, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w221, w409, w551, w636, w696, w878, w939] BT.lf) [6, w221, w409, w551, w696, w775, w878, w939] (BT.nd BT.lf [6, w222, w310, w409, w551, w696, w878, w939] BT.lf))) [6, w223, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w224, w310, w409, w551, w696, w878, w939] BT.lf) [6, w225, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w226, w310, w805, w850, w878, w939] BT.lf)) [6, w226, w226, w551, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w257, w310, w551, w797, w878, w939] BT.lf) [6, w226, w257, w310, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRLLRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w257, w551, w775, w805, w878, w939] BT.lf) [6, w226, w258, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w259, w310, w551, w696, w878, w939] BT.lf)) [6, w226, w260, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w261, w409, w551, w696, w878, w939] BT.lf) [6, w226, w262, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w263, w409, w551, w696, w878, w939] BT.lf))) [6, w226, w263, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w263, w551, w696, w805, w878, w939] BT.lf) [6, w226, w267, w310, w805, w850, w878, w939] (BT.nd BT.lf [6, w226, w267, w551, w775, w805, w878, w939] BT.lf)) [6, w226, w268, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w269, w310, w409, w696, w878, w939] BT.lf) [6, w226, w272, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLRLL : BT :=
  BT.nd certTreeLRLLRLLL [6, w226, w257, w428, w551, w696, w878, w939] certTreeLRLLRLLR

noncomputable def certTreeLRLLRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w275, w551, w775, w805, w878, w939] BT.lf) [6, w226, w276, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w278, w310, w805, w850, w878, w939] BT.lf)) [6, w226, w278, w551, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w279, w409, w551, w696, w878, w939] BT.lf) [6, w226, w279, w551, w696, w805, w878, w939] (BT.nd BT.lf [6, w226, w280, w310, w805, w850, w878, w939] BT.lf))) [6, w226, w282, w310, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w282, w551, w775, w805, w878, w939] BT.lf) [6, w226, w283, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w284, w409, w551, w696, w878, w939] BT.lf)) [6, w226, w285, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w286, w409, w551, w696, w878, w939] BT.lf) [6, w226, w286, w409, w551, w696, w896, w939] BT.lf)))

noncomputable def certTreeLRLLRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w287, w409, w551, w696, w878, w939] BT.lf) [6, w226, w287, w409, w696, w850, w878, w939] (BT.nd BT.lf [6, w226, w287, w551, w696, w805, w878, w939] BT.lf)) [6, w226, w289, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w291, w409, w551, w696, w878, w939] BT.lf) [6, w226, w293, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w294, w310, w805, w850, w878, w939] BT.lf))) [6, w226, w294, w398, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w294, w409, w551, w696, w878, w960] BT.lf) [6, w226, w294, w409, w551, w750, w878, w939] (BT.nd BT.lf [6, w226, w294, w409, w600, w696, w878, w939] BT.lf)) [6, w226, w294, w551, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w295, w409, w551, w696, w878, w939] BT.lf) [6, w226, w296, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLRLR : BT :=
  BT.nd certTreeLRLLRLRL [6, w226, w287, w409, w533, w696, w878, w939] certTreeLRLLRLRR

noncomputable def certTreeLRLLRL : BT :=
  BT.nd certTreeLRLLRLL [6, w226, w275, w310, w805, w850, w878, w939] certTreeLRLLRLR

noncomputable def certTreeLRLLRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w299, w409, w551, w696, w878, w939] BT.lf) [6, w226, w299, w409, w696, w850, w878, w939] (BT.nd BT.lf [6, w226, w299, w551, w696, w805, w878, w939] BT.lf)) [6, w226, w300, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w302, w409, w551, w696, w878, w939] BT.lf) [6, w226, w304, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w304, w551, w696, w805, w878, w939] BT.lf))) [6, w226, w305, w404, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w305, w409, w546, w696, w878, w939] BT.lf) [6, w226, w305, w409, w551, w691, w878, w939] (BT.nd BT.lf [6, w226, w305, w409, w551, w696, w878, w939] BT.lf)) [6, w226, w305, w409, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w305, w551, w696, w805, w878, w939] BT.lf) [6, w226, w306, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w308, w409, w551, w696, w878, w939] BT.lf) [6, w226, w309, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w310, w805, w850, w878, w939] BT.lf)) [6, w226, w310, w371, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w375, w805, w850, w878, w939] BT.lf) [6, w226, w310, w376, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w377, w409, w696, w878, w939] BT.lf))) [6, w226, w310, w382, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w385, w805, w850, w878, w939] BT.lf) [6, w226, w310, w387, w551, w797, w878, w939] (BT.nd BT.lf [6, w226, w310, w387, w805, w850, w878, w939] BT.lf)) [6, w226, w310, w388, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w393, w551, w750, w878, w939] BT.lf) [6, w226, w310, w393, w600, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLLRRL : BT :=
  BT.nd certTreeLRLLRRLL [6, w226, w307, w409, w551, w696, w878, w939] certTreeLRLLRRLR

noncomputable def certTreeLRLLRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w394, w551, w696, w878, w939] BT.lf) [6, w226, w310, w395, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w397, w551, w696, w878, w939] BT.lf)) [6, w226, w310, w398, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w398, w551, w799, w878, w939] BT.lf) [6, w226, w310, w398, w661, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w398, w696, w850, w878, w939] BT.lf))) [6, w226, w310, w399, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w401, w551, w696, w878, w939] BT.lf) [6, w226, w310, w403, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w404, w546, w696, w878, w939] BT.lf)) [6, w226, w310, w404, w551, w691, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w404, w551, w696, w878, w939] BT.lf) [6, w226, w310, w404, w551, w696, w914, w939] BT.lf)))

noncomputable def certTreeLRLLRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w405, w551, w696, w878, w939] BT.lf) [6, w226, w310, w406, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w407, w551, w696, w878, w939] BT.lf)) [6, w226, w310, w408, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w527, w717, w878, w939] BT.lf) [6, w226, w310, w409, w528, w551, w696, w939] BT.lf)) [6, w226, w310, w409, w529, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w530, w696, w878, w939] BT.lf) [6, w226, w310, w409, w531, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w532, w696, w878, w939] BT.lf)) [6, w226, w310, w409, w532, w696, w896, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w533, w696, w878, w939] BT.lf) [6, w226, w310, w409, w533, w696, w939, w985] BT.lf)))

noncomputable def certTreeLRLLRRR : BT :=
  BT.nd certTreeLRLLRRRL [6, w226, w310, w404, w696, w850, w878, w939] certTreeLRLLRRRR

noncomputable def certTreeLRLLRR : BT :=
  BT.nd certTreeLRLLRRL [6, w226, w310, w393, w805, w850, w878, w939] certTreeLRLLRRR

noncomputable def certTreeLRLLR : BT :=
  BT.nd certTreeLRLLRL [6, w226, w298, w409, w551, w696, w878, w939] certTreeLRLLRR

noncomputable def certTreeLRLL : BT :=
  BT.nd certTreeLRLLL [6, w221, w310, w409, w551, w691, w878, w939] certTreeLRLLR

noncomputable def certTreeLRLRLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w535, w696, w878, w939] BT.lf) [6, w226, w310, w409, w537, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w539, w696, w878, w939] BT.lf)) [6, w226, w310, w409, w540, w836, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w541, w696, w878, w939] BT.lf) [6, w226, w310, w409, w546, w691, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w546, w696, w878, w939] BT.lf))) [6, w226, w310, w409, w546, w696, w878, w973] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w547, w696, w878, w939] BT.lf) [6, w226, w310, w409, w548, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w549, w696, w878, w939] BT.lf)) [6, w226, w310, w409, w550, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w680, w878, w939] BT.lf) [6, w226, w310, w409, w551, w686, w878, w939] BT.lf)))

noncomputable def certTreeLRLRLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w691, w878, w978] BT.lf) [6, w226, w310, w409, w551, w691, w930, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w692, w878, w939] BT.lf)) [6, w226, w310, w409, w551, w693, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w694, w878, w939] BT.lf) [6, w226, w310, w409, w551, w695, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w814, w878] BT.lf))) [6, w226, w310, w409, w551, w696, w855, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w864, w939] BT.lf) [6, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w878, w948] BT.lf)) [6, w226, w310, w409, w551, w696, w878, w950] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w878, w954] BT.lf) [6, w226, w310, w409, w551, w696, w878, w956] BT.lf)))

noncomputable def certTreeLRLRLLL : BT :=
  BT.nd certTreeLRLRLLLL [6, w226, w310, w409, w551, w691, w878, w939] certTreeLRLRLLLR

noncomputable def certTreeLRLRLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w878, w963] BT.lf) [6, w226, w310, w409, w551, w696, w878, w965] (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w878, w971] BT.lf)) [6, w226, w310, w409, w551, w696, w878, w973] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w878, w978] BT.lf) [6, w226, w310, w409, w551, w696, w878, w983] (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w881, w939] BT.lf))) [6, w226, w310, w409, w551, w696, w886, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w888, w939] BT.lf) [6, w226, w310, w409, w551, w696, w890, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w892, w939] BT.lf)) [6, w226, w310, w409, w551, w696, w896, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w898, w939] BT.lf) [6, w226, w310, w409, w551, w696, w901, w939] BT.lf)))

noncomputable def certTreeLRLRLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w910, w939] BT.lf) [6, w226, w310, w409, w551, w696, w914, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w916, w939] BT.lf)) [6, w226, w310, w409, w551, w696, w919, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w930, w939] BT.lf) [6, w226, w310, w409, w551, w696, w932, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w696, w935, w939] BT.lf))) [6, w226, w310, w409, w551, w697, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w698, w878, w939] BT.lf) [6, w226, w310, w409, w551, w700, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w708, w878, w939] BT.lf)) [6, w226, w310, w409, w551, w709, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w710, w878, w939] BT.lf) [6, w226, w310, w409, w551, w712, w878, w939] BT.lf)))

noncomputable def certTreeLRLRLLR : BT :=
  BT.nd certTreeLRLRLLRL [6, w226, w310, w409, w551, w696, w908, w939] certTreeLRLRLLRR

noncomputable def certTreeLRLRLL : BT :=
  BT.nd certTreeLRLRLLL [6, w226, w310, w409, w551, w696, w878, w958] certTreeLRLRLLR

noncomputable def certTreeLRLRLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w715, w878, w939] BT.lf) [6, w226, w310, w409, w551, w716, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w717, w878, w939] BT.lf)) [6, w226, w310, w409, w551, w747, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w748, w878, w939] BT.lf) [6, w226, w310, w409, w551, w749, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w750, w878, w939] BT.lf))) [6, w226, w310, w409, w551, w753, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w779, w878, w939] BT.lf) [6, w226, w310, w409, w551, w780, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w781, w878, w939] BT.lf)) [6, w226, w310, w409, w551, w782, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w789, w878, w939] BT.lf) [6, w226, w310, w409, w551, w797, w878, w939] BT.lf)))

noncomputable def certTreeLRLRLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w799, w878, w939] BT.lf) [6, w226, w310, w409, w551, w800, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w805, w878, w978] BT.lf)) [6, w226, w310, w409, w551, w806, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w835, w878, w939] BT.lf) [6, w226, w310, w409, w551, w836, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w836, w878, w973] BT.lf))) [6, w226, w310, w409, w551, w836, w939, w985] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w551, w838, w878, w939] BT.lf) [6, w226, w310, w409, w551, w839, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w551, w850, w930, w939] BT.lf)) [6, w226, w310, w409, w552, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w553, w696, w878, w939] BT.lf) [6, w226, w310, w409, w555, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLRLRL : BT :=
  BT.nd certTreeLRLRLRLL [6, w226, w310, w409, w551, w797, w914, w939] certTreeLRLRLRLR

noncomputable def certTreeLRLRLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w557, w696, w878, w939] BT.lf) [6, w226, w310, w409, w558, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w562, w696, w878, w939] BT.lf)) [6, w226, w310, w409, w564, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w566, w696, w878, w939] BT.lf) [6, w226, w310, w409, w568, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w569, w696, w878, w939] BT.lf))) [6, w226, w310, w409, w570, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w572, w696, w878, w939] BT.lf) [6, w226, w310, w409, w573, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w582, w696, w878, w939] BT.lf)) [6, w226, w310, w409, w583, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w584, w696, w878, w939] BT.lf) [6, w226, w310, w409, w597, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLRLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w599, w696, w878, w939] BT.lf) [6, w226, w310, w409, w600, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w600, w750, w878, w939] BT.lf)) [6, w226, w310, w409, w612, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w613, w696, w878, w939] BT.lf) [6, w226, w310, w409, w614, w696, w878, w939] BT.lf)) [6, w226, w310, w409, w615, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w636, w836, w878, w939] BT.lf) [6, w226, w310, w409, w639, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w647, w696, w878, w939] BT.lf)) [6, w226, w310, w409, w648, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w649, w696, w878, w939] BT.lf) [6, w226, w310, w409, w650, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLRLRR : BT :=
  BT.nd certTreeLRLRLRRL [6, w226, w310, w409, w598, w696, w878, w939] certTreeLRLRLRRR

noncomputable def certTreeLRLRLR : BT :=
  BT.nd certTreeLRLRLRL [6, w226, w310, w409, w556, w696, w878, w939] certTreeLRLRLRR

noncomputable def certTreeLRLRL : BT :=
  BT.nd certTreeLRLRLL [6, w226, w310, w409, w551, w713, w878, w939] certTreeLRLRLR

noncomputable def certTreeLRLRRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w660, w696, w878, w939] BT.lf) [6, w226, w310, w409, w660, w696, w914, w939] (BT.nd BT.lf [6, w226, w310, w409, w660, w797, w878, w939] BT.lf)) [6, w226, w310, w409, w661, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w662, w696, w878, w939] BT.lf) [6, w226, w310, w409, w663, w696, w878, w973] (BT.nd BT.lf [6, w226, w310, w409, w663, w836, w878, w939] BT.lf))) [6, w226, w310, w409, w667, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w673, w696, w878, w939] BT.lf) [6, w226, w310, w409, w685, w831, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w685, w850, w878, w939] BT.lf)) [6, w226, w310, w409, w685, w850, w930, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w687, w850, w878, w939] BT.lf) [6, w226, w310, w409, w688, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRLRRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w690, w850, w878, w939] BT.lf) [6, w226, w310, w409, w691, w848, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w691, w850, w878, w939] BT.lf)) [6, w226, w310, w409, w696, w829, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w696, w830, w878, w939] BT.lf) [6, w226, w310, w409, w696, w831, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w696, w831, w878, w978] BT.lf))) [6, w226, w310, w409, w696, w832, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w696, w833, w878, w939] BT.lf) [6, w226, w310, w409, w696, w834, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w696, w838, w878, w939] BT.lf)) [6, w226, w310, w409, w696, w842, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w696, w842, w930, w939] BT.lf) [6, w226, w310, w409, w696, w843, w878, w939] BT.lf)))

noncomputable def certTreeLRLRRLL : BT :=
  BT.nd certTreeLRLRRLLL [6, w226, w310, w409, w689, w850, w878, w939] certTreeLRLRRLLR

noncomputable def certTreeLRLRRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w696, w845, w878, w939] BT.lf) [6, w226, w310, w409, w696, w847, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w696, w848, w878, w939] BT.lf)) [6, w226, w310, w409, w696, w849, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w696, w850, w855, w939] BT.lf) [6, w226, w310, w409, w696, w850, w864, w939] (BT.nd BT.lf [6, w226, w310, w409, w696, w850, w878, w939] BT.lf))) [6, w226, w310, w409, w696, w850, w878, w973] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w696, w850, w878, w978] BT.lf) [6, w226, w310, w409, w696, w850, w878, w983] (BT.nd BT.lf [6, w226, w310, w409, w696, w850, w896, w939] BT.lf)) [6, w226, w310, w409, w696, w850, w914, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w696, w850, w930, w939] BT.lf) [6, w226, w310, w409, w696, w854, w878, w939] BT.lf)))

noncomputable def certTreeLRLRRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w696, w869, w878, w939] BT.lf) [6, w226, w310, w409, w699, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w703, w850, w878, w939] BT.lf)) [6, w226, w310, w409, w711, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w714, w850, w878, w939] BT.lf) [6, w226, w310, w409, w717, w850, w878, w939] BT.lf)) [6, w226, w310, w409, w729, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w730, w850, w878, w939] BT.lf) [6, w226, w310, w409, w731, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w738, w850, w878, w939] BT.lf)) [6, w226, w310, w409, w745, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w750, w850, w878, w939] BT.lf) [6, w226, w310, w409, w750, w854, w878, w939] BT.lf)))

noncomputable def certTreeLRLRRLR : BT :=
  BT.nd certTreeLRLRRLRL [6, w226, w310, w409, w696, w868, w878, w939] certTreeLRLRRLRR

noncomputable def certTreeLRLRRL : BT :=
  BT.nd certTreeLRLRRLL [6, w226, w310, w409, w696, w844, w878, w939] certTreeLRLRRLR

noncomputable def certTreeLRLRRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w781, w850, w878, w939] BT.lf) [6, w226, w310, w409, w790, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w791, w850, w878, w939] BT.lf)) [6, w226, w310, w409, w793, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w797, w850, w878, w939] BT.lf) [6, w226, w310, w409, w797, w869, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w805, w831, w878, w939] BT.lf))) [6, w226, w310, w409, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w823, w850, w878, w939] BT.lf) [6, w226, w310, w409, w836, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w409, w838, w878, w897, w939] BT.lf)) [6, w226, w310, w409, w838, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w850, w878, w928, w939] BT.lf) [6, w226, w310, w409, w850, w878, w929, w939] BT.lf)))

noncomputable def certTreeLRLRRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w850, w878, w931, w939] BT.lf) [6, w226, w310, w409, w850, w878, w933, w939] (BT.nd BT.lf [6, w226, w310, w409, w850, w878, w936, w939] BT.lf)) [6, w226, w310, w409, w850, w930, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w409, w850, w931, w939, w985] BT.lf) [6, w226, w310, w410, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w411, w551, w696, w878, w939] BT.lf))) [6, w226, w310, w412, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w413, w551, w696, w878, w939] BT.lf) [6, w226, w310, w415, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w419, w551, w696, w878, w939] BT.lf)) [6, w226, w310, w421, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w423, w551, w696, w878, w939] BT.lf) [6, w226, w310, w425, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLRRRL : BT :=
  BT.nd certTreeLRLRRRLL [6, w226, w310, w409, w850, w878, w930, w939] certTreeLRLRRRLR

noncomputable def certTreeLRLRRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w427, w551, w696, w878, w939] BT.lf) [6, w226, w310, w441, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w442, w551, w696, w878, w939] BT.lf)) [6, w226, w310, w443, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w444, w527, w696, w878, w939] BT.lf) [6, w226, w310, w444, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w444, w551, w717, w878, w939] BT.lf))) [6, w226, w310, w444, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w456, w551, w696, w878, w939] BT.lf) [6, w226, w310, w457, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w458, w551, w696, w878, w939] BT.lf)) [6, w226, w310, w458, w584, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w458, w696, w850, w878, w939] BT.lf) [6, w226, w310, w461, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRLRRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w486, w805, w850, w878, w939] BT.lf) [6, w226, w310, w493, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w494, w551, w696, w878, w939] BT.lf)) [6, w226, w310, w500, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w501, w551, w696, w878, w939] BT.lf) [6, w226, w310, w502, w551, w696, w878, w939] BT.lf)) [6, w226, w310, w502, w614, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w502, w696, w850, w878, w939] BT.lf) [6, w226, w310, w513, w805, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w517, w551, w696, w878, w939] BT.lf)) [6, w226, w310, w522, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w525, w805, w850, w878, w939] BT.lf) [6, w226, w310, w527, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRLRRRR : BT :=
  BT.nd certTreeLRLRRRRL [6, w226, w310, w461, w696, w850, w878, w939] certTreeLRLRRRRR

noncomputable def certTreeLRLRRR : BT :=
  BT.nd certTreeLRLRRRL [6, w226, w310, w426, w551, w696, w878, w939] certTreeLRLRRRR

noncomputable def certTreeLRLRR : BT :=
  BT.nd certTreeLRLRRL [6, w226, w310, w409, w762, w850, w878, w939] certTreeLRLRRR

noncomputable def certTreeLRLR : BT :=
  BT.nd certTreeLRLRL [6, w226, w310, w409, w655, w696, w878, w939] certTreeLRLRR

noncomputable def certTreeLRL : BT :=
  BT.nd certTreeLRLL [6, w226, w310, w409, w533, w838, w878, w939] certTreeLRLR

noncomputable def certTreeLRRLLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w533, w696, w805, w878, w939] BT.lf) [6, w226, w310, w540, w805, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w546, w696, w805, w878, w939] BT.lf)) [6, w226, w310, w551, w643, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w644, w696, w878, w939] BT.lf) [6, w226, w310, w551, w645, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w646, w696, w878, w939] BT.lf))) [6, w226, w310, w551, w652, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w653, w696, w878, w939] BT.lf) [6, w226, w310, w551, w653, w696, w878, w973] (BT.nd BT.lf [6, w226, w310, w551, w653, w696, w939, w985] BT.lf)) [6, w226, w310, w551, w653, w836, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w654, w696, w878, w939] BT.lf) [6, w226, w310, w551, w657, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRLLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w663, w797, w878, w939] BT.lf) [6, w226, w310, w551, w665, w696, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w672, w696, w878, w939] BT.lf)) [6, w226, w310, w551, w679, w793, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w679, w805, w878, w939] BT.lf) [6, w226, w310, w551, w679, w805, w878, w978] (BT.nd BT.lf [6, w226, w310, w551, w681, w805, w878, w939] BT.lf))) [6, w226, w310, w551, w682, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w683, w805, w878, w939] BT.lf) [6, w226, w310, w551, w684, w805, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w691, w803, w878, w939] BT.lf)) [6, w226, w310, w551, w691, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w696, w784, w878, w939] BT.lf) [6, w226, w310, w551, w696, w785, w878, w939] BT.lf)))

noncomputable def certTreeLRRLLLL : BT :=
  BT.nd certTreeLRRLLLLL [6, w226, w310, w551, w663, w696, w914, w939] certTreeLRRLLLLR

noncomputable def certTreeLRRLLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w696, w786, w878, w939] BT.lf) [6, w226, w310, w551, w696, w787, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w696, w788, w878, w939] BT.lf)) [6, w226, w310, w551, w696, w792, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w696, w793, w878, w939] BT.lf) [6, w226, w310, w551, w696, w793, w930, w939] (BT.nd BT.lf [6, w226, w310, w551, w696, w794, w878, w939] BT.lf))) [6, w226, w310, w551, w696, w795, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w696, w796, w878, w939] BT.lf) [6, w226, w310, w551, w696, w799, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w696, w802, w878, w939] BT.lf)) [6, w226, w310, w551, w696, w803, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w696, w804, w878, w939] BT.lf) [6, w226, w310, w551, w696, w805, w814, w878] BT.lf)))

noncomputable def certTreeLRRLLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w696, w805, w878, w939] BT.lf) [6, w226, w310, w551, w696, w805, w878, w973] (BT.nd BT.lf [6, w226, w310, w551, w696, w805, w878, w978] BT.lf)) [6, w226, w310, w551, w696, w805, w896, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w696, w805, w914, w939] BT.lf) [6, w226, w310, w551, w696, w805, w930, w939] (BT.nd BT.lf [6, w226, w310, w551, w696, w805, w935, w939] BT.lf))) [6, w226, w310, w551, w696, w810, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w696, w865, w878, w939] BT.lf) [6, w226, w310, w551, w696, w866, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w701, w805, w878, w939] BT.lf)) [6, w226, w310, w551, w705, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w711, w805, w878, w939] BT.lf) [6, w226, w310, w551, w717, w805, w878, w939] BT.lf)))

noncomputable def certTreeLRRLLLR : BT :=
  BT.nd certTreeLRRLLLRL [6, w226, w310, w551, w696, w805, w864, w939] certTreeLRRLLLRR

noncomputable def certTreeLRRLLL : BT :=
  BT.nd certTreeLRRLLLL [6, w226, w310, w551, w696, w785, w878, w978] certTreeLRRLLLR

noncomputable def certTreeLRRLLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w738, w805, w878, w939] BT.lf) [6, w226, w310, w551, w750, w805, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w754, w805, w878, w939] BT.lf)) [6, w226, w310, w551, w755, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w758, w805, w878, w939] BT.lf) [6, w226, w310, w551, w762, w805, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w770, w805, w878, w939] BT.lf))) [6, w226, w310, w551, w775, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w781, w805, w878, w939] BT.lf) [6, w226, w310, w551, w793, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w797, w805, w878, w939] BT.lf)) [6, w226, w310, w551, w799, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w799, w878, w939, w961] BT.lf) [6, w226, w310, w551, w805, w828, w878, w939] BT.lf)))

noncomputable def certTreeLRRLLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w805, w836, w878, w939] BT.lf) [6, w226, w310, w551, w805, w846, w878, w939] (BT.nd BT.lf [6, w226, w310, w551, w805, w850, w878, w939] BT.lf)) [6, w226, w310, w551, w805, w863, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w805, w877, w878, w939] BT.lf) [6, w226, w310, w551, w805, w878, w929, w939] (BT.nd BT.lf [6, w226, w310, w551, w805, w878, w939, w978] BT.lf))) [6, w226, w310, w551, w805, w878, w939, w979] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w805, w878, w939, w981] BT.lf) [6, w226, w310, w551, w805, w878, w939, w984] (BT.nd BT.lf [6, w226, w310, w551, w805, w878, w978] BT.lf)) [6, w226, w310, w551, w805, w878, w979, w985] (BT.nd (BT.nd BT.lf [6, w226, w310, w551, w836, w866, w878, w939] BT.lf) [6, w226, w310, w584, w696, w805, w878, w939] BT.lf)))

noncomputable def certTreeLRRLLRL : BT :=
  BT.nd certTreeLRRLLRLL [6, w226, w310, w551, w805, w831, w878, w939] certTreeLRRLLRLR

noncomputable def certTreeLRRLLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w600, w696, w805, w878, w939] BT.lf) [6, w226, w310, w614, w696, w805, w878, w939] (BT.nd BT.lf [6, w226, w310, w615, w696, w805, w878, w939] BT.lf)) [6, w226, w310, w636, w653, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w636, w805, w850, w878, w939] BT.lf) [6, w226, w310, w645, w696, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w649, w696, w805, w878, w939] BT.lf))) [6, w226, w310, w653, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w660, w696, w805, w878, w939] BT.lf) [6, w226, w310, w663, w805, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w679, w805, w831, w878, w939] BT.lf)) [6, w226, w310, w679, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w685, w793, w850, w878, w939] BT.lf) [6, w226, w310, w685, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRRLLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w696, w785, w850, w878, w939] BT.lf) [6, w226, w310, w696, w793, w842, w878, w939] (BT.nd BT.lf [6, w226, w310, w696, w793, w850, w878, w939] BT.lf)) [6, w226, w310, w696, w805, w831, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w696, w805, w842, w878, w939] BT.lf) [6, w226, w310, w696, w805, w850, w878, w939] BT.lf)) [6, w226, w310, w696, w805, w868, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w696, w850, w865, w878, w939] BT.lf) [6, w226, w310, w745, w805, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w775, w805, w850, w878, w939] BT.lf)) [6, w226, w310, w781, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w783, w805, w850, w878, w939] BT.lf) [6, w226, w310, w791, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRRLLRR : BT :=
  BT.nd certTreeLRRLLRRL [6, w226, w310, w696, w785, w831, w878, w939] certTreeLRRLLRRR

noncomputable def certTreeLRRLLR : BT :=
  BT.nd certTreeLRRLLRL [6, w226, w310, w596, w805, w850, w878, w939] certTreeLRRLLRR

noncomputable def certTreeLRRLL : BT :=
  BT.nd certTreeLRRLLL [6, w226, w310, w551, w717, w810, w878, w939] certTreeLRRLLR

noncomputable def certTreeLRRLRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w805, w805, w850, w878, w939] BT.lf) [6, w226, w310, w805, w823, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w805, w827, w850, w878, w939] BT.lf)) [6, w226, w310, w805, w828, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w805, w831, w878, w939] BT.lf) [6, w226, w310, w805, w841, w850, w878, w939] (BT.nd BT.lf [6, w226, w310, w805, w850, w850, w878, w939] BT.lf))) [6, w226, w310, w805, w850, w853, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w805, w850, w863, w878, w939] BT.lf) [6, w226, w310, w805, w850, w871, w878, w939] (BT.nd BT.lf [6, w226, w310, w805, w850, w872, w878, w939] BT.lf)) [6, w226, w310, w805, w850, w878, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w805, w850, w878, w897, w939] BT.lf) [6, w226, w310, w805, w850, w878, w906, w939] BT.lf)))

noncomputable def certTreeLRRLRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w805, w850, w878, w924, w939] BT.lf) [6, w226, w310, w805, w850, w878, w931, w939] (BT.nd BT.lf [6, w226, w310, w805, w850, w878, w936, w939] BT.lf)) [6, w226, w310, w805, w850, w878, w938, w939] (BT.nd (BT.nd BT.lf [6, w226, w310, w805, w850, w878, w939] BT.lf) [6, w226, w310, w805, w850, w878, w939, w939] (BT.nd BT.lf [6, w226, w310, w805, w850, w878, w939, w953] BT.lf))) [6, w226, w310, w805, w850, w878, w939, w961] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w310, w805, w850, w878, w939, w968] BT.lf) [6, w226, w310, w805, w850, w878, w939, w974] (BT.nd BT.lf [6, w226, w310, w805, w850, w878, w939, w979] BT.lf)) [6, w226, w310, w805, w850, w878, w939, w982] (BT.nd (BT.nd BT.lf [6, w226, w310, w805, w850, w878, w939, w984] BT.lf) [6, w226, w310, w805, w850, w878, w939, w985] BT.lf)))

noncomputable def certTreeLRRLRLL : BT :=
  BT.nd certTreeLRRLRLLL [6, w226, w310, w805, w850, w878, w915, w939] certTreeLRRLRLLR

noncomputable def certTreeLRRLRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w312, w409, w551, w696, w878, w939] BT.lf) [6, w226, w313, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w314, w409, w551, w696, w878, w939] BT.lf)) [6, w226, w316, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w317, w409, w551, w696, w878, w939] BT.lf) [6, w226, w318, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w319, w409, w551, w696, w878, w939] BT.lf))) [6, w226, w321, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w323, w409, w551, w696, w878, w939] BT.lf) [6, w226, w325, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w326, w409, w551, w696, w878, w939] BT.lf)) [6, w226, w327, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w329, w409, w551, w696, w878, w939] BT.lf) [6, w226, w330, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRLRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w342, w409, w551, w696, w878, w939] BT.lf) [6, w226, w343, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w344, w409, w551, w696, w878, w939] BT.lf)) [6, w226, w350, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w351, w409, w551, w696, w878, w939] BT.lf) [6, w226, w352, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w353, w409, w527, w696, w878, w939] BT.lf))) [6, w226, w353, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w353, w409, w551, w717, w878, w939] BT.lf) [6, w226, w353, w409, w696, w850, w878, w939] (BT.nd BT.lf [6, w226, w353, w444, w551, w696, w878, w939] BT.lf)) [6, w226, w353, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w360, w409, w551, w696, w878, w939] BT.lf) [6, w226, w361, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRLRLR : BT :=
  BT.nd certTreeLRRLRLRL [6, w226, w331, w409, w551, w696, w878, w939] certTreeLRRLRLRR

noncomputable def certTreeLRRLRL : BT :=
  BT.nd certTreeLRRLRLL [6, w226, w311, w409, w551, w696, w878, w939] certTreeLRRLRLR

noncomputable def certTreeLRRLRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w362, w409, w584, w696, w878, w939] BT.lf) [6, w226, w362, w409, w696, w850, w878, w939] (BT.nd BT.lf [6, w226, w362, w458, w551, w696, w878, w939] BT.lf)) [6, w226, w362, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w364, w409, w551, w696, w878, w939] BT.lf) [6, w226, w364, w409, w696, w850, w878, w939] (BT.nd BT.lf [6, w226, w371, w551, w775, w805, w878, w939] BT.lf))) [6, w226, w375, w551, w775, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w382, w551, w775, w805, w878, w939] BT.lf) [6, w226, w384, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w226, w387, w551, w775, w805, w878, w939] BT.lf)) [6, w226, w393, w551, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w393, w636, w663, w696, w878, w939] BT.lf) [6, w226, w398, w509, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRLRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w398, w551, w636, w696, w878, w939] BT.lf) [6, w226, w398, w551, w696, w775, w878, w939] (BT.nd BT.lf [6, w226, w401, w551, w636, w696, w878, w939] BT.lf)) [6, w226, w403, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w404, w551, w636, w696, w878, w939] BT.lf) [6, w226, w404, w551, w696, w775, w878, w939] (BT.nd BT.lf [6, w226, w409, w439, w551, w696, w878, w939] BT.lf))) [6, w226, w409, w454, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w489, w551, w696, w878, w939] BT.lf) [6, w226, w409, w490, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w491, w551, w696, w878, w939] BT.lf)) [6, w226, w409, w492, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w492, w551, w781, w878, w939] BT.lf) [6, w226, w409, w492, w696, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRRLRRL : BT :=
  BT.nd certTreeLRRLRRLL [6, w226, w398, w513, w551, w696, w878, w939] certTreeLRRLRRLR

noncomputable def certTreeLRRLRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w498, w551, w696, w878, w939] BT.lf) [6, w226, w409, w499, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w499, w649, w696, w878, w939] BT.lf)) [6, w226, w409, w499, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w503, w551, w696, w878, w939] BT.lf) [6, w226, w409, w503, w696, w850, w878, w939] (BT.nd BT.lf [6, w226, w409, w505, w551, w696, w878, w939] BT.lf))) [6, w226, w409, w509, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w509, w551, w696, w914, w939] BT.lf) [6, w226, w409, w509, w551, w797, w878, w939] (BT.nd BT.lf [6, w226, w409, w509, w660, w696, w878, w939] BT.lf)) [6, w226, w409, w509, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w511, w551, w696, w878, w939] BT.lf) [6, w226, w409, w512, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRLRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w513, w600, w696, w878, w939] BT.lf) [6, w226, w409, w514, w551, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w516, w551, w696, w878, w939] BT.lf)) [6, w226, w409, w527, w626, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w527, w636, w696, w878, w939] BT.lf) [6, w226, w409, w527, w636, w696, w878, w973] BT.lf)) [6, w226, w409, w527, w636, w696, w939, w985] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w527, w636, w836, w878, w939] BT.lf) [6, w226, w409, w527, w696, w863, w878, w939] (BT.nd BT.lf [6, w226, w409, w533, w620, w696, w878, w939] BT.lf)) [6, w226, w409, w533, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w533, w696, w775, w878, w939] BT.lf) [6, w226, w409, w534, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRLRRR : BT :=
  BT.nd certTreeLRRLRRRL [6, w226, w409, w513, w551, w750, w878, w939] certTreeLRRLRRRR

noncomputable def certTreeLRRLRR : BT :=
  BT.nd certTreeLRRLRRL [6, w226, w409, w497, w551, w696, w878, w939] certTreeLRRLRRR

noncomputable def certTreeLRRLR : BT :=
  BT.nd certTreeLRRLRL [6, w226, w362, w409, w551, w696, w878, w939] certTreeLRRLRR

noncomputable def certTreeLRRL : BT :=
  BT.nd certTreeLRRLL [6, w226, w310, w793, w850, w878, w939] certTreeLRRLR

noncomputable def certTreeLRRRLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w538, w636, w696, w878, w939] BT.lf) [6, w226, w409, w546, w634, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w546, w636, w696, w878, w939] BT.lf)) [6, w226, w409, w546, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w560, w696, w878, w939] BT.lf) [6, w226, w409, w551, w603, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w606, w696, w878, w939] BT.lf))) [6, w226, w409, w551, w607, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w608, w696, w878, w939] BT.lf) [6, w226, w409, w551, w609, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w611, w696, w878, w939] BT.lf)) [6, w226, w409, w551, w617, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w618, w696, w878, w939] BT.lf) [6, w226, w409, w551, w619, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRRLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w619, w836, w878, w939] BT.lf) [6, w226, w409, w551, w620, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w621, w696, w878, w939] BT.lf)) [6, w226, w409, w551, w623, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w624, w696, w878, w939] BT.lf) [6, w226, w409, w551, w626, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w627, w696, w878, w939] BT.lf))) [6, w226, w409, w551, w628, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w629, w696, w878, w939] BT.lf) [6, w226, w409, w551, w631, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w632, w696, w878, w939] BT.lf)) [6, w226, w409, w551, w633, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w634, w696, w878, w939] BT.lf) [6, w226, w409, w551, w635, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRRLLL : BT :=
  BT.nd certTreeLRRRLLLL [6, w226, w409, w551, w619, w696, w878, w973] certTreeLRRRLLLR

noncomputable def certTreeLRRRLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w636, w696, w855, w939] BT.lf) [6, w226, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w636, w696, w878, w973] BT.lf)) [6, w226, w409, w551, w636, w696, w878, w978] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w636, w696, w896, w939] BT.lf) [6, w226, w409, w551, w636, w696, w914, w939] (BT.nd BT.lf [6, w226, w409, w551, w636, w696, w930, w939] BT.lf))) [6, w226, w409, w551, w636, w717, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w636, w750, w878, w939] BT.lf) [6, w226, w409, w551, w636, w781, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w636, w782, w878, w939] BT.lf)) [6, w226, w409, w551, w636, w797, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w636, w836, w878, w939] BT.lf) [6, w226, w409, w551, w638, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRRLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w671, w696, w878, w939] BT.lf) [6, w226, w409, w551, w674, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w675, w696, w878, w939] BT.lf)) [6, w226, w409, w551, w676, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w691, w773, w878, w939] BT.lf) [6, w226, w409, w551, w691, w775, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w696, w702, w878, w939] BT.lf))) [6, w226, w409, w551, w696, w752, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w756, w878, w939] BT.lf) [6, w226, w409, w551, w696, w757, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w696, w758, w878, w939] BT.lf)) [6, w226, w409, w551, w696, w758, w878, w978] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w759, w878, w939] BT.lf) [6, w226, w409, w551, w696, w760, w878, w939] BT.lf)))

noncomputable def certTreeLRRRLLR : BT :=
  BT.nd certTreeLRRRLLRL [6, w226, w409, w551, w640, w696, w878, w939] certTreeLRRRLLRR

noncomputable def certTreeLRRRLL : BT :=
  BT.nd certTreeLRRRLLL [6, w226, w409, w551, w636, w691, w878, w939] certTreeLRRRLLR

noncomputable def certTreeLRRRLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w763, w878, w939] BT.lf) [6, w226, w409, w551, w696, w765, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w696, w765, w930, w939] BT.lf)) [6, w226, w409, w551, w696, w766, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w767, w878, w939] BT.lf) [6, w226, w409, w551, w696, w768, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w696, w769, w878, w939] BT.lf))) [6, w226, w409, w551, w696, w771, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w772, w878, w939] BT.lf) [6, w226, w409, w551, w696, w773, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w696, w774, w878, w939] BT.lf)) [6, w226, w409, w551, w696, w775, w855, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w775, w878, w939] BT.lf) [6, w226, w409, w551, w696, w775, w878, w973] BT.lf)))

noncomputable def certTreeLRRRLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w775, w896, w939] BT.lf) [6, w226, w409, w551, w696, w775, w914, w939] (BT.nd BT.lf [6, w226, w409, w551, w696, w775, w930, w939] BT.lf)) [6, w226, w409, w551, w696, w777, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w824, w878, w939] BT.lf) [6, w226, w409, w551, w696, w825, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w696, w826, w878, w939] BT.lf))) [6, w226, w409, w551, w696, w855, w863, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w856, w878, w939] BT.lf) [6, w226, w409, w551, w696, w857, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w696, w858, w878, w939] BT.lf)) [6, w226, w409, w551, w696, w860, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w696, w861, w878, w939] BT.lf) [6, w226, w409, w551, w696, w862, w878, w939] BT.lf)))

noncomputable def certTreeLRRRLRL : BT :=
  BT.nd certTreeLRRRLRLL [6, w226, w409, w551, w696, w775, w878, w978] certTreeLRRRLRLR

noncomputable def certTreeLRRRLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w706, w775, w878, w939] BT.lf) [6, w226, w409, w551, w714, w775, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w717, w775, w878, w939] BT.lf)) [6, w226, w409, w551, w717, w777, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w738, w775, w878, w939] BT.lf) [6, w226, w409, w551, w750, w775, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w758, w805, w878, w939] BT.lf))) [6, w226, w409, w551, w775, w781, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w775, w790, w878, w939] BT.lf) [6, w226, w409, w551, w775, w797, w878, w939] (BT.nd BT.lf [6, w226, w409, w551, w775, w805, w878, w939] BT.lf)) [6, w226, w409, w551, w775, w836, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w781, w824, w878, w939] BT.lf) [6, w226, w409, w551, w797, w826, w878, w939] BT.lf)))

noncomputable def certTreeLRRRLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w551, w836, w858, w878, w939] BT.lf) [6, w226, w409, w559, w636, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w565, w636, w696, w878, w939] BT.lf)) [6, w226, w409, w574, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w584, w636, w696, w878, w939] BT.lf) [6, w226, w409, w584, w640, w696, w878, w939] BT.lf)) [6, w226, w409, w584, w696, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w595, w636, w696, w878, w939] BT.lf) [6, w226, w409, w600, w636, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w600, w696, w775, w878, w939] BT.lf)) [6, w226, w409, w608, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w614, w636, w696, w878, w939] BT.lf) [6, w226, w409, w614, w696, w775, w878, w939] BT.lf)))

noncomputable def certTreeLRRRLRR : BT :=
  BT.nd certTreeLRRRLRRL [6, w226, w409, w551, w805, w863, w878, w939] certTreeLRRRLRRR

noncomputable def certTreeLRRRLR : BT :=
  BT.nd certTreeLRRRLRL [6, w226, w409, w551, w696, w863, w878, w939] certTreeLRRRLRR

noncomputable def certTreeLRRRL : BT :=
  BT.nd certTreeLRRRLL [6, w226, w409, w551, w696, w761, w878, w939] certTreeLRRRLR

noncomputable def certTreeLRRRRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w619, w696, w850, w878, w939] BT.lf) [6, w226, w409, w626, w696, w850, w878, w939] (BT.nd BT.lf [6, w226, w409, w636, w649, w696, w878, w939] BT.lf)) [6, w226, w409, w636, w651, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w636, w653, w696, w878, w939] BT.lf) [6, w226, w409, w636, w656, w696, w878, w939] (BT.nd BT.lf [6, w226, w409, w636, w660, w696, w878, w939] BT.lf))) [6, w226, w409, w636, w663, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w636, w685, w850, w878, w939] BT.lf) [6, w226, w409, w636, w696, w828, w878, w939] (BT.nd BT.lf [6, w226, w409, w636, w696, w831, w878, w939] BT.lf)) [6, w226, w409, w636, w696, w836, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w636, w696, w842, w878, w939] BT.lf) [6, w226, w409, w636, w696, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRRRRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w636, w745, w850, w878, w939] BT.lf) [6, w226, w409, w636, w805, w850, w878, w939] (BT.nd BT.lf [6, w226, w409, w636, w836, w878, w939] BT.lf)) [6, w226, w409, w636, w850, w878, w931, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w649, w674, w696, w878, w939] BT.lf) [6, w226, w409, w649, w696, w775, w878, w939] (BT.nd BT.lf [6, w226, w409, w650, w696, w775, w878, w939] BT.lf))) [6, w226, w409, w660, w676, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w660, w696, w775, w878, w939] BT.lf) [6, w226, w409, w663, w696, w863, w878, w939] (BT.nd BT.lf [6, w226, w409, w685, w765, w850, w878, w939] BT.lf)) [6, w226, w409, w685, w775, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w685, w850, w863, w878, w939] BT.lf) [6, w226, w409, w696, w758, w831, w878, w939] BT.lf)))

noncomputable def certTreeLRRRRLL : BT :=
  BT.nd certTreeLRRRRLLL [6, w226, w409, w636, w696, w871, w878, w939] certTreeLRRRRLLR

noncomputable def certTreeLRRRRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w696, w765, w842, w878, w939] BT.lf) [6, w226, w409, w696, w765, w850, w878, w939] (BT.nd BT.lf [6, w226, w409, w696, w775, w831, w878, w939] BT.lf)) [6, w226, w409, w696, w775, w842, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w696, w775, w850, w878, w939] BT.lf) [6, w226, w409, w696, w828, w863, w878, w939] (BT.nd BT.lf [6, w226, w409, w696, w831, w857, w878, w939] BT.lf))) [6, w226, w409, w696, w842, w861, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w696, w850, w855, w863, w939] BT.lf) [6, w226, w409, w696, w850, w856, w878, w939] (BT.nd BT.lf [6, w226, w409, w696, w850, w860, w878, w939] BT.lf)) [6, w226, w409, w696, w850, w863, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w409, w696, w863, w871, w878, w939] BT.lf) [6, w226, w409, w745, w775, w850, w878, w939] BT.lf)))

noncomputable def certTreeLRRRRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w409, w775, w805, w850, w878, w939] BT.lf) [6, w226, w409, w775, w850, w878, w931, w939] (BT.nd BT.lf [6, w226, w409, w805, w850, w863, w878, w939] BT.lf)) [6, w226, w409, w850, w863, w878, w931, w939] (BT.nd (BT.nd BT.lf [6, w226, w444, w551, w636, w696, w878, w939] BT.lf) [6, w226, w444, w551, w696, w775, w878, w939] BT.lf)) [6, w226, w458, w551, w636, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w458, w551, w696, w775, w878, w939] BT.lf) [6, w226, w486, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w226, w486, w636, w663, w696, w878, w939] BT.lf)) [6, w226, w492, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w499, w551, w696, w805, w878, w939] BT.lf) [6, w226, w502, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeLRRRRLR : BT :=
  BT.nd certTreeLRRRRLRL [6, w226, w409, w745, w850, w863, w878, w939] certTreeLRRRRLRR

noncomputable def certTreeLRRRRL : BT :=
  BT.nd certTreeLRRRRLL [6, w226, w409, w696, w758, w850, w878, w939] certTreeLRRRRLR

noncomputable def certTreeLRRRRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w509, w551, w696, w805, w878, w939] BT.lf) [6, w226, w513, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w226, w522, w551, w775, w805, w878, w939] BT.lf)) [6, w226, w524, w551, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w525, w551, w775, w805, w878, w939] BT.lf) [6, w226, w527, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w226, w527, w636, w653, w696, w878, w939] BT.lf))) [6, w226, w527, w636, w696, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w540, w551, w775, w805, w878, w939] BT.lf) [6, w226, w551, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w226, w551, w596, w775, w805, w878, w939] BT.lf)) [6, w226, w551, w608, w645, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w608, w696, w805, w878, w939] BT.lf) [6, w226, w551, w611, w696, w805, w878, w939] BT.lf)))

noncomputable def certTreeLRRRRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w619, w696, w805, w878, w939] BT.lf) [6, w226, w551, w626, w696, w805, w878, w939] (BT.nd BT.lf [6, w226, w551, w636, w645, w696, w878, w939] BT.lf)) [6, w226, w551, w636, w653, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w636, w672, w696, w878, w939] BT.lf) [6, w226, w551, w636, w679, w805, w878, w939] (BT.nd BT.lf [6, w226, w551, w636, w696, w785, w878, w939] BT.lf))) [6, w226, w551, w636, w696, w793, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w636, w696, w805, w878, w939] BT.lf) [6, w226, w551, w636, w775, w805, w878, w939] (BT.nd BT.lf [6, w226, w551, w636, w805, w850, w878, w939] BT.lf)) [6, w226, w551, w636, w805, w863, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w636, w805, w878, w939, w979] BT.lf) [6, w226, w551, w645, w696, w775, w878, w939] BT.lf)))

noncomputable def certTreeLRRRRRL : BT :=
  BT.nd certTreeLRRRRRLL [6, w226, w551, w619, w653, w696, w878, w939] certTreeLRRRRRLR

noncomputable def certTreeLRRRRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w663, w775, w805, w878, w939] BT.lf) [6, w226, w551, w679, w758, w805, w878, w939] (BT.nd BT.lf [6, w226, w551, w679, w775, w805, w878, w939] BT.lf)) [6, w226, w551, w685, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w696, w758, w785, w878, w939] BT.lf) [6, w226, w551, w696, w758, w805, w878, w939] (BT.nd BT.lf [6, w226, w551, w696, w765, w793, w878, w939] BT.lf))) [6, w226, w551, w696, w765, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w696, w775, w785, w878, w939] BT.lf) [6, w226, w551, w696, w775, w793, w878, w939] (BT.nd BT.lf [6, w226, w551, w696, w775, w805, w878, w939] BT.lf)) [6, w226, w551, w696, w805, w825, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w696, w805, w863, w878, w939] BT.lf) [6, w226, w551, w745, w775, w805, w878, w939] BT.lf)))

noncomputable def certTreeLRRRRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w755, w775, w805, w878, w939] BT.lf) [6, w226, w551, w758, w805, w878, w939] (BT.nd BT.lf [6, w226, w551, w764, w775, w805, w878, w939] BT.lf)) [6, w226, w551, w775, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w775, w778, w805, w878, w939] BT.lf) [6, w226, w551, w775, w783, w805, w878, w939] BT.lf)) [6, w226, w551, w775, w791, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w775, w805, w805, w878, w939] BT.lf) [6, w226, w551, w775, w805, w823, w878, w939] (BT.nd BT.lf [6, w226, w551, w775, w805, w827, w878, w939] BT.lf)) [6, w226, w551, w775, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w775, w805, w863, w878, w939] BT.lf) [6, w226, w551, w775, w805, w871, w878, w939] BT.lf)))

noncomputable def certTreeLRRRRRR : BT :=
  BT.nd certTreeLRRRRRRL [6, w226, w551, w750, w775, w805, w878, w939] certTreeLRRRRRRR

noncomputable def certTreeLRRRRR : BT :=
  BT.nd certTreeLRRRRRL [6, w226, w551, w653, w696, w775, w878, w939] certTreeLRRRRRR

noncomputable def certTreeLRRRR : BT :=
  BT.nd certTreeLRRRRL [6, w226, w502, w551, w696, w775, w878, w939] certTreeLRRRRR

noncomputable def certTreeLRRR : BT :=
  BT.nd certTreeLRRRL [6, w226, w409, w619, w663, w696, w878, w939] certTreeLRRRR

noncomputable def certTreeLRR : BT :=
  BT.nd certTreeLRRL [6, w226, w409, w536, w636, w696, w878, w939] certTreeLRRR

noncomputable def certTreeLR : BT :=
  BT.nd certTreeLRL [6, w226, w310, w533, w654, w696, w878, w939] certTreeLRR

noncomputable def certTreeL : BT :=
  BT.nd certTreeLL [6, w195, w310, w409, w570, w696, w878, w939] certTreeLR

noncomputable def certTreeRLLLLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w878, w939] BT.lf) [6, w226, w551, w775, w805, w878, w897, w939] (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w906, w939] BT.lf)) [6, w226, w551, w775, w805, w878, w915, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w924, w939] BT.lf) [6, w226, w551, w775, w805, w878, w931, w939] (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w934, w939] BT.lf))) [6, w226, w551, w775, w805, w878, w936, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w939] BT.lf) [6, w226, w551, w775, w805, w878, w939, w939] (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w939, w953] BT.lf)) [6, w226, w551, w775, w805, w878, w939, w961] (BT.nd (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w939, w968] BT.lf) [6, w226, w551, w775, w805, w878, w939, w974] BT.lf)))

noncomputable def certTreeRLLLLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w939, w981] BT.lf) [6, w226, w551, w775, w805, w878, w939, w982] (BT.nd BT.lf [6, w226, w551, w775, w805, w878, w939, w985] BT.lf)) [6, w226, w551, w805, w850, w863, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w551, w805, w863, w878, w939] BT.lf) [6, w226, w636, w653, w696, w878, w939] (BT.nd BT.lf [6, w226, w636, w663, w696, w805, w878, w939] BT.lf))) [6, w226, w636, w663, w696, w878, w915, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w226, w636, w696, w805, w850, w878, w939] BT.lf) [6, w226, w636, w696, w805, w871, w878, w939] (BT.nd BT.lf [6, w226, w636, w805, w850, w878, w939] BT.lf)) [6, w226, w696, w775, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w226, w696, w805, w850, w863, w878, w939] BT.lf) [6, w226, w775, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeRLLLLLL : BT :=
  BT.nd certTreeRLLLLLLL [6, w226, w551, w775, w805, w878, w939, w979] certTreeRLLLLLLR

noncomputable def certTreeRLLLLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w227, w310, w409, w551, w696, w878, w939] BT.lf) [6, w228, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w229, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w230, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w231, w310, w409, w551, w696, w878, w939] BT.lf) [6, w232, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w233, w310, w409, w551, w696, w878, w939] BT.lf))) [6, w234, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w235, w310, w409, w551, w696, w878, w939] BT.lf) [6, w236, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w237, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w237, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w237, w310, w551, w696, w805, w878, w939] BT.lf) [6, w237, w409, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w238, w310, w409, w551, w696, w878, w939] BT.lf) [6, w239, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w241, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w243, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w243, w409, w551, w636, w696, w878, w939] BT.lf) [6, w244, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w245, w310, w409, w551, w696, w878, w939] BT.lf))) [6, w247, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w249, w310, w409, w551, w696, w878, w939] BT.lf) [6, w250, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w251, w310, w409, w551, w696, w878, w939] BT.lf)) [6, w257, w310, w409, w745, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w257, w486, w513, w551, w696, w878, w939] BT.lf) [6, w261, w409, w466, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLLLR : BT :=
  BT.nd certTreeRLLLLLRL [6, w237, w409, w551, w696, w775, w878, w939] certTreeRLLLLLRR

noncomputable def certTreeRLLLLL : BT :=
  BT.nd certTreeRLLLLLL [6, w226, w805, w850, w863, w878, w939] certTreeRLLLLLR

noncomputable def certTreeRLLLLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w263, w341, w409, w551, w696, w878, w939] BT.lf) [6, w263, w409, w429, w551, w696, w878, w939] (BT.nd BT.lf [6, w263, w409, w471, w551, w696, w878, w939] BT.lf)) [6, w263, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w263, w409, w486, w696, w850, w878, w939] BT.lf) [6, w263, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [6, w263, w409, w551, w696, w823, w878, w939] BT.lf))) [6, w263, w409, w551, w696, w878, w897, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w263, w409, w551, w696, w878, w917, w939] BT.lf) [6, w263, w486, w551, w663, w696, w878, w939] (BT.nd BT.lf [6, w263, w486, w551, w696, w805, w878, w939] BT.lf)) [6, w267, w310, w409, w745, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w272, w409, w486, w551, w696, w878, w939] BT.lf) [6, w275, w310, w409, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeRLLLLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w279, w409, w486, w551, w696, w878, w939] BT.lf) [6, w279, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [6, w279, w409, w551, w696, w823, w878, w939] BT.lf)) [6, w279, w551, w696, w805, w823, w878, w939] (BT.nd (BT.nd BT.lf [6, w280, w310, w409, w745, w850, w878, w939] BT.lf) [6, w282, w310, w409, w745, w850, w878, w939] (BT.nd BT.lf [6, w287, w409, w486, w551, w696, w878, w939] BT.lf))) [6, w287, w409, w551, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w289, w409, w486, w551, w696, w878, w939] BT.lf) [6, w293, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [6, w294, w310, w409, w745, w850, w878, w939] BT.lf)) [6, w299, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w299, w409, w551, w696, w745, w878, w939] BT.lf) [6, w300, w409, w486, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLLRL : BT :=
  BT.nd certTreeRLLLLRLL [6, w277, w310, w409, w745, w850, w878, w939] certTreeRLLLLRLR

noncomputable def certTreeRLLLLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w305, w409, w551, w696, w745, w878, w939] BT.lf) [6, w310, w310, w409, w745, w850, w878, w939] (BT.nd BT.lf [6, w310, w334, w409, w551, w696, w878, w939] BT.lf)) [6, w310, w336, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w337, w409, w551, w696, w878, w939] BT.lf) [6, w310, w338, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w339, w409, w551, w696, w878, w939] BT.lf))) [6, w310, w340, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w341, w409, w551, w696, w878, w939] BT.lf) [6, w310, w341, w409, w551, w750, w878, w939] (BT.nd BT.lf [6, w310, w341, w409, w600, w696, w878, w939] BT.lf)) [6, w310, w341, w409, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w341, w551, w696, w805, w878, w939] BT.lf) [6, w310, w347, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w355, w409, w551, w696, w878, w939] BT.lf) [6, w310, w356, w409, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w357, w409, w551, w696, w878, w939] BT.lf)) [6, w310, w358, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w359, w409, w551, w696, w878, w939] BT.lf) [6, w310, w359, w409, w614, w696, w878, w939] BT.lf)) [6, w310, w359, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w359, w502, w551, w696, w878, w939] BT.lf) [6, w310, w359, w551, w696, w805, w878, w939] (BT.nd BT.lf [6, w310, w363, w409, w551, w696, w878, w939] BT.lf)) [6, w310, w363, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w371, w409, w745, w850, w878, w939] BT.lf) [6, w310, w375, w409, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeRLLLLRR : BT :=
  BT.nd certTreeRLLLLRRL [6, w310, w348, w409, w551, w696, w878, w939] certTreeRLLLLRRR

noncomputable def certTreeRLLLLR : BT :=
  BT.nd certTreeRLLLLRL [6, w305, w409, w486, w551, w696, w878, w939] certTreeRLLLLRR

noncomputable def certTreeRLLLL : BT :=
  BT.nd certTreeRLLLLL [6, w262, w409, w475, w551, w696, w878, w939] certTreeRLLLLR

noncomputable def certTreeRLLLRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w383, w409, w745, w850, w878, w939] BT.lf) [6, w310, w385, w409, w745, w850, w878, w939] (BT.nd BT.lf [6, w310, w387, w409, w745, w850, w878, w939] BT.lf)) [6, w310, w393, w409, w551, w696, w730, w878] (BT.nd (BT.nd BT.lf [6, w310, w393, w409, w745, w850, w878, w939] BT.lf) [6, w310, w393, w475, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w398, w474, w551, w696, w878, w939] BT.lf))) [6, w310, w398, w486, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w398, w551, w696, w745, w878, w939] BT.lf) [6, w310, w404, w484, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w404, w486, w551, w696, w878, w939] BT.lf)) [6, w310, w404, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w409, w745, w850, w878, w939] BT.lf) [6, w310, w409, w417, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w431, w551, w696, w878, w939] BT.lf) [6, w310, w409, w432, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w433, w551, w696, w878, w939] BT.lf)) [6, w310, w409, w434, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w435, w551, w696, w878, w939] BT.lf) [6, w310, w409, w435, w551, w781, w878, w939] (BT.nd BT.lf [6, w310, w409, w435, w696, w850, w878, w939] BT.lf))) [6, w310, w409, w439, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w440, w551, w696, w878, w939] BT.lf) [6, w310, w409, w447, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w449, w551, w696, w878, w939] BT.lf)) [6, w310, w409, w450, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w451, w551, w696, w878, w939] BT.lf) [6, w310, w409, w452, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLRLL : BT :=
  BT.nd certTreeRLLLRLLL [6, w310, w409, w430, w551, w696, w878, w939] certTreeRLLLRLLR

noncomputable def certTreeRLLLRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w453, w649, w696, w878, w939] BT.lf) [6, w310, w409, w453, w696, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w455, w551, w696, w878, w939] BT.lf)) [6, w310, w409, w459, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w459, w696, w850, w878, w939] BT.lf) [6, w310, w409, w463, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w464, w551, w696, w878, w939] BT.lf))) [6, w310, w409, w465, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w466, w551, w696, w878, w939] BT.lf) [6, w310, w409, w466, w696, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w467, w551, w696, w878, w939] BT.lf)) [6, w310, w409, w469, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w470, w551, w696, w878, w939] BT.lf) [6, w310, w409, w471, w551, w685, w696, w878] BT.lf)))

noncomputable def certTreeRLLLRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w471, w551, w696, w878, w985] BT.lf) [6, w310, w409, w471, w551, w696, w916, w939] (BT.nd BT.lf [6, w310, w409, w471, w696, w850, w878, w939] BT.lf)) [6, w310, w409, w472, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w472, w551, w696, w914, w939] BT.lf) [6, w310, w409, w472, w551, w797, w878, w939] (BT.nd BT.lf [6, w310, w409, w472, w660, w696, w878, w939] BT.lf))) [6, w310, w409, w472, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w473, w551, w696, w878, w939] BT.lf) [6, w310, w409, w474, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w475, w551, w696, w878, w939] BT.lf)) [6, w310, w409, w475, w551, w696, w896, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w475, w696, w850, w878, w939] BT.lf) [6, w310, w409, w476, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLRLR : BT :=
  BT.nd certTreeRLLLRLRL [6, w310, w409, w471, w551, w696, w878, w939] certTreeRLLLRLRR

noncomputable def certTreeRLLLRL : BT :=
  BT.nd certTreeRLLLRLL [6, w310, w409, w453, w551, w696, w878, w939] certTreeRLLLRLR

noncomputable def certTreeRLLLRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w478, w551, w696, w878, w939] BT.lf) [6, w310, w409, w479, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w480, w551, w696, w878, w939] BT.lf)) [6, w310, w409, w481, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w482, w551, w696, w878, w939] BT.lf) [6, w310, w409, w483, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w484, w551, w696, w878, w939] BT.lf))) [6, w310, w409, w485, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w533, w696, w878, w939] BT.lf) [6, w310, w409, w486, w537, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w486, w546, w696, w878, w939] BT.lf)) [6, w310, w409, w486, w551, w691, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w551, w696, w814, w878] BT.lf) [6, w310, w409, w486, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w551, w696, w878, w978] BT.lf) [6, w310, w409, w486, w551, w696, w896, w939] (BT.nd BT.lf [6, w310, w409, w486, w551, w696, w914, w939] BT.lf)) [6, w310, w409, w486, w551, w696, w916, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w551, w696, w930, w939] BT.lf) [6, w310, w409, w486, w551, w717, w878, w939] (BT.nd BT.lf [6, w310, w409, w486, w551, w750, w878, w939] BT.lf))) [6, w310, w409, w486, w551, w781, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w551, w797, w878, w939] BT.lf) [6, w310, w409, w486, w551, w806, w878, w939] (BT.nd BT.lf [6, w310, w409, w486, w551, w836, w878, w939] BT.lf)) [6, w310, w409, w486, w584, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w600, w696, w878, w939] BT.lf) [6, w310, w409, w486, w614, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLRRL : BT :=
  BT.nd certTreeRLLLRRLL [6, w310, w409, w486, w551, w696, w878, w973] certTreeRLLLRRLR

noncomputable def certTreeRLLLRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w660, w696, w878, w939] BT.lf) [6, w310, w409, w486, w667, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w486, w685, w850, w878, w939] BT.lf)) [6, w310, w409, w486, w696, w831, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w696, w842, w878, w939] BT.lf) [6, w310, w409, w486, w696, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w486, w745, w850, w878, w939] BT.lf))) [6, w310, w409, w486, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w486, w823, w850, w878, w939] BT.lf) [6, w310, w409, w486, w850, w878, w931, w939] (BT.nd BT.lf [6, w310, w409, w487, w551, w696, w878, w939] BT.lf)) [6, w310, w409, w513, w745, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w515, w551, w696, w878, w939] BT.lf) [6, w310, w409, w518, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w523, w745, w850, w878, w939] BT.lf) [6, w310, w409, w527, w745, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w533, w589, w696, w878, w939] BT.lf)) [6, w310, w409, w533, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w539, w696, w745, w878, w939] BT.lf) [6, w310, w409, w540, w745, w850, w878, w939] BT.lf)) [6, w310, w409, w546, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w576, w696, w878, w939] BT.lf) [6, w310, w409, w551, w577, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w578, w696, w878, w939] BT.lf)) [6, w310, w409, w551, w579, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w580, w696, w878, w939] BT.lf) [6, w310, w409, w551, w581, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLLRRR : BT :=
  BT.nd certTreeRLLLRRRL [6, w310, w409, w522, w745, w850, w878, w939] certTreeRLLLRRRR

noncomputable def certTreeRLLLRR : BT :=
  BT.nd certTreeRLLLRRL [6, w310, w409, w486, w649, w696, w878, w939] certTreeRLLLRRR

noncomputable def certTreeRLLLR : BT :=
  BT.nd certTreeRLLLRL [6, w310, w409, w477, w551, w696, w878, w939] certTreeRLLLRR

noncomputable def certTreeRLLL : BT :=
  BT.nd certTreeRLLLL [6, w310, w382, w409, w745, w850, w878, w939] certTreeRLLLR

noncomputable def certTreeRLLRLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w587, w696, w878, w939] BT.lf) [6, w310, w409, w551, w588, w696, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w589, w696, w878, w939] BT.lf)) [6, w310, w409, w551, w589, w696, w878, w973] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w589, w696, w939, w985] BT.lf) [6, w310, w409, w551, w589, w836, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w590, w696, w878, w939] BT.lf))) [6, w310, w409, w551, w592, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w595, w696, w896, w939] BT.lf) [6, w310, w409, w551, w596, w696, w896, w939] (BT.nd BT.lf [6, w310, w409, w551, w605, w696, w878, w939] BT.lf)) [6, w310, w409, w551, w637, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w664, w696, w878, w939] BT.lf) [6, w310, w409, w551, w666, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLRLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w669, w696, w878, w939] BT.lf) [6, w310, w409, w551, w691, w743, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w691, w745, w878, w939] BT.lf)) [6, w310, w409, w551, w696, w704, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w720, w878, w939] BT.lf) [6, w310, w409, w551, w696, w722, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w696, w723, w878, w939] BT.lf))) [6, w310, w409, w551, w696, w724, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w725, w878, w939] BT.lf) [6, w310, w409, w551, w696, w725, w878, w978] (BT.nd BT.lf [6, w310, w409, w551, w696, w726, w878, w939] BT.lf)) [6, w310, w409, w551, w696, w727, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w728, w878, w939] BT.lf) [6, w310, w409, w551, w696, w730, w878, w939] BT.lf)))

noncomputable def certTreeRLLRLLL : BT :=
  BT.nd certTreeRLLRLLLL [6, w310, w409, w551, w668, w696, w878, w939] certTreeRLLRLLLR

noncomputable def certTreeRLLRLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w731, w878, w939] BT.lf) [6, w310, w409, w551, w696, w731, w930, w939] (BT.nd BT.lf [6, w310, w409, w551, w696, w732, w878, w939] BT.lf)) [6, w310, w409, w551, w696, w733, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w734, w878, w939] BT.lf) [6, w310, w409, w551, w696, w735, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w696, w736, w878, w939] BT.lf))) [6, w310, w409, w551, w696, w737, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w738, w878, w939] BT.lf) [6, w310, w409, w551, w696, w738, w896, w939] (BT.nd BT.lf [6, w310, w409, w551, w696, w739, w878, w939] BT.lf)) [6, w310, w409, w551, w696, w740, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w741, w878, w939] BT.lf) [6, w310, w409, w551, w696, w742, w878, w939] BT.lf)))

noncomputable def certTreeRLLRLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w744, w878, w939] BT.lf) [6, w310, w409, w551, w696, w745, w814, w878] (BT.nd BT.lf [6, w310, w409, w551, w696, w745, w878, w939] BT.lf)) [6, w310, w409, w551, w696, w745, w878, w973] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w745, w878, w978] BT.lf) [6, w310, w409, w551, w696, w745, w896, w939] (BT.nd BT.lf [6, w310, w409, w551, w696, w745, w914, w939] BT.lf))) [6, w310, w409, w551, w696, w745, w930, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w745, w932, w939] BT.lf) [6, w310, w409, w551, w696, w746, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w696, w776, w878, w939] BT.lf)) [6, w310, w409, w551, w696, w805, w814, w878] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w807, w878, w939] BT.lf) [6, w310, w409, w551, w696, w811, w878, w939] BT.lf)))

noncomputable def certTreeRLLRLLR : BT :=
  BT.nd certTreeRLLRLLRL [6, w310, w409, w551, w696, w743, w878, w939] certTreeRLLRLLRR

noncomputable def certTreeRLLRLL : BT :=
  BT.nd certTreeRLLRLLL [6, w310, w409, w551, w696, w730, w932, w939] certTreeRLLRLLR

noncomputable def certTreeRLLRLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w813, w878, w939] BT.lf) [6, w310, w409, w551, w696, w814, w823, w878] (BT.nd BT.lf [6, w310, w409, w551, w696, w814, w878] BT.lf)) [6, w310, w409, w551, w696, w814, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w815, w878, w939] BT.lf) [6, w310, w409, w551, w696, w816, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w696, w817, w878, w939] BT.lf))) [6, w310, w409, w551, w696, w819, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w820, w878, w939] BT.lf) [6, w310, w409, w551, w696, w822, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w696, w823, w878, w939] BT.lf)) [6, w310, w409, w551, w696, w851, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w696, w852, w878, w939] BT.lf) [6, w310, w409, w551, w707, w745, w878, w939] BT.lf)))

noncomputable def certTreeRLLRLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w730, w850, w878, w939] BT.lf) [6, w310, w409, w551, w731, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w738, w775, w878, w939] BT.lf)) [6, w310, w409, w551, w738, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w738, w850, w878, w939] BT.lf) [6, w310, w409, w551, w745, w750, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w745, w754, w878, w939] BT.lf))) [6, w310, w409, w551, w745, w770, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w745, w781, w878, w939] BT.lf) [6, w310, w409, w551, w745, w797, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w745, w836, w878, w939] BT.lf)) [6, w310, w409, w551, w745, w846, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w745, w850, w878, w939] BT.lf) [6, w310, w409, w551, w750, w776, w878, w939] BT.lf)))

noncomputable def certTreeRLLRLRL : BT :=
  BT.nd certTreeRLLRLRLL [6, w310, w409, w551, w717, w745, w878, w939] certTreeRLLRLRLR

noncomputable def certTreeRLLRLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w551, w797, w820, w878, w939] BT.lf) [6, w310, w409, w551, w823, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w551, w836, w852, w878, w939] BT.lf)) [6, w310, w409, w580, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w584, w696, w745, w878, w939] BT.lf) [6, w310, w409, w589, w696, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w596, w745, w850, w878, w939] BT.lf))) [6, w310, w409, w600, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w614, w696, w745, w878, w939] BT.lf) [6, w310, w409, w636, w745, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w649, w696, w745, w878, w939] BT.lf)) [6, w310, w409, w660, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w663, w745, w850, w878, w939] BT.lf) [6, w310, w409, w679, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeRLLRLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w685, w745, w850, w878, w939] BT.lf) [6, w310, w409, w696, w725, w831, w878, w939] (BT.nd BT.lf [6, w310, w409, w696, w725, w850, w878, w939] BT.lf)) [6, w310, w409, w696, w730, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w696, w731, w842, w878, w939] BT.lf) [6, w310, w409, w696, w731, w850, w878, w939] BT.lf)) [6, w310, w409, w696, w738, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w696, w745, w831, w878, w939] BT.lf) [6, w310, w409, w696, w745, w842, w878, w939] (BT.nd BT.lf [6, w310, w409, w696, w745, w850, w878, w939] BT.lf)) [6, w310, w409, w696, w823, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w696, w850, w851, w878, w939] BT.lf) [6, w310, w409, w717, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeRLLRLRR : BT :=
  BT.nd certTreeRLLRLRRL [6, w310, w409, w685, w731, w850, w878, w939] certTreeRLLRLRRR

noncomputable def certTreeRLLRLR : BT :=
  BT.nd certTreeRLLRLRL [6, w310, w409, w551, w781, w807, w878, w939] certTreeRLLRLRR

noncomputable def certTreeRLLRL : BT :=
  BT.nd certTreeRLLRLL [6, w310, w409, w551, w696, w812, w878, w939] certTreeRLLRLR

noncomputable def certTreeRLLRRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w730, w745, w850, w878, w939] BT.lf) [6, w310, w409, w730, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w731, w850, w878, w939] BT.lf)) [6, w310, w409, w738, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w745, w745, w850, w878, w939] BT.lf) [6, w310, w409, w745, w775, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w745, w778, w850, w878, w939] BT.lf))) [6, w310, w409, w745, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w745, w823, w850, w878, w939] BT.lf) [6, w310, w409, w745, w828, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w745, w841, w850, w878, w939] BT.lf)) [6, w310, w409, w745, w850, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w745, w850, w853, w878, w939] BT.lf) [6, w310, w409, w745, w850, w863, w878, w939] BT.lf)))

noncomputable def certTreeRLLRRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w745, w850, w872, w878, w939] BT.lf) [6, w310, w409, w745, w850, w878, w878, w939] (BT.nd BT.lf [6, w310, w409, w745, w850, w878, w897, w939] BT.lf)) [6, w310, w409, w745, w850, w878, w906, w939] (BT.nd (BT.nd BT.lf [6, w310, w409, w745, w850, w878, w915, w939] BT.lf) [6, w310, w409, w745, w850, w878, w924, w939] (BT.nd BT.lf [6, w310, w409, w745, w850, w878, w931, w939] BT.lf))) [6, w310, w409, w745, w850, w878, w933, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w745, w850, w878, w938, w939] BT.lf) [6, w310, w409, w745, w850, w878, w939] (BT.nd BT.lf [6, w310, w409, w745, w850, w878, w939, w939] BT.lf)) [6, w310, w409, w745, w850, w878, w939, w953] (BT.nd (BT.nd BT.lf [6, w310, w409, w745, w850, w878, w939, w961] BT.lf) [6, w310, w409, w745, w850, w878, w939, w968] BT.lf)))

noncomputable def certTreeRLLRRLL : BT :=
  BT.nd certTreeRLLRRLLL [6, w310, w409, w745, w850, w871, w878, w939] certTreeRLLRRLLR

noncomputable def certTreeRLLRRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w409, w745, w850, w878, w939, w979] BT.lf) [6, w310, w409, w745, w850, w878, w939, w980] (BT.nd BT.lf [6, w310, w409, w745, w850, w878, w939, w984] BT.lf)) [6, w310, w409, w745, w850, w878, w939, w985] (BT.nd (BT.nd BT.lf [6, w310, w409, w805, w823, w850, w878, w939] BT.lf) [6, w310, w409, w823, w850, w878, w939] (BT.nd BT.lf [6, w310, w424, w486, w551, w696, w878, w939] BT.lf))) [6, w310, w435, w551, w696, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w444, w486, w551, w696, w878, w939] BT.lf) [6, w310, w444, w551, w696, w745, w878, w939] (BT.nd BT.lf [6, w310, w453, w551, w696, w805, w878, w939] BT.lf)) [6, w310, w458, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w458, w551, w696, w745, w878, w939] BT.lf) [6, w310, w466, w551, w696, w805, w878, w939] BT.lf)))

noncomputable def certTreeRLLRRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w471, w551, w696, w805, w878, w939] BT.lf) [6, w310, w472, w551, w663, w696, w878, w939] (BT.nd BT.lf [6, w310, w472, w551, w696, w805, w878, w939] BT.lf)) [6, w310, w475, w513, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w475, w551, w663, w696, w878, w939] BT.lf) [6, w310, w475, w551, w696, w805, w878, w939] BT.lf)) [6, w310, w486, w495, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w486, w502, w551, w696, w878, w939] BT.lf) [6, w310, w486, w510, w551, w696, w878, w939] (BT.nd BT.lf [6, w310, w486, w527, w663, w696, w878, w939] BT.lf)) [6, w310, w486, w551, w645, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w486, w551, w653, w696, w878, w939] BT.lf) [6, w310, w486, w551, w659, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLLRRLR : BT :=
  BT.nd certTreeRLLRRLRL [6, w310, w471, w551, w663, w696, w878, w939] certTreeRLLRRLRR

noncomputable def certTreeRLLRRL : BT :=
  BT.nd certTreeRLLRRLL [6, w310, w409, w745, w850, w878, w939, w974] certTreeRLLRRLR

noncomputable def certTreeRLLRRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w486, w551, w679, w805, w878, w939] BT.lf) [6, w310, w486, w551, w696, w785, w878, w939] (BT.nd BT.lf [6, w310, w486, w551, w696, w793, w878, w939] BT.lf)) [6, w310, w486, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w486, w551, w696, w871, w878, w939] BT.lf) [6, w310, w486, w551, w775, w805, w878, w939] (BT.nd BT.lf [6, w310, w486, w551, w805, w850, w878, w939] BT.lf))) [6, w310, w486, w551, w805, w878, w939, w979] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w486, w636, w663, w696, w878, w939] BT.lf) [6, w310, w486, w663, w696, w850, w878, w939] (BT.nd BT.lf [6, w310, w486, w663, w696, w878, w939, w974] BT.lf)) [6, w310, w486, w696, w805, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w486, w696, w850, w871, w878, w939] BT.lf) [6, w310, w486, w805, w850, w878, w939] BT.lf)))

noncomputable def certTreeRLLRRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w502, w551, w696, w745, w878, w939] BT.lf) [6, w310, w551, w580, w645, w696, w878, w939] (BT.nd BT.lf [6, w310, w551, w580, w696, w805, w878, w939] BT.lf)) [6, w310, w551, w581, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w551, w589, w653, w696, w878, w939] BT.lf) [6, w310, w551, w589, w696, w805, w878, w939] (BT.nd BT.lf [6, w310, w551, w645, w666, w696, w878, w939] BT.lf))) [6, w310, w551, w645, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w551, w646, w696, w745, w878, w939] BT.lf) [6, w310, w551, w653, w669, w696, w878, w939] (BT.nd BT.lf [6, w310, w551, w653, w696, w745, w878, w939] BT.lf)) [6, w310, w551, w663, w696, w823, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w551, w679, w725, w805, w878, w939] BT.lf) [6, w310, w551, w679, w745, w805, w878, w939] BT.lf)))

noncomputable def certTreeRLLRRRL : BT :=
  BT.nd certTreeRLLRRRLL [6, w310, w502, w518, w551, w696, w878, w939] certTreeRLLRRRLR

noncomputable def certTreeRLLRRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w551, w696, w725, w785, w878, w939] BT.lf) [6, w310, w551, w696, w725, w805, w878, w939] (BT.nd BT.lf [6, w310, w551, w696, w730, w805, w878, w939] BT.lf)) [6, w310, w551, w696, w731, w793, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w551, w696, w731, w805, w878, w939] BT.lf) [6, w310, w551, w696, w738, w805, w878, w939] (BT.nd BT.lf [6, w310, w551, w696, w745, w785, w878, w939] BT.lf))) [6, w310, w551, w696, w745, w793, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w551, w696, w745, w805, w878, w939] BT.lf) [6, w310, w551, w696, w785, w812, w878, w939] (BT.nd BT.lf [6, w310, w551, w696, w793, w817, w878, w939] BT.lf)) [6, w310, w551, w696, w805, w811, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w551, w696, w805, w814, w823, w878] BT.lf) [6, w310, w551, w696, w805, w814, w878] BT.lf)))

noncomputable def certTreeRLLRRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w551, w696, w805, w815, w878, w939] BT.lf) [6, w310, w551, w696, w805, w822, w878, w939] (BT.nd BT.lf [6, w310, w551, w696, w805, w823, w878, w939] BT.lf)) [6, w310, w551, w696, w823, w871, w878, w939] (BT.nd (BT.nd BT.lf [6, w310, w551, w738, w805, w878, w939] BT.lf) [6, w310, w551, w745, w775, w805, w878, w939] BT.lf)) [6, w310, w551, w745, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w551, w745, w805, w878, w939, w979] BT.lf) [6, w310, w551, w775, w805, w823, w878, w939] (BT.nd BT.lf [6, w310, w551, w805, w823, w850, w878, w939] BT.lf)) [6, w310, w551, w805, w823, w878, w939, w979] (BT.nd (BT.nd BT.lf [6, w310, w696, w745, w805, w850, w878, w939] BT.lf) [6, w310, w696, w805, w823, w850, w878, w939] BT.lf)))

noncomputable def certTreeRLLRRRR : BT :=
  BT.nd certTreeRLLRRRRL [6, w310, w551, w696, w805, w814, w878, w939] certTreeRLLRRRRR

noncomputable def certTreeRLLRRR : BT :=
  BT.nd certTreeRLLRRRL [6, w310, w551, w679, w805, w823, w878, w939] certTreeRLLRRRR

noncomputable def certTreeRLLRR : BT :=
  BT.nd certTreeRLLRRL [6, w310, w486, w551, w663, w696, w878, w939] certTreeRLLRRR

noncomputable def certTreeRLLR : BT :=
  BT.nd certTreeRLLRL [6, w310, w409, w721, w745, w850, w878, w939] certTreeRLLRR

noncomputable def certTreeRLL : BT :=
  BT.nd certTreeRLLL [6, w310, w409, w551, w586, w696, w878, w939] certTreeRLLR

noncomputable def certTreeRLRLLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w310, w805, w823, w850, w878, w939] BT.lf) [6, w325, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [6, w341, w409, w551, w636, w696, w878, w939] BT.lf)) [6, w341, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [6, w353, w409, w486, w551, w696, w878, w939] BT.lf) [6, w353, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [6, w359, w409, w551, w636, w696, w878, w939] BT.lf))) [6, w359, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w362, w409, w486, w551, w696, w878, w939] BT.lf) [6, w362, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [6, w409, w435, w492, w551, w696, w878, w939] BT.lf)) [6, w409, w435, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w435, w551, w696, w775, w878, w939] BT.lf) [6, w409, w439, w486, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w439, w551, w696, w878, w939] BT.lf) [6, w409, w440, w551, w636, w696, w878, w939] (BT.nd BT.lf [6, w409, w447, w551, w636, w696, w878, w939] BT.lf)) [6, w409, w453, w499, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w453, w551, w636, w696, w878, w939] BT.lf) [6, w409, w453, w551, w696, w775, w878, w939] (BT.nd BT.lf [6, w409, w454, w486, w551, w696, w878, w939] BT.lf))) [6, w409, w455, w551, w696, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w466, w551, w636, w696, w878, w939] BT.lf) [6, w409, w466, w551, w696, w775, w878, w939] (BT.nd BT.lf [6, w409, w471, w551, w636, w696, w878, w939] BT.lf)) [6, w409, w471, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w472, w509, w551, w696, w878, w939] BT.lf) [6, w409, w472, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLLLL : BT :=
  BT.nd certTreeRLRLLLLL [6, w409, w439, w551, w636, w696, w878, w939] certTreeRLRLLLLR

noncomputable def certTreeRLRLLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w475, w551, w636, w696, w878, w939] BT.lf) [6, w409, w475, w551, w696, w775, w878, w939] (BT.nd BT.lf [6, w409, w486, w492, w551, w696, w878, w939] BT.lf)) [6, w409, w486, w499, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w486, w509, w551, w696, w878, w939] BT.lf) [6, w409, w486, w514, w551, w696, w878, w939] (BT.nd BT.lf [6, w409, w486, w516, w551, w696, w878, w939] BT.lf))) [6, w409, w486, w527, w636, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w486, w551, w603, w696, w878, w939] BT.lf) [6, w409, w486, w551, w608, w696, w878, w939] (BT.nd BT.lf [6, w409, w486, w551, w619, w696, w878, w939] BT.lf)) [6, w409, w486, w551, w626, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w486, w551, w636, w696, w878, w939] BT.lf) [6, w409, w486, w551, w696, w752, w878, w939] BT.lf)))

noncomputable def certTreeRLRLLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w486, w551, w696, w765, w878, w939] BT.lf) [6, w409, w486, w551, w696, w775, w878, w939] (BT.nd BT.lf [6, w409, w486, w551, w696, w863, w878, w939] BT.lf)) [6, w409, w486, w551, w775, w805, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w486, w636, w663, w696, w878, w939] BT.lf) [6, w409, w486, w636, w696, w850, w878, w939] (BT.nd BT.lf [6, w409, w486, w696, w775, w850, w878, w939] BT.lf))) [6, w409, w486, w696, w850, w863, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w492, w551, w696, w745, w878, w939] BT.lf) [6, w409, w499, w551, w696, w745, w878, w939] (BT.nd BT.lf [6, w409, w509, w551, w696, w745, w878, w939] BT.lf)) [6, w409, w527, w589, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w527, w636, w696, w745, w878, w939] BT.lf) [6, w409, w551, w580, w608, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLLLR : BT :=
  BT.nd certTreeRLRLLLRL [6, w409, w486, w551, w696, w758, w878, w939] certTreeRLRLLLRR

noncomputable def certTreeRLRLLL : BT :=
  BT.nd certTreeRLRLLLL [6, w409, w472, w551, w696, w775, w878, w939] certTreeRLRLLLR

noncomputable def certTreeRLRLLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w551, w580, w696, w775, w878, w939] BT.lf) [6, w409, w551, w589, w619, w696, w878, w939] (BT.nd BT.lf [6, w409, w551, w589, w636, w696, w878, w939] BT.lf)) [6, w409, w551, w589, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w551, w605, w636, w696, w878, w939] BT.lf) [6, w409, w551, w608, w696, w745, w878, w939] (BT.nd BT.lf [6, w409, w551, w609, w696, w745, w878, w939] BT.lf))) [6, w409, w551, w619, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w551, w626, w696, w745, w878, w939] BT.lf) [6, w409, w551, w636, w637, w696, w878, w939] (BT.nd BT.lf [6, w409, w551, w636, w696, w720, w878, w939] BT.lf)) [6, w409, w551, w636, w696, w725, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w551, w636, w696, w730, w878, w939] BT.lf) [6, w409, w551, w636, w696, w731, w878, w939] BT.lf)))

noncomputable def certTreeRLRLLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w551, w636, w696, w745, w878, w939] BT.lf) [6, w409, w551, w636, w696, w823, w878, w939] (BT.nd BT.lf [6, w409, w551, w636, w745, w850, w878, w939] BT.lf)) [6, w409, w551, w679, w745, w775, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w551, w696, w725, w758, w878, w939] BT.lf) [6, w409, w551, w696, w725, w775, w878, w939] (BT.nd BT.lf [6, w409, w551, w696, w730, w775, w878, w939] BT.lf))) [6, w409, w551, w696, w731, w765, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w551, w696, w731, w775, w878, w939] BT.lf) [6, w409, w551, w696, w738, w775, w878, w939] (BT.nd BT.lf [6, w409, w551, w696, w745, w758, w878, w939] BT.lf)) [6, w409, w551, w696, w745, w765, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w551, w696, w745, w775, w878, w939] BT.lf) [6, w409, w551, w696, w745, w863, w878, w939] BT.lf)))

noncomputable def certTreeRLRLLRL : BT :=
  BT.nd certTreeRLRLLRLL [6, w409, w551, w636, w696, w738, w878, w939] certTreeRLRLLRLR

noncomputable def certTreeRLRLLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w551, w738, w775, w878, w939] BT.lf) [6, w409, w551, w745, w775, w805, w878, w939] (BT.nd BT.lf [6, w409, w551, w745, w775, w850, w878, w939] BT.lf)) [6, w409, w551, w745, w775, w878, w939, w979] (BT.nd (BT.nd BT.lf [6, w409, w551, w745, w850, w863, w878, w939] BT.lf) [6, w409, w551, w775, w805, w823, w878, w939] (BT.nd BT.lf [6, w409, w636, w663, w696, w745, w878, w939] BT.lf))) [6, w409, w636, w696, w745, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w409, w636, w745, w850, w878, w939] BT.lf) [6, w409, w696, w745, w775, w850, w878, w939] (BT.nd BT.lf [6, w409, w696, w745, w850, w863, w878, w939] BT.lf)) [6, w409, w745, w775, w850, w878, w939] (BT.nd (BT.nd BT.lf [6, w409, w745, w850, w863, w878, w939] BT.lf) [6, w486, w551, w636, w663, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w486, w551, w663, w696, w775, w878, w939] BT.lf) [6, w486, w551, w696, w775, w805, w878, w939] (BT.nd BT.lf [6, w486, w551, w775, w805, w878, w939] BT.lf)) [6, w486, w636, w663, w696, w878, w939] (BT.nd (BT.nd BT.lf [6, w551, w636, w696, w745, w805, w878, w939] BT.lf) [6, w551, w636, w696, w805, w823, w878, w939] BT.lf)) [6, w551, w696, w745, w775, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [6, w551, w696, w775, w805, w823, w878, w939] BT.lf) [6, w551, w745, w775, w805, w878, w939] (BT.nd BT.lf [6, w551, w775, w805, w823, w878, w939] BT.lf)) [7, w0, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w1, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w2, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLLRR : BT :=
  BT.nd certTreeRLRLLRRL [6, w486, w551, w636, w696, w805, w878, w939] certTreeRLRLLRRR

noncomputable def certTreeRLRLLR : BT :=
  BT.nd certTreeRLRLLRL [6, w409, w551, w696, w775, w823, w878, w939] certTreeRLRLLRR

noncomputable def certTreeRLRLL : BT :=
  BT.nd certTreeRLRLLL [6, w409, w551, w580, w636, w696, w878, w939] certTreeRLRLLR

noncomputable def certTreeRLRLRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w4, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w5, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w6, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w7, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w8, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w9, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w10, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w11, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w12, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w13, w25, w226, w310, w409, w551, w696] (BT.nd BT.lf [7, w13, w51, w226, w310, w409, w551, w878] BT.lf)) [7, w13, w73, w226, w310, w409, w696, w878] (BT.nd (BT.nd BT.lf [7, w13, w99, w226, w310, w551, w696, w878] BT.lf) [7, w13, w116, w226, w409, w551, w696, w878] BT.lf)))

noncomputable def certTreeRLRLRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w13, w195, w310, w409, w551, w696, w878] BT.lf) [7, w13, w195, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w13, w226, w310, w409, w551, w696, w878] BT.lf)) [7, w13, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w13, w226, w310, w409, w696, w850, w878] BT.lf) [7, w13, w226, w310, w409, w696, w850, w878, w939] (BT.nd BT.lf [7, w13, w226, w310, w551, w696, w805, w878] BT.lf))) [7, w13, w226, w310, w551, w696, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w13, w226, w409, w551, w636, w696, w878] BT.lf) [7, w13, w226, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w13, w226, w409, w551, w696, w775, w878] BT.lf)) [7, w13, w226, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [7, w13, w237, w310, w409, w551, w696, w878] BT.lf) [7, w13, w237, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLRLL : BT :=
  BT.nd certTreeRLRLRLLL [7, w13, w136, w310, w409, w551, w696, w878] certTreeRLRLRLLR

noncomputable def certTreeRLRLRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w13, w310, w409, w486, w551, w696, w878, w939] BT.lf) [7, w13, w310, w409, w551, w696, w745, w878] (BT.nd BT.lf [7, w13, w310, w409, w551, w696, w745, w878, w939] BT.lf)) [7, w14, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w15, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w16, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w17, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w18, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w19, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w20, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w21, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w22, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w23, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w24, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w25, w73, w226, w310, w409, w696, w939] BT.lf) [7, w25, w99, w226, w310, w551, w696, w939] (BT.nd BT.lf [7, w25, w116, w226, w409, w551, w696, w939] BT.lf)) [7, w25, w136, w310, w409, w551, w696, w939] (BT.nd (BT.nd BT.lf [7, w25, w195, w310, w409, w551, w696, w878, w939] BT.lf) [7, w25, w195, w310, w409, w551, w696, w939] (BT.nd BT.lf [7, w25, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w25, w226, w310, w409, w551, w696, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w25, w226, w310, w409, w696, w850, w878, w939] BT.lf) [7, w25, w226, w310, w409, w696, w850, w939] (BT.nd BT.lf [7, w25, w226, w310, w551, w696, w805, w878, w939] BT.lf)) [7, w25, w226, w310, w551, w696, w805, w939] (BT.nd (BT.nd BT.lf [7, w25, w226, w409, w551, w636, w696, w878, w939] BT.lf) [7, w25, w226, w409, w551, w636, w696, w939] BT.lf)))

noncomputable def certTreeRLRLRLR : BT :=
  BT.nd certTreeRLRLRLRL [7, w25, w51, w226, w310, w409, w551, w939] certTreeRLRLRLRR

noncomputable def certTreeRLRLRL : BT :=
  BT.nd certTreeRLRLRLL [7, w13, w310, w409, w486, w551, w696, w878] certTreeRLRLRLR

noncomputable def certTreeRLRLRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w25, w226, w409, w551, w696, w775, w939] BT.lf) [7, w25, w310, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [7, w25, w310, w409, w486, w551, w696, w939] BT.lf)) [7, w25, w310, w409, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [7, w25, w310, w409, w551, w696, w745, w939] BT.lf) [7, w26, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w28, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w28, w226, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w28, w226, w310, w409, w696, w878, w939] BT.lf) [7, w30, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w30, w226, w310, w551, w696, w805, w878, w939] BT.lf)) [7, w30, w226, w310, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w31, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w31, w226, w409, w551, w696, w775, w878, w939] BT.lf)))

noncomputable def certTreeRLRLRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w32, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w32, w310, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [7, w32, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w34, w51, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w34, w51, w310, w409, w551, w878, w939] BT.lf) [7, w34, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w34, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w37, w51, w226, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w37, w51, w226, w409, w551, w878, w939] BT.lf) [7, w37, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w37, w226, w409, w551, w696, w878, w939] BT.lf)) [7, w40, w51, w226, w310, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w40, w51, w226, w310, w551, w878, w939] BT.lf) [7, w40, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLRRL : BT :=
  BT.nd certTreeRLRLRRLL [7, w31, w226, w409, w551, w696, w878, w939] certTreeRLRLRRLR

noncomputable def certTreeRLRLRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w44, w51, w226, w310, w409, w696, w878, w939] BT.lf) [7, w44, w51, w226, w310, w409, w878, w939] (BT.nd BT.lf [7, w44, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w44, w226, w310, w409, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w48, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w50, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w51, w73, w226, w310, w409, w878, w939] BT.lf))) [7, w51, w99, w226, w310, w551, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w51, w116, w226, w409, w551, w878, w939] BT.lf) [7, w51, w136, w310, w409, w551, w878, w939] (BT.nd BT.lf [7, w51, w195, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w51, w195, w310, w409, w551, w878, w939] (BT.nd (BT.nd BT.lf [7, w51, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w51, w226, w310, w409, w551, w878, w939] BT.lf)))

noncomputable def certTreeRLRLRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w51, w226, w310, w409, w850, w878, w939] BT.lf) [7, w51, w226, w310, w551, w696, w805, w878, w939] (BT.nd BT.lf [7, w51, w226, w310, w551, w805, w878, w939] BT.lf)) [7, w51, w226, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w51, w226, w409, w551, w636, w878, w939] BT.lf) [7, w51, w226, w409, w551, w696, w775, w878, w939] BT.lf)) [7, w51, w226, w409, w551, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w51, w310, w409, w486, w551, w696, w878, w939] BT.lf) [7, w51, w310, w409, w486, w551, w878, w939] (BT.nd BT.lf [7, w51, w310, w409, w551, w696, w745, w878, w939] BT.lf)) [7, w51, w310, w409, w551, w745, w878, w939] (BT.nd (BT.nd BT.lf [7, w52, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w54, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRLRRR : BT :=
  BT.nd certTreeRLRLRRRL [7, w51, w226, w310, w409, w696, w850, w878, w939] certTreeRLRLRRRR

noncomputable def certTreeRLRLRR : BT :=
  BT.nd certTreeRLRLRRL [7, w40, w226, w310, w551, w696, w878, w939] certTreeRLRLRRR

noncomputable def certTreeRLRLR : BT :=
  BT.nd certTreeRLRLRL [7, w25, w226, w409, w551, w696, w775, w878, w939] certTreeRLRLRR

noncomputable def certTreeRLRL : BT :=
  BT.nd certTreeRLRLL [7, w3, w226, w310, w409, w551, w696, w878, w939] certTreeRLRLR

noncomputable def certTreeRLRRLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w56, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w56, w226, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w56, w226, w409, w551, w696, w878, w939] BT.lf)) [7, w57, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w58, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w61, w73, w226, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w61, w73, w226, w409, w696, w878, w939] BT.lf))) [7, w61, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w61, w226, w409, w551, w696, w878, w939] BT.lf) [7, w65, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w68, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w71, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w72, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w73, w99, w226, w310, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w73, w136, w310, w409, w696, w878, w939] BT.lf) [7, w73, w195, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w73, w195, w310, w409, w696, w878, w939] BT.lf)) [7, w73, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w73, w226, w310, w409, w696, w850, w878, w939] BT.lf) [7, w73, w226, w310, w409, w696, w878, w939] (BT.nd BT.lf [7, w73, w226, w310, w551, w696, w805, w878, w939] BT.lf))) [7, w73, w226, w310, w696, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w73, w226, w409, w551, w636, w696, w878, w939] BT.lf) [7, w73, w226, w409, w551, w696, w775, w878, w939] (BT.nd BT.lf [7, w73, w226, w409, w636, w696, w878, w939] BT.lf)) [7, w73, w226, w409, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [7, w73, w310, w409, w486, w551, w696, w878, w939] BT.lf) [7, w73, w310, w409, w486, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRLLL : BT :=
  BT.nd certTreeRLRRLLLL [7, w73, w116, w226, w409, w696, w878, w939] certTreeRLRRLLLR

noncomputable def certTreeRLRRLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w73, w310, w409, w696, w745, w878, w939] BT.lf) [7, w74, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w76, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w77, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w78, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w79, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w79, w310, w409, w486, w551, w696, w878, w939] BT.lf))) [7, w79, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w81, w99, w310, w409, w551, w696, w878, w939] BT.lf) [7, w81, w99, w310, w551, w696, w878, w939] (BT.nd BT.lf [7, w81, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w81, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w86, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w90, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w96, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w98, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w99, w116, w226, w551, w696, w878, w939] BT.lf)) [7, w99, w136, w310, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w99, w195, w310, w409, w551, w696, w878, w939] BT.lf) [7, w99, w195, w310, w551, w696, w878, w939] (BT.nd BT.lf [7, w99, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w99, w226, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w99, w226, w310, w551, w696, w805, w878, w939] BT.lf) [7, w99, w226, w310, w551, w696, w878, w939] (BT.nd BT.lf [7, w99, w226, w310, w696, w850, w878, w939] BT.lf)) [7, w99, w226, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w99, w226, w409, w551, w696, w775, w878, w939] BT.lf) [7, w99, w226, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRLLR : BT :=
  BT.nd certTreeRLRRLLRL [7, w93, w226, w310, w409, w551, w696, w878, w939] certTreeRLRRLLRR

noncomputable def certTreeRLRRLL : BT :=
  BT.nd certTreeRLRRLLL [7, w73, w310, w409, w551, w696, w745, w878, w939] certTreeRLRRLLR

noncomputable def certTreeRLRRLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w99, w310, w409, w486, w551, w696, w878, w939] BT.lf) [7, w99, w310, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [7, w99, w310, w486, w551, w696, w878, w939] BT.lf)) [7, w99, w310, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [7, w100, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w101, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w102, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w104, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w105, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w106, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w109, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w111, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w113, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w114, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w116, w136, w409, w551, w696, w878, w939] BT.lf) [7, w116, w195, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w116, w195, w409, w551, w696, w878, w939] BT.lf)) [7, w116, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w116, w226, w310, w409, w696, w850, w878, w939] BT.lf) [7, w116, w226, w310, w551, w696, w805, w878, w939] (BT.nd BT.lf [7, w116, w226, w409, w551, w636, w696, w878, w939] BT.lf))) [7, w116, w226, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w116, w226, w409, w551, w696, w878, w939] BT.lf) [7, w116, w226, w409, w696, w850, w878, w939] (BT.nd BT.lf [7, w116, w226, w551, w696, w805, w878, w939] BT.lf)) [7, w116, w310, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w116, w310, w409, w551, w696, w745, w878, w939] BT.lf) [7, w116, w409, w486, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRLRL : BT :=
  BT.nd certTreeRLRRLRLL [7, w115, w226, w310, w409, w551, w696, w878, w939] certTreeRLRRLRLR

noncomputable def certTreeRLRRLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w117, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w118, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w119, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w120, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w123, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w124, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w127, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w130, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w132, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w133, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w135, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w135, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w136, w195, w310, w409, w551, w696, w878, w939] BT.lf) [7, w136, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w136, w226, w310, w551, w696, w805, w878, w939] BT.lf) [7, w136, w226, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w136, w226, w409, w551, w696, w775, w878, w939] BT.lf)) [7, w136, w310, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w136, w310, w409, w551, w696, w745, w878, w939] BT.lf) [7, w136, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w136, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w136, w310, w551, w696, w805, w878, w939] BT.lf) [7, w136, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w136, w409, w551, w696, w775, w878, w939] BT.lf)) [7, w137, w195, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w137, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w137, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRLRR : BT :=
  BT.nd certTreeRLRRLRRL [7, w136, w226, w310, w409, w696, w850, w878, w939] certTreeRLRRLRRR

noncomputable def certTreeRLRRLR : BT :=
  BT.nd certTreeRLRRLRL [7, w116, w409, w551, w696, w745, w878, w939] certTreeRLRRLRR

noncomputable def certTreeRLRRL : BT :=
  BT.nd certTreeRLRRLL [7, w99, w226, w551, w696, w775, w878, w939] certTreeRLRRLR

noncomputable def certTreeRLRRRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w139, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w141, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w142, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w143, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w144, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w145, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w146, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w147, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w148, w195, w310, w409, w551, w696, w878, w939] BT.lf) [7, w148, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w149, w167, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w149, w195, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w149, w226, w257, w409, w551, w696, w878, w939] BT.lf) [7, w149, w226, w282, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w149, w226, w310, w409, w696, w850, w878, w939] BT.lf) [7, w149, w226, w310, w551, w696, w805, w878, w939] (BT.nd BT.lf [7, w149, w226, w409, w551, w636, w696, w878, w939] BT.lf)) [7, w149, w226, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [7, w149, w226, w409, w551, w696, w878, w939, w961] BT.lf) [7, w149, w310, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [7, w149, w310, w409, w551, w696, w745, w878, w939] BT.lf))) [7, w149, w310, w409, w551, w696, w878, w897, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w156, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w157, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w158, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w159, w195, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w159, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w160, w195, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRRLL : BT :=
  BT.nd certTreeRLRRRLLL [7, w149, w226, w310, w409, w551, w696, w878, w939] certTreeRLRRRLLR

noncomputable def certTreeRLRRRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w160, w226, w310, w409, w696, w850, w878, w939] BT.lf) [7, w160, w226, w310, w551, w696, w805, w878, w939] (BT.nd BT.lf [7, w160, w226, w409, w551, w636, w696, w878, w939] BT.lf)) [7, w160, w226, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [7, w160, w310, w409, w486, w551, w696, w878, w939] BT.lf) [7, w160, w310, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [7, w163, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w164, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w165, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w166, w195, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w166, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w167, w195, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w167, w226, w310, w409, w527, w696, w878, w939] BT.lf) [7, w167, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w167, w226, w310, w409, w696, w850, w878, w939] BT.lf) [7, w167, w226, w310, w444, w551, w696, w878, w939] (BT.nd BT.lf [7, w167, w226, w310, w551, w696, w805, w878, w939] BT.lf)) [7, w167, w226, w353, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w167, w226, w409, w551, w636, w696, w878, w939] BT.lf) [7, w167, w226, w409, w551, w696, w775, w878, w939] BT.lf)) [7, w167, w310, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w167, w310, w409, w551, w696, w745, w878, w939] BT.lf) [7, w174, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w174, w226, w409, w551, w636, w696, w878, w939] BT.lf)) [7, w174, w310, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w174, w310, w409, w551, w696, w878, w939] BT.lf) [7, w174, w409, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRRLR : BT :=
  BT.nd certTreeRLRRRLRL [7, w167, w226, w310, w409, w551, w717, w878, w939] certTreeRLRRRLRR

noncomputable def certTreeRLRRRL : BT :=
  BT.nd certTreeRLRRRLL [7, w160, w226, w310, w409, w551, w696, w878, w939] certTreeRLRRRLR

noncomputable def certTreeRLRRRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w178, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w179, w195, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w179, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w180, w195, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w180, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w180, w226, w310, w409, w584, w696, w878, w939] (BT.nd BT.lf [7, w180, w226, w310, w409, w696, w850, w878, w939] BT.lf))) [7, w180, w226, w310, w458, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w180, w226, w310, w551, w696, w805, w878, w939] BT.lf) [7, w180, w226, w362, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w180, w226, w409, w551, w636, w696, w878, w939] BT.lf)) [7, w180, w226, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [7, w180, w310, w409, w486, w551, w696, w878, w939] BT.lf) [7, w180, w310, w409, w551, w696, w745, w878, w939] BT.lf)))

noncomputable def certTreeRLRRRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w182, w226, w409, w551, w696, w775, w878, w939] BT.lf) [7, w183, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w183, w226, w310, w551, w696, w805, w878, w939] BT.lf)) [7, w184, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w184, w226, w310, w409, w696, w850, w878, w939] BT.lf) [7, w186, w195, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w186, w226, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w187, w195, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w187, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w187, w226, w310, w409, w696, w850, w878, w939] (BT.nd BT.lf [7, w187, w226, w310, w551, w696, w805, w878, w939] BT.lf)) [7, w187, w226, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w187, w226, w409, w551, w696, w775, w878, w939] BT.lf) [7, w187, w310, w409, w486, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRRRL : BT :=
  BT.nd certTreeRLRRRRLL [7, w182, w226, w310, w409, w551, w696, w878, w939] certTreeRLRRRRLR

noncomputable def certTreeRLRRRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w190, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w191, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w192, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w194, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w195, w195, w310, w409, w551, w696, w878, w939] BT.lf) [7, w195, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w195, w226, w310, w409, w551, w696, w896, w939] BT.lf))) [7, w195, w226, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w195, w226, w310, w551, w696, w805, w878, w939] BT.lf) [7, w195, w226, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w195, w226, w409, w551, w696, w775, w878, w939] BT.lf)) [7, w195, w257, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w195, w267, w310, w409, w551, w696, w878, w939] BT.lf) [7, w195, w275, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w195, w294, w310, w409, w551, w696, w878, w939] BT.lf) [7, w195, w310, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w195, w310, w370, w409, w551, w696, w878, w939] BT.lf)) [7, w195, w310, w371, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w195, w310, w375, w409, w551, w696, w878, w939] BT.lf) [7, w195, w310, w382, w409, w551, w696, w878, w939] BT.lf)) [7, w195, w310, w387, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w195, w310, w393, w409, w551, w696, w878, w939] BT.lf) [7, w195, w310, w409, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w195, w310, w409, w475, w551, w696, w878, w939] BT.lf)) [7, w195, w310, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w513, w551, w696, w878, w939] BT.lf) [7, w195, w310, w409, w522, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRLRRRRR : BT :=
  BT.nd certTreeRLRRRRRL [7, w195, w282, w310, w409, w551, w696, w878, w939] certTreeRLRRRRRR

noncomputable def certTreeRLRRRR : BT :=
  BT.nd certTreeRLRRRRL [7, w187, w310, w409, w551, w696, w745, w878, w939] certTreeRLRRRRR

noncomputable def certTreeRLRRR : BT :=
  BT.nd certTreeRLRRRL [7, w176, w226, w310, w409, w551, w696, w878, w939] certTreeRLRRRR

noncomputable def certTreeRLRR : BT :=
  BT.nd certTreeRLRRL [7, w138, w226, w310, w409, w551, w696, w878, w939] certTreeRLRRR

noncomputable def certTreeRLR : BT :=
  BT.nd certTreeRLRL [7, w55, w226, w310, w409, w551, w696, w878, w939] certTreeRLRR

noncomputable def certTreeRL : BT :=
  BT.nd certTreeRLL [6, w310, w745, w805, w850, w878, w939] certTreeRLR

noncomputable def certTreeRRLLLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w540, w551, w696, w878, w939] BT.lf) [7, w195, w310, w409, w551, w551, w696, w878, w939] (BT.nd BT.lf [7, w195, w310, w409, w551, w595, w696, w878, w939] BT.lf)) [7, w195, w310, w409, w551, w596, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w551, w636, w696, w878, w939] BT.lf) [7, w195, w310, w409, w551, w663, w696, w878, w939] (BT.nd BT.lf [7, w195, w310, w409, w551, w679, w696, w878, w939] BT.lf))) [7, w195, w310, w409, w551, w685, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w696, w878, w939] BT.lf) [7, w195, w310, w409, w551, w696, w738, w878, w939] (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w745, w878, w939] BT.lf)) [7, w195, w310, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w805, w878, w939] BT.lf) [7, w195, w310, w409, w551, w696, w850, w878, w939] BT.lf)))

noncomputable def certTreeRRLLLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w878, w878, w939] BT.lf) [7, w195, w310, w409, w551, w696, w878, w896, w939] (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w878, w897, w939] BT.lf)) [7, w195, w310, w409, w551, w696, w878, w906, w939] (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w878, w915, w939] BT.lf) [7, w195, w310, w409, w551, w696, w878, w924, w939] (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w878, w931, w939] BT.lf))) [7, w195, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w878, w939, w939] BT.lf) [7, w195, w310, w409, w551, w696, w878, w939, w953] (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w878, w939, w961] BT.lf)) [7, w195, w310, w409, w551, w696, w878, w939, w968] (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w878, w939, w974] BT.lf) [7, w195, w310, w409, w551, w696, w878, w939, w979] BT.lf)))

noncomputable def certTreeRRLLLLL : BT :=
  BT.nd certTreeRRLLLLLL [7, w195, w310, w409, w551, w696, w872, w878, w939] certTreeRRLLLLLR

noncomputable def certTreeRRLLLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w195, w310, w409, w551, w696, w896, w939] BT.lf) [7, w195, w310, w409, w696, w850, w878, w939] (BT.nd BT.lf [7, w195, w310, w551, w696, w805, w878, w939] BT.lf)) [7, w195, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w195, w409, w551, w696, w775, w878, w939] BT.lf) [7, w205, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w205, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w205, w310, w409, w551, w696, w878, w939, w961] (BT.nd (BT.nd (BT.nd BT.lf [7, w209, w226, w310, w409, w551, w696, w878, w939] BT.lf) [7, w209, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w209, w310, w409, w551, w696, w878, w939, w968] BT.lf)) [7, w213, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w213, w310, w409, w551, w696, w878, w939] BT.lf) [7, w213, w310, w409, w551, w696, w878, w939, w974] BT.lf)))

noncomputable def certTreeRRLLLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w217, w310, w409, w551, w696, w878, w939] BT.lf) [7, w217, w310, w409, w551, w696, w878, w939, w979] (BT.nd BT.lf [7, w221, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w221, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w221, w310, w409, w551, w696, w878, w939, w985] BT.lf) [7, w226, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w226, w310, w409, w696, w850, w878, w939] BT.lf))) [7, w226, w226, w310, w551, w696, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w226, w409, w551, w636, w696, w878, w939] BT.lf) [7, w226, w226, w409, w551, w696, w775, w878, w939] (BT.nd BT.lf [7, w226, w237, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w240, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w242, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w246, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLLLR : BT :=
  BT.nd certTreeRRLLLLRL [7, w217, w226, w310, w409, w551, w696, w878, w939] certTreeRRLLLLRR

noncomputable def certTreeRRLLLL : BT :=
  BT.nd certTreeRRLLLLL [7, w195, w310, w409, w551, w696, w878, w939, w985] certTreeRRLLLLR

noncomputable def certTreeRRLLLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w252, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w253, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w254, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w255, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w256, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w257, w294, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w257, w310, w393, w551, w696, w878, w939] BT.lf))) [7, w226, w257, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w257, w310, w409, w551, w750, w878, w939] BT.lf) [7, w226, w257, w310, w409, w600, w696, w878, w939] (BT.nd BT.lf [7, w226, w257, w310, w409, w696, w850, w878, w939] BT.lf)) [7, w226, w257, w310, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w257, w409, w513, w551, w696, w878, w939] BT.lf) [7, w226, w257, w409, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w263, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w263, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w263, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w264, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w265, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w266, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w267, w310, w409, w551, w696, w878, w939] BT.lf))) [7, w226, w267, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w267, w310, w551, w696, w805, w878, w939] BT.lf) [7, w226, w267, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w226, w267, w409, w551, w696, w775, w878, w939] BT.lf)) [7, w226, w270, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w271, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w273, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLLRL : BT :=
  BT.nd certTreeRRLLLRLL [7, w226, w257, w409, w551, w696, w775, w878, w939] certTreeRRLLLRLR

noncomputable def certTreeRRLLLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w275, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w275, w310, w409, w614, w696, w878, w939] (BT.nd BT.lf [7, w226, w275, w310, w409, w696, w850, w878, w939] BT.lf)) [7, w226, w275, w310, w502, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w275, w310, w551, w696, w805, w878, w939] BT.lf) [7, w226, w275, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w226, w275, w409, w551, w696, w775, w878, w939] BT.lf))) [7, w226, w277, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w278, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w278, w310, w551, w696, w805, w878, w939] (BT.nd BT.lf [7, w226, w280, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w280, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w281, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w282, w294, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w282, w310, w409, w696, w850, w878, w939] BT.lf) [7, w226, w282, w310, w551, w696, w805, w878, w939] (BT.nd BT.lf [7, w226, w282, w409, w513, w551, w696, w878, w939] BT.lf)) [7, w226, w282, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w282, w409, w551, w696, w775, w878, w939] BT.lf) [7, w226, w287, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w287, w409, w551, w696, w878, w897, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w287, w409, w551, w696, w878, w939] BT.lf) [7, w226, w288, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w290, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w292, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w294, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w294, w310, w409, w696, w850, w878, w939] BT.lf)))

noncomputable def certTreeRRLLLRR : BT :=
  BT.nd certTreeRRLLLRRL [7, w226, w282, w310, w409, w551, w696, w878, w939] certTreeRRLLLRRR

noncomputable def certTreeRRLLLR : BT :=
  BT.nd certTreeRRLLLRL [7, w226, w274, w310, w409, w551, w696, w878, w939] certTreeRRLLLRR

noncomputable def certTreeRRLLL : BT :=
  BT.nd certTreeRRLLLL [7, w226, w248, w310, w409, w551, w696, w878, w939] certTreeRRLLLR

noncomputable def certTreeRRLLRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w294, w409, w551, w636, w696, w878, w939] BT.lf) [7, w226, w294, w409, w551, w696, w775, w878, w939] (BT.nd BT.lf [7, w226, w294, w409, w551, w696, w878, w939, w961] BT.lf)) [7, w226, w297, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w299, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w299, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w299, w409, w551, w696, w878, w939, w968] BT.lf))) [7, w226, w301, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w303, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w305, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w305, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w305, w409, w551, w696, w878, w939, w985] (BT.nd (BT.nd BT.lf [7, w226, w310, w310, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w310, w409, w696, w850, w878, w939] BT.lf)))

noncomputable def certTreeRRLLRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w315, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w320, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w322, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w324, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w328, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w332, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w333, w409, w551, w696, w878, w939] BT.lf))) [7, w226, w310, w341, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w345, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w346, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w349, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w353, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w354, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w359, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLRLL : BT :=
  BT.nd certTreeRRLLRLLL [7, w226, w310, w310, w551, w696, w805, w878, w939] certTreeRRLLRLLR

noncomputable def certTreeRRLLRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w365, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w366, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w367, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w368, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w369, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w370, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w371, w409, w551, w696, w878, w939] BT.lf))) [7, w226, w310, w371, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w371, w551, w696, w805, w878, w939] BT.lf) [7, w226, w310, w372, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w373, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w374, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w375, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w375, w409, w551, w781, w878, w939] BT.lf)))

noncomputable def certTreeRRLLRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w375, w551, w696, w805, w878, w939] BT.lf) [7, w226, w310, w378, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w379, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w380, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w381, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w382, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w382, w409, w649, w696, w878, w939] BT.lf))) [7, w226, w310, w382, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w382, w551, w696, w805, w878, w939] BT.lf) [7, w226, w310, w383, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w384, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w385, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w385, w409, w696, w850, w878, w939] BT.lf) [7, w226, w310, w386, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLRLR : BT :=
  BT.nd certTreeRRLLRLRL [7, w226, w310, w375, w409, w696, w850, w878, w939] certTreeRRLLRLRR

noncomputable def certTreeRRLLRL : BT :=
  BT.nd certTreeRRLLRLL [7, w226, w310, w362, w409, w551, w696, w878, w939] certTreeRRLLRLR

noncomputable def certTreeRRLLRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w387, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w387, w409, w696, w850, w878, w939] (BT.nd BT.lf [7, w226, w310, w387, w551, w696, w805, w878, w939] BT.lf)) [7, w226, w310, w389, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w390, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w391, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w392, w409, w551, w696, w878, w939] BT.lf))) [7, w226, w310, w393, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w393, w409, w551, w696, w914, w939] BT.lf) [7, w226, w310, w393, w409, w551, w797, w878, w939] (BT.nd BT.lf [7, w226, w310, w393, w409, w660, w696, w878, w939] BT.lf)) [7, w226, w310, w393, w409, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w393, w551, w663, w696, w878, w939] BT.lf) [7, w226, w310, w393, w551, w696, w805, w878, w939] BT.lf)))

noncomputable def certTreeRRLLRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w398, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w398, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w398, w551, w696, w878, w939, w961] BT.lf)) [7, w226, w310, w400, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w402, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w404, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w404, w551, w696, w878, w939] BT.lf))) [7, w226, w310, w404, w551, w696, w878, w939, w985] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w409, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w409, w696, w850, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w414, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w416, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w418, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w420, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLRRL : BT :=
  BT.nd certTreeRRLLRRLL [7, w226, w310, w396, w409, w551, w696, w878, w939] certTreeRRLLRRLR

noncomputable def certTreeRRLLRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w424, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w428, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w429, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w435, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w444, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w448, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w453, w551, w696, w878, w939] BT.lf))) [7, w226, w310, w409, w458, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w462, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w466, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w468, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w471, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w472, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w475, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w486, w696, w850, w878, w939] BT.lf) [7, w226, w310, w409, w488, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w492, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w495, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w496, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w499, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w502, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w504, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w506, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w507, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w508, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w509, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w510, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLLRRR : BT :=
  BT.nd certTreeRRLLRRRL [7, w226, w310, w409, w486, w551, w696, w878, w939] certTreeRRLLRRRR

noncomputable def certTreeRRLLRR : BT :=
  BT.nd certTreeRRLLRRL [7, w226, w310, w409, w422, w551, w696, w878, w939] certTreeRRLLRRR

noncomputable def certTreeRRLLR : BT :=
  BT.nd certTreeRRLLRL [7, w226, w310, w387, w393, w551, w696, w878, w939] certTreeRRLLRR

noncomputable def certTreeRRLL : BT :=
  BT.nd certTreeRRLLL [7, w226, w294, w310, w551, w696, w805, w878, w939] certTreeRRLLR

noncomputable def certTreeRRLRLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w513, w696, w850, w878, w939] BT.lf) [7, w226, w310, w409, w519, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w520, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w521, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w522, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w522, w696, w850, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w523, w551, w696, w878, w939] BT.lf))) [7, w226, w310, w409, w524, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w525, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w526, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w527, w540, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w527, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w527, w551, w696, w878, w973] BT.lf) [7, w226, w310, w409, w527, w551, w696, w939, w985] BT.lf)))

noncomputable def certTreeRRLRLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w527, w636, w696, w878, w939] BT.lf) [7, w226, w310, w409, w527, w663, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w527, w696, w850, w878, w939] BT.lf)) [7, w226, w310, w409, w533, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w533, w696, w878, w897, w939] BT.lf) [7, w226, w310, w409, w533, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w534, w551, w696, w878, w939] BT.lf))) [7, w226, w310, w409, w536, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w538, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w540, w551, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w540, w696, w850, w878, w939] BT.lf)) [7, w226, w310, w409, w542, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w543, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w544, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLRLLL : BT :=
  BT.nd certTreeRRLRLLLL [7, w226, w310, w409, w527, w551, w836, w878, w939] certTreeRRLRLLLR

noncomputable def certTreeRRLRLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w546, w551, w696, w878, w939] BT.lf) [7, w226, w310, w409, w546, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w546, w696, w878, w939, w985] BT.lf)) [7, w226, w310, w409, w551, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w554, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w559, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w561, w696, w878, w939] BT.lf))) [7, w226, w310, w409, w551, w563, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w565, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w567, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w571, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w574, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w575, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w580, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLRLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w585, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w589, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w591, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w593, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w594, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w595, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w596, w696, w878, w939] BT.lf))) [7, w226, w310, w409, w551, w600, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w604, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w608, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w614, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w616, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w619, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w622, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLRLLR : BT :=
  BT.nd certTreeRRLRLLRL [7, w226, w310, w409, w551, w584, w696, w878, w939] certTreeRRLRLLRR

noncomputable def certTreeRRLRLL : BT :=
  BT.nd certTreeRRLRLLL [7, w226, w310, w409, w545, w551, w696, w878, w939] certTreeRRLRLLR

noncomputable def certTreeRRLRLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w626, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w630, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w636, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w641, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w642, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w645, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w649, w696, w878, w939] BT.lf))) [7, w226, w310, w409, w551, w651, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w653, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w656, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w658, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w659, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w660, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w663, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLRLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w677, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w678, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w679, w685, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w679, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w679, w696, w878, w978] BT.lf) [7, w226, w310, w409, w551, w679, w805, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w681, w696, w878, w939] BT.lf))) [7, w226, w310, w409, w551, w682, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w683, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w684, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w685, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w685, w696, w930, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w685, w850, w878, w939] BT.lf) [7, w226, w310, w409, w551, w687, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRLRLRL : BT :=
  BT.nd certTreeRRLRLRLL [7, w226, w310, w409, w551, w670, w696, w878, w939] certTreeRRLRLRLR

noncomputable def certTreeRRLRLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w689, w696, w878, w939] BT.lf) [7, w226, w310, w409, w551, w690, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w691, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w691, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w691, w878, w939, w985] BT.lf) [7, w226, w310, w409, w551, w696, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w699, w878, w939] BT.lf))) [7, w226, w310, w409, w551, w696, w701, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w703, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w705, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w706, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w707, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w711, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w714, w878, w939] BT.lf)))

noncomputable def certTreeRRLRLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w721, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w725, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w729, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w730, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w731, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w738, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w750, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w754, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w755, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w758, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w762, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w764, w878, w939] BT.lf)))

noncomputable def certTreeRRLRLRR : BT :=
  BT.nd certTreeRRLRLRRL [7, w226, w310, w409, w551, w696, w717, w878, w939] certTreeRRLRLRRR

noncomputable def certTreeRRLRLR : BT :=
  BT.nd certTreeRRLRLRL [7, w226, w310, w409, w551, w688, w696, w878, w939] certTreeRRLRLRR

noncomputable def certTreeRRLRL : BT :=
  BT.nd certTreeRRLRLL [7, w226, w310, w409, w551, w625, w696, w878, w939] certTreeRRLRLR

noncomputable def certTreeRRLRRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w770, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w775, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w778, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w781, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w783, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w785, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w790, w878, w939] BT.lf))) [7, w226, w310, w409, w551, w696, w791, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w793, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w797, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w805, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w823, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w827, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w828, w878, w939] BT.lf)))

noncomputable def certTreeRRLRRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w836, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w841, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w842, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w846, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w850, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w853, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w863, w878, w939] BT.lf))) [7, w226, w310, w409, w551, w696, w871, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w872, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w873, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w874, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w875, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w876, w878, w939] BT.lf) [7, w226, w310, w409, w551, w696, w877, w878, w939] BT.lf)))

noncomputable def certTreeRRLRRLL : BT :=
  BT.nd certTreeRRLRRLLL [7, w226, w310, w409, w551, w696, w831, w878, w939] certTreeRRLRRLLR

noncomputable def certTreeRRLRRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w879, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w880, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w882, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w883, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w884, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w885, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w887, w939] BT.lf))) [7, w226, w310, w409, w551, w696, w878, w889, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w891, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w893, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w894, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w895, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w896, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w897, w939] BT.lf)))

noncomputable def certTreeRRLRRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w900, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w902, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w903, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w904, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w905, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w906, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w907, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w909, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w911, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w912, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w913, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w914, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w915, w939] BT.lf)))

noncomputable def certTreeRRLRRLR : BT :=
  BT.nd certTreeRRLRRLRL [7, w226, w310, w409, w551, w696, w878, w899, w939] certTreeRRLRRLRR

noncomputable def certTreeRRLRRL : BT :=
  BT.nd certTreeRRLRRLL [7, w226, w310, w409, w551, w696, w878, w878, w939] certTreeRRLRRLR

noncomputable def certTreeRRLRRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w918, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w920, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w921, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w922, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w923, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w924, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w925, w939] BT.lf))) [7, w226, w310, w409, w551, w696, w878, w926, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w927, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w928, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w929, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w930, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w931, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w933, w939] BT.lf)))

noncomputable def certTreeRRLRRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w936, w939] BT.lf) [7, w226, w310, w409, w551, w696, w878, w938, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w939, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w940] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w941] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w942] BT.lf))) [7, w226, w310, w409, w551, w696, w878, w939, w943] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w944] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w945] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w946] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w939, w947] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w949] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w951] BT.lf)))

noncomputable def certTreeRRLRRRL : BT :=
  BT.nd certTreeRRLRRRLL [7, w226, w310, w409, w551, w696, w878, w934, w939] certTreeRRLRRRLR

noncomputable def certTreeRRLRRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w953] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w955] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w957] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w939, w959] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w960] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w961] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w962] BT.lf))) [7, w226, w310, w409, w551, w696, w878, w939, w964] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w966] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w967] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w968] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w939, w969] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w970] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w972] BT.lf)))

noncomputable def certTreeRRLRRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w974] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w975] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w976] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w939, w977] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w978] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w979] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w939, w980] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w981] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w982] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w984] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w939, w985] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w986] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w987] BT.lf)))

noncomputable def certTreeRRLRRRR : BT :=
  BT.nd certTreeRRLRRRRL [7, w226, w310, w409, w551, w696, w878, w939, w973] certTreeRRLRRRRR

noncomputable def certTreeRRLRRR : BT :=
  BT.nd certTreeRRLRRRL [7, w226, w310, w409, w551, w696, w878, w939, w952] certTreeRRLRRRR

noncomputable def certTreeRRLRR : BT :=
  BT.nd certTreeRRLRRL [7, w226, w310, w409, w551, w696, w878, w917, w939] certTreeRRLRRR

noncomputable def certTreeRRLR : BT :=
  BT.nd certTreeRRLRL [7, w226, w310, w409, w551, w696, w765, w878, w939] certTreeRRLRR

noncomputable def certTreeRRL : BT :=
  BT.nd certTreeRRLL [7, w226, w310, w409, w513, w551, w696, w878, w939] certTreeRRLR

noncomputable def certTreeRRRLLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w989] BT.lf) [7, w226, w310, w409, w551, w696, w878, w939, w990] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w939, w991] BT.lf)) [7, w226, w310, w409, w551, w696, w878, w973] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w974, w985] BT.lf) [7, w226, w310, w409, w551, w696, w878, w978] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w878, w979, w985] BT.lf))) [7, w226, w310, w409, w551, w696, w896, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w897, w939, w985] BT.lf) [7, w226, w310, w409, w551, w696, w914, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w915, w939, w985] BT.lf)) [7, w226, w310, w409, w551, w696, w930, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w696, w931, w939, w985] BT.lf) [7, w226, w310, w409, w551, w717, w878, w939] BT.lf)))

noncomputable def certTreeRRRLLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w750, w878, w939] BT.lf) [7, w226, w310, w409, w551, w775, w805, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w551, w781, w878, w939] BT.lf)) [7, w226, w310, w409, w551, w797, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w551, w805, w850, w878, w939] BT.lf) [7, w226, w310, w409, w551, w805, w878, w939, w979] (BT.nd BT.lf [7, w226, w310, w409, w551, w836, w878, w939] BT.lf))) [7, w226, w310, w409, w551, w850, w878, w931, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w584, w696, w878, w939] BT.lf) [7, w226, w310, w409, w596, w696, w850, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w600, w696, w878, w939] BT.lf)) [7, w226, w310, w409, w614, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w636, w663, w696, w878, w939] BT.lf) [7, w226, w310, w409, w636, w696, w850, w878, w939] BT.lf)))

noncomputable def certTreeRRRLLLL : BT :=
  BT.nd certTreeRRRLLLLL [7, w226, w310, w409, w551, w745, w850, w878, w939] certTreeRRRLLLLR

noncomputable def certTreeRRRLLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w660, w696, w878, w939] BT.lf) [7, w226, w310, w409, w663, w696, w850, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w663, w696, w878, w939, w974] BT.lf)) [7, w226, w310, w409, w679, w696, w831, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w679, w696, w850, w878, w939] BT.lf) [7, w226, w310, w409, w685, w696, w842, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w685, w696, w850, w878, w939] BT.lf))) [7, w226, w310, w409, w685, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w696, w696, w850, w878, w939] BT.lf) [7, w226, w310, w409, w696, w703, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w696, w745, w850, w878, w939] BT.lf)) [7, w226, w310, w409, w696, w775, w850, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w696, w805, w850, w878, w939] BT.lf) [7, w226, w310, w409, w696, w828, w850, w878, w939] BT.lf)))

noncomputable def certTreeRRRLLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w696, w841, w850, w878, w939] BT.lf) [7, w226, w310, w409, w696, w842, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w850, w878, w939] BT.lf)) [7, w226, w310, w409, w696, w850, w853, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w863, w878, w939] BT.lf) [7, w226, w310, w409, w696, w850, w871, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w872, w878, w939] BT.lf))) [7, w226, w310, w409, w696, w850, w878, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w878, w897, w939] BT.lf) [7, w226, w310, w409, w696, w850, w878, w906, w939] (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w878, w915, w939] BT.lf)) [7, w226, w310, w409, w696, w850, w878, w924, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w878, w931, w939] BT.lf) [7, w226, w310, w409, w696, w850, w878, w938, w939] BT.lf)))

noncomputable def certTreeRRRLLLR : BT :=
  BT.nd certTreeRRRLLLRL [7, w226, w310, w409, w696, w831, w878, w939] certTreeRRRLLLRR

noncomputable def certTreeRRRLLL : BT :=
  BT.nd certTreeRRRLLLL [7, w226, w310, w409, w649, w696, w878, w939] certTreeRRRLLLR

noncomputable def certTreeRRRLLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w878, w939, w939] BT.lf) [7, w226, w310, w409, w696, w850, w878, w939, w953] (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w878, w939, w961] BT.lf)) [7, w226, w310, w409, w696, w850, w878, w939, w968] (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w878, w939, w974] BT.lf) [7, w226, w310, w409, w696, w850, w878, w939, w979] (BT.nd BT.lf [7, w226, w310, w409, w696, w850, w878, w939, w984] BT.lf))) [7, w226, w310, w409, w696, w850, w878, w939, w985] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w409, w745, w850, w878, w939] BT.lf) [7, w226, w310, w409, w805, w850, w878, w939] (BT.nd BT.lf [7, w226, w310, w409, w850, w878, w931, w939] BT.lf)) [7, w226, w310, w444, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w458, w551, w696, w878, w939] BT.lf) [7, w226, w310, w486, w551, w663, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRLLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w502, w551, w696, w878, w939] BT.lf) [7, w226, w310, w513, w551, w696, w805, w878, w939] (BT.nd BT.lf [7, w226, w310, w522, w551, w645, w696, w878, w939] BT.lf)) [7, w226, w310, w522, w551, w696, w805, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w525, w551, w696, w805, w878, w939] BT.lf) [7, w226, w310, w527, w551, w653, w696, w878, w939] (BT.nd BT.lf [7, w226, w310, w527, w551, w696, w805, w878, w939] BT.lf))) [7, w226, w310, w540, w551, w696, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w551, w696, w805, w878, w939] BT.lf) [7, w226, w310, w551, w596, w696, w805, w878, w939] (BT.nd BT.lf [7, w226, w310, w551, w636, w696, w805, w878, w939] BT.lf)) [7, w226, w310, w551, w645, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w653, w696, w878, w939] BT.lf) [7, w226, w310, w551, w663, w696, w805, w878, w939] BT.lf)))

noncomputable def certTreeRRRLLRL : BT :=
  BT.nd certTreeRRRLLRLL [7, w226, w310, w486, w551, w696, w805, w878, w939] certTreeRRRLLRLR

noncomputable def certTreeRRRLLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w679, w696, w785, w878, w939] BT.lf) [7, w226, w310, w551, w679, w696, w805, w878, w939] (BT.nd BT.lf [7, w226, w310, w551, w679, w805, w878, w939] BT.lf)) [7, w226, w310, w551, w685, w696, w793, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w685, w696, w805, w878, w939] BT.lf) [7, w226, w310, w551, w696, w696, w805, w878, w939] (BT.nd BT.lf [7, w226, w310, w551, w696, w705, w878, w939] BT.lf))) [7, w226, w310, w551, w696, w745, w805, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w696, w775, w805, w878, w939] BT.lf) [7, w226, w310, w551, w696, w783, w805, w878, w939] (BT.nd BT.lf [7, w226, w310, w551, w696, w785, w878, w939] BT.lf)) [7, w226, w310, w551, w696, w791, w805, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w696, w793, w878, w939] BT.lf) [7, w226, w310, w551, w696, w805, w805, w878, w939] BT.lf)))

noncomputable def certTreeRRRLLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w827, w878, w939] BT.lf) [7, w226, w310, w551, w696, w805, w850, w878, w939] (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w871, w878, w939] BT.lf)) [7, w226, w310, w551, w696, w805, w872, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w878, w878, w939] BT.lf) [7, w226, w310, w551, w696, w805, w878, w897, w939] BT.lf)) [7, w226, w310, w551, w696, w805, w878, w906, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w878, w915, w939] BT.lf) [7, w226, w310, w551, w696, w805, w878, w924, w939] (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w878, w931, w939] BT.lf)) [7, w226, w310, w551, w696, w805, w878, w936, w939] (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w878, w939] BT.lf) [7, w226, w310, w551, w696, w805, w878, w939, w939] BT.lf)))

noncomputable def certTreeRRRLLRR : BT :=
  BT.nd certTreeRRRLLRRL [7, w226, w310, w551, w696, w805, w823, w878, w939] certTreeRRRLLRRR

noncomputable def certTreeRRRLLR : BT :=
  BT.nd certTreeRRRLLRL [7, w226, w310, w551, w663, w696, w878, w915, w939] certTreeRRRLLRR

noncomputable def certTreeRRRLL : BT :=
  BT.nd certTreeRRRLLL [7, w226, w310, w409, w696, w850, w878, w939] certTreeRRRLLR

noncomputable def certTreeRRRLRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w878, w939, w961] BT.lf) [7, w226, w310, w551, w696, w805, w878, w939, w968] (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w878, w939, w974] BT.lf)) [7, w226, w310, w551, w696, w805, w878, w939, w979] (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w696, w805, w878, w939, w982] BT.lf) [7, w226, w310, w551, w696, w805, w878, w939, w985] (BT.nd BT.lf [7, w226, w310, w551, w775, w805, w878, w939] BT.lf))) [7, w226, w310, w551, w805, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w310, w551, w805, w878, w939, w979] BT.lf) [7, w226, w310, w696, w805, w850, w878, w939] (BT.nd BT.lf [7, w226, w310, w805, w850, w878, w939] BT.lf)) [7, w226, w353, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w362, w409, w551, w696, w878, w939] BT.lf) [7, w226, w371, w409, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRLRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w375, w409, w492, w551, w696, w878, w939] BT.lf) [7, w226, w375, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w226, w375, w409, w551, w696, w775, w878, w939] BT.lf)) [7, w226, w379, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w382, w409, w499, w551, w696, w878, w939] BT.lf) [7, w226, w382, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w226, w382, w409, w551, w696, w775, w878, w939] BT.lf))) [7, w226, w384, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w387, w409, w551, w636, w696, w878, w939] BT.lf) [7, w226, w387, w409, w551, w696, w775, w878, w939] (BT.nd BT.lf [7, w226, w393, w409, w509, w551, w696, w878, w939] BT.lf)) [7, w226, w393, w409, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w393, w409, w551, w696, w775, w878, w939] BT.lf) [7, w226, w409, w409, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRLRLL : BT :=
  BT.nd certTreeRRRLRLLL [7, w226, w371, w409, w551, w696, w775, w878, w939] certTreeRRRLRLLR

noncomputable def certTreeRRRLRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w486, w551, w636, w696, w878, w939] BT.lf) [7, w226, w409, w486, w551, w696, w775, w878, w939] (BT.nd BT.lf [7, w226, w409, w492, w551, w696, w878, w939] BT.lf)) [7, w226, w409, w499, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w509, w551, w696, w878, w939] BT.lf) [7, w226, w409, w513, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w226, w409, w513, w551, w696, w775, w878, w939] BT.lf))) [7, w226, w409, w513, w551, w696, w878, w939, w961] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w522, w551, w608, w696, w878, w939] BT.lf) [7, w226, w409, w522, w551, w636, w696, w878, w939] (BT.nd BT.lf [7, w226, w409, w522, w551, w696, w775, w878, w939] BT.lf)) [7, w226, w409, w524, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w527, w551, w619, w696, w878, w939] BT.lf) [7, w226, w409, w527, w551, w636, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRLRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w527, w636, w696, w878, w939] BT.lf) [7, w226, w409, w540, w551, w626, w696, w878, w939] (BT.nd BT.lf [7, w226, w409, w540, w551, w636, w696, w878, w939] BT.lf)) [7, w226, w409, w540, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w551, w636, w696, w878, w939] BT.lf) [7, w226, w409, w551, w551, w696, w775, w878, w939] BT.lf)) [7, w226, w409, w551, w565, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w596, w636, w696, w878, w939] BT.lf) [7, w226, w409, w551, w596, w696, w775, w878, w939] (BT.nd BT.lf [7, w226, w409, w551, w604, w636, w696, w878, w939] BT.lf)) [7, w226, w409, w551, w608, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w616, w636, w696, w878, w939] BT.lf) [7, w226, w409, w551, w619, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRLRLR : BT :=
  BT.nd certTreeRRRLRLRL [7, w226, w409, w527, w551, w696, w775, w878, w939] certTreeRRRLRLRR

noncomputable def certTreeRRRLRL : BT :=
  BT.nd certTreeRRRLRLL [7, w226, w409, w409, w551, w696, w775, w878, w939] certTreeRRRLRLR

noncomputable def certTreeRRRLRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w626, w696, w878, w939] BT.lf) [7, w226, w409, w551, w636, w636, w696, w878, w939] (BT.nd BT.lf [7, w226, w409, w551, w636, w641, w696, w878, w939] BT.lf)) [7, w226, w409, w551, w636, w663, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w636, w677, w696, w878, w939] BT.lf) [7, w226, w409, w551, w636, w679, w696, w878, w939] (BT.nd BT.lf [7, w226, w409, w551, w636, w685, w696, w878, w939] BT.lf))) [7, w226, w409, w551, w636, w696, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w745, w878, w939] BT.lf) [7, w226, w409, w551, w636, w696, w775, w878, w939] (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w805, w878, w939] BT.lf)) [7, w226, w409, w551, w636, w696, w850, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w863, w878, w939] BT.lf) [7, w226, w409, w551, w636, w696, w872, w878, w939] BT.lf)))

noncomputable def certTreeRRRLRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w878, w897, w939] BT.lf) [7, w226, w409, w551, w636, w696, w878, w906, w939] (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w878, w915, w939] BT.lf)) [7, w226, w409, w551, w636, w696, w878, w924, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w878, w926, w939] BT.lf) [7, w226, w409, w551, w636, w696, w878, w931, w939] (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w878, w939] BT.lf))) [7, w226, w409, w551, w636, w696, w878, w939, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w878, w939, w953] BT.lf) [7, w226, w409, w551, w636, w696, w878, w939, w961] (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w878, w939, w968] BT.lf)) [7, w226, w409, w551, w636, w696, w878, w939, w974] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w636, w696, w878, w939, w976] BT.lf) [7, w226, w409, w551, w636, w696, w878, w939, w979] BT.lf)))

noncomputable def certTreeRRRLRRL : BT :=
  BT.nd certTreeRRRLRRLL [7, w226, w409, w551, w636, w696, w878, w878, w939] certTreeRRRLRRLR

noncomputable def certTreeRRRLRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w663, w696, w775, w878, w939] BT.lf) [7, w226, w409, w551, w679, w696, w758, w878, w939] (BT.nd BT.lf [7, w226, w409, w551, w679, w696, w775, w878, w939] BT.lf)) [7, w226, w409, w551, w685, w696, w765, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w685, w696, w775, w878, w939] BT.lf) [7, w226, w409, w551, w696, w696, w775, w878, w939] (BT.nd BT.lf [7, w226, w409, w551, w696, w706, w878, w939] BT.lf))) [7, w226, w409, w551, w696, w745, w775, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w696, w755, w775, w878, w939] BT.lf) [7, w226, w409, w551, w696, w758, w878, w939] (BT.nd BT.lf [7, w226, w409, w551, w696, w764, w775, w878, w939] BT.lf)) [7, w226, w409, w551, w696, w765, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w775, w878, w939] BT.lf) [7, w226, w409, w551, w696, w775, w778, w878, w939] BT.lf)))

noncomputable def certTreeRRRLRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w827, w878, w939] BT.lf) [7, w226, w409, w551, w696, w775, w850, w878, w939] (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w863, w878, w939] BT.lf)) [7, w226, w409, w551, w696, w775, w872, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w878, w878, w939] BT.lf) [7, w226, w409, w551, w696, w775, w878, w897, w939] BT.lf)) [7, w226, w409, w551, w696, w775, w878, w906, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w878, w915, w939] BT.lf) [7, w226, w409, w551, w696, w775, w878, w924, w939] (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w878, w931, w939] BT.lf)) [7, w226, w409, w551, w696, w775, w878, w934, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w878, w939] BT.lf) [7, w226, w409, w551, w696, w775, w878, w939, w939] BT.lf)))

noncomputable def certTreeRRRLRRR : BT :=
  BT.nd certTreeRRRLRRRL [7, w226, w409, w551, w696, w775, w805, w878, w939] certTreeRRRLRRRR

noncomputable def certTreeRRRLRR : BT :=
  BT.nd certTreeRRRLRRL [7, w226, w409, w551, w636, w696, w878, w939, w985] certTreeRRRLRRR

noncomputable def certTreeRRRLR : BT :=
  BT.nd certTreeRRRLRL [7, w226, w409, w551, w625, w636, w696, w878, w939] certTreeRRRLRR

noncomputable def certTreeRRRL : BT :=
  BT.nd certTreeRRRLL [7, w226, w310, w551, w696, w805, w878, w939, w953] certTreeRRRLR

noncomputable def certTreeRRRRLLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w878, w939, w961] BT.lf) [7, w226, w409, w551, w696, w775, w878, w939, w968] (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w878, w939, w974] BT.lf)) [7, w226, w409, w551, w696, w775, w878, w939, w979] (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w696, w775, w878, w939, w981] BT.lf) [7, w226, w409, w551, w696, w775, w878, w939, w985] (BT.nd BT.lf [7, w226, w409, w551, w696, w850, w863, w878, w939] BT.lf))) [7, w226, w409, w551, w696, w863, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w409, w551, w775, w805, w878, w939] BT.lf) [7, w226, w409, w636, w663, w696, w878, w939] (BT.nd BT.lf [7, w226, w409, w636, w696, w850, w878, w939] BT.lf)) [7, w226, w409, w696, w775, w850, w878, w939] (BT.nd (BT.nd BT.lf [7, w226, w409, w696, w850, w863, w878, w939] BT.lf) [7, w226, w551, w636, w696, w805, w878, w939] BT.lf)))

noncomputable def certTreeRRRRLLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w226, w551, w775, w805, w878, w939] BT.lf) [7, w237, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w257, w310, w341, w409, w551, w696, w878, w939] BT.lf)) [7, w257, w310, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w257, w310, w409, w551, w696, w745, w878, w939] BT.lf) [7, w263, w310, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [7, w263, w409, w486, w551, w696, w878, w939] BT.lf))) [7, w267, w310, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w267, w310, w409, w551, w696, w745, w878, w939] BT.lf) [7, w275, w310, w359, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w275, w310, w409, w486, w551, w696, w878, w939] BT.lf)) [7, w275, w310, w409, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [7, w277, w310, w409, w551, w696, w745, w878, w939] BT.lf) [7, w282, w310, w409, w486, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRRLLL : BT :=
  BT.nd certTreeRRRRLLLL [7, w226, w551, w696, w775, w805, w878, w939] certTreeRRRRLLLR

noncomputable def certTreeRRRRLLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w294, w310, w409, w486, w551, w696, w878, w939] BT.lf) [7, w294, w310, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [7, w310, w310, w409, w486, w551, w696, w878, w939] BT.lf)) [7, w310, w310, w409, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w341, w409, w551, w696, w878, w939] BT.lf) [7, w310, w359, w409, w551, w696, w878, w939] (BT.nd BT.lf [7, w310, w371, w409, w486, w551, w696, w878, w939] BT.lf))) [7, w310, w371, w409, w551, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w375, w409, w435, w551, w696, w878, w939] BT.lf) [7, w310, w375, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [7, w310, w375, w409, w551, w696, w745, w878, w939] BT.lf)) [7, w310, w382, w409, w453, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w382, w409, w486, w551, w696, w878, w939] BT.lf) [7, w310, w382, w409, w551, w696, w745, w878, w939] BT.lf)))

noncomputable def certTreeRRRRLLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w387, w409, w466, w551, w696, w878, w939] BT.lf) [7, w310, w387, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [7, w310, w387, w409, w551, w696, w745, w878, w939] BT.lf)) [7, w310, w393, w409, w472, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w393, w409, w486, w551, w696, w878, w939] BT.lf) [7, w310, w393, w409, w551, w696, w745, w878, w939] (BT.nd BT.lf [7, w310, w409, w409, w486, w551, w696, w878, w939] BT.lf))) [7, w310, w409, w409, w551, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w424, w551, w696, w878, w939] BT.lf) [7, w310, w409, w429, w486, w551, w696, w878, w939] (BT.nd BT.lf [7, w310, w409, w435, w551, w696, w878, w939] BT.lf)) [7, w310, w409, w448, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w453, w551, w696, w878, w939] BT.lf) [7, w310, w409, w462, w486, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRRLLR : BT :=
  BT.nd certTreeRRRRLLRL [7, w310, w383, w409, w551, w696, w745, w878, w939] certTreeRRRRLLRR

noncomputable def certTreeRRRRLL : BT :=
  BT.nd certTreeRRRRLLL [7, w282, w310, w409, w551, w696, w745, w878, w939] certTreeRRRRLLR

noncomputable def certTreeRRRRLRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w471, w486, w551, w696, w878, w939] BT.lf) [7, w310, w409, w471, w551, w696, w878, w939] (BT.nd BT.lf [7, w310, w409, w472, w551, w696, w878, w939] BT.lf)) [7, w310, w409, w475, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w486, w551, w696, w878, w939] BT.lf) [7, w310, w409, w486, w513, w551, w696, w878, w939] (BT.nd BT.lf [7, w310, w409, w486, w519, w551, w696, w878, w939] BT.lf))) [7, w310, w409, w486, w522, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w527, w551, w696, w878, w939] BT.lf) [7, w310, w409, w486, w540, w551, w696, w878, w939] (BT.nd BT.lf [7, w310, w409, w486, w551, w551, w696, w878, w939] BT.lf)) [7, w310, w409, w486, w551, w596, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w551, w636, w696, w878, w939] BT.lf) [7, w310, w409, w486, w551, w663, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRRLRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w551, w679, w696, w878, w939] BT.lf) [7, w310, w409, w486, w551, w685, w696, w878, w939] (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w696, w878, w939] BT.lf)) [7, w310, w409, w486, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w775, w878, w939] BT.lf) [7, w310, w409, w486, w551, w696, w805, w878, w939] (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w823, w878, w939] BT.lf))) [7, w310, w409, w486, w551, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w872, w878, w939] BT.lf) [7, w310, w409, w486, w551, w696, w878, w878, w939] (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w878, w897, w939] BT.lf)) [7, w310, w409, w486, w551, w696, w878, w906, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w878, w915, w939] BT.lf) [7, w310, w409, w486, w551, w696, w878, w917, w939] BT.lf)))

noncomputable def certTreeRRRRLRL : BT :=
  BT.nd certTreeRRRRLRLL [7, w310, w409, w486, w551, w670, w696, w878, w939] certTreeRRRRLRLR

noncomputable def certTreeRRRRLRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w878, w931, w939] BT.lf) [7, w310, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w878, w939, w939] BT.lf)) [7, w310, w409, w486, w551, w696, w878, w939, w953] (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w878, w939, w961] BT.lf) [7, w310, w409, w486, w551, w696, w878, w939, w968] (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w878, w939, w969] BT.lf))) [7, w310, w409, w486, w551, w696, w878, w939, w974] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w486, w551, w696, w878, w939, w979] BT.lf) [7, w310, w409, w486, w551, w696, w878, w939, w985] (BT.nd BT.lf [7, w310, w409, w486, w696, w850, w878, w939] BT.lf)) [7, w310, w409, w513, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w522, w551, w580, w696, w878, w939] BT.lf) [7, w310, w409, w522, w551, w696, w745, w878, w939] BT.lf)))

noncomputable def certTreeRRRRLRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w527, w551, w589, w696, w878, w939] BT.lf) [7, w310, w409, w527, w551, w696, w745, w878, w939] (BT.nd BT.lf [7, w310, w409, w540, w551, w696, w745, w878, w939] BT.lf)) [7, w310, w409, w551, w551, w696, w745, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w580, w696, w878, w939] BT.lf) [7, w310, w409, w551, w589, w696, w878, w939] BT.lf)) [7, w310, w409, w551, w596, w696, w745, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w596, w696, w878, w897, w939] BT.lf) [7, w310, w409, w551, w636, w696, w745, w878, w939] (BT.nd BT.lf [7, w310, w409, w551, w663, w696, w745, w878, w939] BT.lf)) [7, w310, w409, w551, w679, w696, w725, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w679, w696, w745, w878, w939] BT.lf) [7, w310, w409, w551, w685, w696, w731, w878, w939] BT.lf)))

noncomputable def certTreeRRRRLRR : BT :=
  BT.nd certTreeRRRRLRRL [7, w310, w409, w523, w551, w696, w745, w878, w939] certTreeRRRRLRRR

noncomputable def certTreeRRRRLR : BT :=
  BT.nd certTreeRRRRLRL [7, w310, w409, w486, w551, w696, w878, w924, w939] certTreeRRRRLRR

noncomputable def certTreeRRRRL : BT :=
  BT.nd certTreeRRRRLL [7, w310, w409, w466, w551, w696, w878, w939] certTreeRRRRLR

noncomputable def certTreeRRRRRLLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w696, w745, w878, w939] BT.lf) [7, w310, w409, w551, w696, w707, w878, w939] (BT.nd BT.lf [7, w310, w409, w551, w696, w721, w745, w878, w939] BT.lf)) [7, w310, w409, w551, w696, w725, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w730, w745, w878, w939] BT.lf) [7, w310, w409, w551, w696, w730, w878, w939] (BT.nd BT.lf [7, w310, w409, w551, w696, w731, w878, w939] BT.lf))) [7, w310, w409, w551, w696, w738, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w745, w878, w939] BT.lf) [7, w310, w409, w551, w696, w745, w775, w878, w939] (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w778, w878, w939] BT.lf)) [7, w310, w409, w551, w696, w745, w805, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w823, w878, w939] BT.lf) [7, w310, w409, w551, w696, w745, w850, w878, w939] BT.lf)))

noncomputable def certTreeRRRRRLLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w872, w878, w939] BT.lf) [7, w310, w409, w551, w696, w745, w878, w878, w939] (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w878, w897, w939] BT.lf)) [7, w310, w409, w551, w696, w745, w878, w906, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w878, w915, w939] BT.lf) [7, w310, w409, w551, w696, w745, w878, w924, w939] (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w878, w931, w939] BT.lf))) [7, w310, w409, w551, w696, w745, w878, w933, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w878, w939] BT.lf) [7, w310, w409, w551, w696, w745, w878, w939, w939] (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w878, w939, w953] BT.lf)) [7, w310, w409, w551, w696, w745, w878, w939, w961] (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w878, w939, w968] BT.lf) [7, w310, w409, w551, w696, w745, w878, w939, w974] BT.lf)))

noncomputable def certTreeRRRRRLL : BT :=
  BT.nd certTreeRRRRRLLL [7, w310, w409, w551, w696, w745, w853, w878, w939] certTreeRRRRRLLR

noncomputable def certTreeRRRRRLRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w696, w745, w878, w939, w980] BT.lf) [7, w310, w409, w551, w696, w745, w878, w939, w985] (BT.nd BT.lf [7, w310, w409, w551, w696, w805, w823, w878, w939] BT.lf)) [7, w310, w409, w551, w696, w823, w878, w939] (BT.nd (BT.nd BT.lf [7, w310, w409, w551, w745, w850, w878, w939] BT.lf) [7, w310, w409, w696, w745, w850, w878, w939] (BT.nd BT.lf [7, w310, w409, w745, w850, w878, w939] BT.lf))) [7, w310, w486, w551, w663, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [7, w310, w486, w551, w696, w805, w878, w939] BT.lf) [7, w310, w551, w696, w745, w805, w878, w939] (BT.nd BT.lf [7, w310, w551, w696, w805, w823, w878, w939] BT.lf)) [7, w409, w486, w551, w636, w696, w878, w939] (BT.nd (BT.nd BT.lf [7, w409, w486, w551, w696, w775, w878, w939] BT.lf) [7, w409, w551, w636, w696, w745, w878, w939] BT.lf)))

noncomputable def certTreeRRRRRLRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w13, w226, w310, w409, w551, w696, w878] BT.lf) [8, w13, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [8, w25, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [8, w25, w226, w310, w409, w551, w696, w939] (BT.nd (BT.nd BT.lf [8, w51, w226, w310, w409, w551, w696, w878, w939] BT.lf) [8, w51, w226, w310, w409, w551, w878, w939] BT.lf)) [8, w73, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [8, w73, w226, w310, w409, w696, w878, w939] BT.lf) [8, w99, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [8, w99, w226, w310, w551, w696, w878, w939] BT.lf)) [8, w116, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [8, w116, w226, w409, w551, w696, w878, w939] BT.lf) [8, w136, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRRRLR : BT :=
  BT.nd certTreeRRRRRLRL [7, w409, w551, w696, w745, w775, w878, w939] certTreeRRRRRLRR

noncomputable def certTreeRRRRRL : BT :=
  BT.nd certTreeRRRRRLL [7, w310, w409, w551, w696, w745, w878, w939, w979] certTreeRRRRRLR

noncomputable def certTreeRRRRRRLL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w149, w226, w310, w409, w551, w696, w878, w939] BT.lf) [8, w160, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [8, w167, w226, w310, w409, w551, w696, w878, w939] BT.lf)) [8, w180, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [8, w187, w226, w310, w409, w551, w696, w878, w939] BT.lf) [8, w195, w226, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [8, w195, w310, w409, w551, w696, w878, w939] BT.lf))) [8, w226, w226, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [8, w226, w257, w310, w409, w551, w696, w878, w939] BT.lf) [8, w226, w267, w310, w409, w551, w696, w878, w939] (BT.nd BT.lf [8, w226, w275, w310, w409, w551, w696, w878, w939] BT.lf)) [8, w226, w282, w310, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [8, w226, w294, w310, w409, w551, w696, w878, w939] BT.lf) [8, w226, w310, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRRRRLR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w226, w310, w375, w409, w551, w696, w878, w939] BT.lf) [8, w226, w310, w382, w409, w551, w696, w878, w939] (BT.nd BT.lf [8, w226, w310, w387, w409, w551, w696, w878, w939] BT.lf)) [8, w226, w310, w393, w409, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w409, w551, w696, w878, w939] BT.lf) [8, w226, w310, w409, w486, w551, w696, w878, w939] (BT.nd BT.lf [8, w226, w310, w409, w513, w551, w696, w878, w939] BT.lf))) [8, w226, w310, w409, w522, w551, w696, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w527, w551, w696, w878, w939] BT.lf) [8, w226, w310, w409, w540, w551, w696, w878, w939] (BT.nd BT.lf [8, w226, w310, w409, w551, w551, w696, w878, w939] BT.lf)) [8, w226, w310, w409, w551, w596, w696, w878, w939] (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w551, w636, w696, w878, w939] BT.lf) [8, w226, w310, w409, w551, w663, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRRRRL : BT :=
  BT.nd certTreeRRRRRRLL [8, w226, w310, w371, w409, w551, w696, w878, w939] certTreeRRRRRRLR

noncomputable def certTreeRRRRRRRL : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w551, w685, w696, w878, w939] BT.lf) [8, w226, w310, w409, w551, w696, w696, w878, w939] (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w745, w878, w939] BT.lf)) [8, w226, w310, w409, w551, w696, w775, w878, w939] (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w805, w878, w939] BT.lf) [8, w226, w310, w409, w551, w696, w850, w878, w939] (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w872, w878, w939] BT.lf))) [8, w226, w310, w409, w551, w696, w878, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w878, w897, w939] BT.lf) [8, w226, w310, w409, w551, w696, w878, w906, w939] (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w878, w915, w939] BT.lf)) [8, w226, w310, w409, w551, w696, w878, w924, w939] (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w878, w931, w939] BT.lf) [8, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRRRRRR : BT :=
  (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w878, w939, w953] BT.lf) [8, w226, w310, w409, w551, w696, w878, w939, w961] (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w878, w939, w968] BT.lf)) [8, w226, w310, w409, w551, w696, w878, w939, w974] (BT.nd (BT.nd BT.lf [8, w226, w310, w409, w551, w696, w878, w939, w979] BT.lf) [8, w226, w310, w409, w551, w696, w878, w939, w985] BT.lf)) [8, w226, w310, w409, w696, w850, w878, w939] (BT.nd (BT.nd (BT.nd BT.lf [8, w226, w310, w551, w696, w805, w878, w939] BT.lf) [8, w226, w409, w551, w636, w696, w878, w939] (BT.nd BT.lf [8, w226, w409, w551, w696, w775, w878, w939] BT.lf)) [8, w310, w409, w486, w551, w696, w878, w939] (BT.nd (BT.nd BT.lf [8, w310, w409, w551, w696, w745, w878, w939] BT.lf) [9, w226, w310, w409, w551, w696, w878, w939] BT.lf)))

noncomputable def certTreeRRRRRRR : BT :=
  BT.nd certTreeRRRRRRRL [8, w226, w310, w409, w551, w696, w878, w939, w939] certTreeRRRRRRRR

noncomputable def certTreeRRRRRR : BT :=
  BT.nd certTreeRRRRRRL [8, w226, w310, w409, w551, w679, w696, w878, w939] certTreeRRRRRRR

noncomputable def certTreeRRRRR : BT :=
  BT.nd certTreeRRRRRL [8, w136, w310, w409, w551, w696, w878, w939] certTreeRRRRRR

noncomputable def certTreeRRRR : BT :=
  BT.nd certTreeRRRRL [7, w310, w409, w551, w685, w696, w745, w878, w939] certTreeRRRRR

noncomputable def certTreeRRR : BT :=
  BT.nd certTreeRRRL [7, w226, w409, w551, w696, w775, w878, w939, w953] certTreeRRRR

noncomputable def certTreeRR : BT :=
  BT.nd certTreeRRL [7, w226, w310, w409, w551, w696, w878, w939, w988] certTreeRRR

noncomputable def certTreeR : BT :=
  BT.nd certTreeRL [7, w195, w310, w409, w527, w551, w696, w878, w939] certTreeRR

noncomputable def certTree : BT :=
  BT.nd certTreeL [6, w226, w551, w775, w805, w872, w878, w939] certTreeR

noncomputable def entryOK (x : List ℕ) : Bool :=
  stepOK full table distances negatives [] certTree x []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLLLL : nodesOK entryOK certTreeLLLLLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLLLR : nodesOK entryOK certTreeLLLLLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLLL : nodesOK entryOK certTreeLLLLLLL = true :=
  nodesBranch (p := entryOK) (k := [4, w279, w805, w814, w850, w878]) (by decide +kernel) checked_certTreeLLLLLLLL checked_certTreeLLLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLLRL : nodesOK entryOK certTreeLLLLLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLLRR : nodesOK entryOK certTreeLLLLLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLLR : nodesOK entryOK certTreeLLLLLLR = true :=
  nodesBranch (p := entryOK) (k := [4, w551, w752, w805, w814, w878]) (by decide +kernel) checked_certTreeLLLLLLRL checked_certTreeLLLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLL : nodesOK entryOK certTreeLLLLLL = true :=
  nodesBranch (p := entryOK) (k := [4, w409, w439, w836, w878, w939]) (by decide +kernel) checked_certTreeLLLLLLL checked_certTreeLLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLRLL : nodesOK entryOK certTreeLLLLLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLRLR : nodesOK entryOK certTreeLLLLLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLRL : nodesOK entryOK certTreeLLLLLRL = true :=
  nodesBranch (p := entryOK) (k := [5, w81, w310, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLLLLLRLL checked_certTreeLLLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLRRL : nodesOK entryOK certTreeLLLLLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLRRR : nodesOK entryOK certTreeLLLLLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLRR : nodesOK entryOK certTreeLLLLLRR = true :=
  nodesBranch (p := entryOK) (k := [5, w195, w310, w551, w799, w878, w939]) (by decide +kernel) checked_certTreeLLLLLRRL checked_certTreeLLLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLLR : nodesOK entryOK certTreeLLLLLR = true :=
  nodesBranch (p := entryOK) (k := [5, w174, w551, w805, w863, w878, w939]) (by decide +kernel) checked_certTreeLLLLLRL checked_certTreeLLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLL : nodesOK entryOK certTreeLLLLL = true :=
  nodesBranch (p := entryOK) (k := [4, w805, w814, w850, w863, w878]) (by decide +kernel) checked_certTreeLLLLLL checked_certTreeLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRLLL : nodesOK entryOK certTreeLLLLRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRLLR : nodesOK entryOK certTreeLLLLRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRLL : nodesOK entryOK certTreeLLLLRLL = true :=
  nodesBranch (p := entryOK) (k := [5, w218, w551, w775, w805, w878, w939]) (by decide +kernel) checked_certTreeLLLLRLLL checked_certTreeLLLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRLRL : nodesOK entryOK certTreeLLLLRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRLRR : nodesOK entryOK certTreeLLLLRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRLR : nodesOK entryOK certTreeLLLLRLR = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w310, w551, w803, w878, w978]) (by decide +kernel) checked_certTreeLLLLRLRL checked_certTreeLLLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRL : nodesOK entryOK certTreeLLLLRL = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w310, w409, w837, w878, w939]) (by decide +kernel) checked_certTreeLLLLRLL checked_certTreeLLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRRLL : nodesOK entryOK certTreeLLLLRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRRLR : nodesOK entryOK certTreeLLLLRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRRL : nodesOK entryOK certTreeLLLLRRL = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w310, w805, w847, w878, w939]) (by decide +kernel) checked_certTreeLLLLRRLL checked_certTreeLLLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRRRL : nodesOK entryOK certTreeLLLLRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRRRR : nodesOK entryOK certTreeLLLLRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRRR : nodesOK entryOK certTreeLLLLRRR = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w409, w636, w836, w878, w973]) (by decide +kernel) checked_certTreeLLLLRRRL checked_certTreeLLLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLRR : nodesOK entryOK certTreeLLLLRR = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w310, w810, w850, w878, w939]) (by decide +kernel) checked_certTreeLLLLRRL checked_certTreeLLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLLR : nodesOK entryOK certTreeLLLLR = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w310, w796, w850, w878, w939]) (by decide +kernel) checked_certTreeLLLLRL checked_certTreeLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLL : nodesOK entryOK certTreeLLLL = true :=
  nodesBranch (p := entryOK) (k := [5, w195, w551, w805, w863, w878, w939]) (by decide +kernel) checked_certTreeLLLLL checked_certTreeLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLLLL : nodesOK entryOK certTreeLLLRLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLLLR : nodesOK entryOK certTreeLLLRLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLLL : nodesOK entryOK certTreeLLLRLLL = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w551, w636, w805, w878, w978]) (by decide +kernel) checked_certTreeLLLRLLLL checked_certTreeLLLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLLRL : nodesOK entryOK certTreeLLLRLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLLRR : nodesOK entryOK certTreeLLLRLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLLR : nodesOK entryOK certTreeLLLRLLR = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w551, w775, w866, w878, w939]) (by decide +kernel) checked_certTreeLLLRLLRL checked_certTreeLLLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLL : nodesOK entryOK certTreeLLLRLL = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w551, w775, w799, w878, w939]) (by decide +kernel) checked_certTreeLLLRLLL checked_certTreeLLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLRLL : nodesOK entryOK certTreeLLLRLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLRLR : nodesOK entryOK certTreeLLLRLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLRL : nodesOK entryOK certTreeLLLRLRL = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w636, w696, w805, w864, w939]) (by decide +kernel) checked_certTreeLLLRLRLL checked_certTreeLLLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLRRL : nodesOK entryOK certTreeLLLRLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLRRR : nodesOK entryOK certTreeLLLRLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLRR : nodesOK entryOK certTreeLLLRLRR = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w805, w850, w855, w863, w939]) (by decide +kernel) checked_certTreeLLLRLRRL checked_certTreeLLLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRLR : nodesOK entryOK certTreeLLLRLR = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w758, w805, w831, w878, w939]) (by decide +kernel) checked_certTreeLLLRLRL checked_certTreeLLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRL : nodesOK entryOK certTreeLLLRL = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w608, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLLLRLL checked_certTreeLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRLLL : nodesOK entryOK certTreeLLLRRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRLLR : nodesOK entryOK certTreeLLLRRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRLL : nodesOK entryOK certTreeLLLRRLL = true :=
  nodesBranch (p := entryOK) (k := [5, w299, w409, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeLLLRRLLL checked_certTreeLLLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRLRL : nodesOK entryOK certTreeLLLRRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRLRR : nodesOK entryOK certTreeLLLRRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRLR : nodesOK entryOK certTreeLLLRRLR = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w409, w731, w850, w930, w939]) (by decide +kernel) checked_certTreeLLLRRLRL checked_certTreeLLLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRL : nodesOK entryOK certTreeLLLRRL = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w409, w551, w696, w814, w878]) (by decide +kernel) checked_certTreeLLLRRLL checked_certTreeLLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRRLL : nodesOK entryOK certTreeLLLRRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRRLR : nodesOK entryOK certTreeLLLRRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRRL : nodesOK entryOK certTreeLLLRRRL = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w409, w745, w850, w930, w939]) (by decide +kernel) checked_certTreeLLLRRRLL checked_certTreeLLLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRRRL : nodesOK entryOK certTreeLLLRRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRRRR : nodesOK entryOK certTreeLLLRRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRRR : nodesOK entryOK certTreeLLLRRRR = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w459, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLLLRRRRL checked_certTreeLLLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRRR : nodesOK entryOK certTreeLLLRRR = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w409, w817, w850, w878, w939]) (by decide +kernel) checked_certTreeLLLRRRL checked_certTreeLLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLRR : nodesOK entryOK certTreeLLLRR = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w409, w743, w850, w878, w939]) (by decide +kernel) checked_certTreeLLLRRL checked_certTreeLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLLR : nodesOK entryOK certTreeLLLR = true :=
  nodesBranch (p := entryOK) (k := [5, w263, w409, w551, w696, w896, w939]) (by decide +kernel) checked_certTreeLLLRL checked_certTreeLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLL : nodesOK entryOK certTreeLLL = true :=
  nodesBranch (p := entryOK) (k := [5, w226, w409, w850, w863, w930, w939]) (by decide +kernel) checked_certTreeLLLL checked_certTreeLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLLLL : nodesOK entryOK certTreeLLRLLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLLLR : nodesOK entryOK certTreeLLRLLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLLL : nodesOK entryOK certTreeLLRLLLL = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w551, w738, w805, w878, w939]) (by decide +kernel) checked_certTreeLLRLLLLL checked_certTreeLLRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLLRL : nodesOK entryOK certTreeLLRLLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLLRR : nodesOK entryOK certTreeLLRLLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLLR : nodesOK entryOK certTreeLLRLLLR = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w745, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRLLLRL checked_certTreeLLRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLL : nodesOK entryOK certTreeLLRLLL = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w589, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRLLLL checked_certTreeLLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLRLL : nodesOK entryOK certTreeLLRLLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLRLR : nodesOK entryOK certTreeLLRLLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLRL : nodesOK entryOK certTreeLLRLLRL = true :=
  nodesBranch (p := entryOK) (k := [5, w409, w460, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRLLRLL checked_certTreeLLRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLRRL : nodesOK entryOK certTreeLLRLLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLRRR : nodesOK entryOK certTreeLLRLLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLRR : nodesOK entryOK certTreeLLRLLRR = true :=
  nodesBranch (p := entryOK) (k := [5, w409, w619, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRLLRRL checked_certTreeLLRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLLR : nodesOK entryOK certTreeLLRLLR = true :=
  nodesBranch (p := entryOK) (k := [5, w409, w551, w738, w775, w896, w939]) (by decide +kernel) checked_certTreeLLRLLRL checked_certTreeLLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLL : nodesOK entryOK certTreeLLRLL = true :=
  nodesBranch (p := entryOK) (k := [5, w335, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRLLL checked_certTreeLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRLLL : nodesOK entryOK certTreeLLRLRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRLLR : nodesOK entryOK certTreeLLRLRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRLL : nodesOK entryOK certTreeLLRLRLL = true :=
  nodesBranch (p := entryOK) (k := [5, w409, w775, w823, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRLRLLL checked_certTreeLLRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRLRL : nodesOK entryOK certTreeLLRLRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRLRR : nodesOK entryOK certTreeLLRLRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRLR : nodesOK entryOK certTreeLLRLRLR = true :=
  nodesBranch (p := entryOK) (k := [5, w486, w775, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRLRLRL checked_certTreeLLRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRL : nodesOK entryOK certTreeLLRLRL = true :=
  nodesBranch (p := entryOK) (k := [5, w475, w636, w663, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRLRLL checked_certTreeLLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRRLL : nodesOK entryOK certTreeLLRLRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRRLR : nodesOK entryOK certTreeLLRLRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRRL : nodesOK entryOK certTreeLLRLRRL = true :=
  nodesBranch (p := entryOK) (k := [5, w551, w805, w823, w863, w878, w939]) (by decide +kernel) checked_certTreeLLRLRRLL checked_certTreeLLRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRRRL : nodesOK entryOK certTreeLLRLRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRRRR : nodesOK entryOK certTreeLLRLRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRRR : nodesOK entryOK certTreeLLRLRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w28, w310, w409, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRLRRRL checked_certTreeLLRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLRR : nodesOK entryOK certTreeLLRLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w13, w226, w551, w775, w805, w878]) (by decide +kernel) checked_certTreeLLRLRRL checked_certTreeLLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRLR : nodesOK entryOK certTreeLLRLR = true :=
  nodesBranch (p := entryOK) (k := [5, w551, w745, w758, w805, w878, w939]) (by decide +kernel) checked_certTreeLLRLRL checked_certTreeLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRL : nodesOK entryOK certTreeLLRL = true :=
  nodesBranch (p := entryOK) (k := [5, w409, w731, w775, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRLL checked_certTreeLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLLLL : nodesOK entryOK certTreeLLRRLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLLLR : nodesOK entryOK certTreeLLRRLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLLL : nodesOK entryOK certTreeLLRRLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w37, w409, w486, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRRLLLL checked_certTreeLLRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLLRL : nodesOK entryOK certTreeLLRRLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLLRR : nodesOK entryOK certTreeLLRRLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLLR : nodesOK entryOK certTreeLLRRLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w51, w310, w409, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRRLLRL checked_certTreeLLRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLL : nodesOK entryOK certTreeLLRRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w43, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRRLLL checked_certTreeLLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLRLL : nodesOK entryOK certTreeLLRRLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLRLR : nodesOK entryOK certTreeLLRRLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLRL : nodesOK entryOK certTreeLLRRLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w81, w409, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeLLRRLRLL checked_certTreeLLRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLRRL : nodesOK entryOK certTreeLLRRLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLRRR : nodesOK entryOK certTreeLLRRLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLRR : nodesOK entryOK certTreeLLRRLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w116, w409, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRRLRRL checked_certTreeLLRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRLR : nodesOK entryOK certTreeLLRRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w97, w226, w310, w409, w551, w696, w939]) (by decide +kernel) checked_certTreeLLRRLRL checked_certTreeLLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRL : nodesOK entryOK certTreeLLRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w67, w226, w310, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRRLL checked_certTreeLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRLLL : nodesOK entryOK certTreeLLRRRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRLLR : nodesOK entryOK certTreeLLRRRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRLL : nodesOK entryOK certTreeLLRRRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w150, w226, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRRRLLL checked_certTreeLLRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRLRL : nodesOK entryOK certTreeLLRRRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRLRR : nodesOK entryOK certTreeLLRRRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRLR : nodesOK entryOK certTreeLLRRRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w174, w310, w551, w696, w805, w878, w939]) (by decide +kernel) checked_certTreeLLRRRLRL checked_certTreeLLRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRL : nodesOK entryOK certTreeLLRRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w167, w263, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRRRLL checked_certTreeLLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRRLL : nodesOK entryOK certTreeLLRRRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRRLR : nodesOK entryOK certTreeLLRRRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRRL : nodesOK entryOK certTreeLLRRRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w185, w409, w696, w850, w863, w878, w939]) (by decide +kernel) checked_certTreeLLRRRRLL checked_certTreeLLRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRRRL : nodesOK entryOK certTreeLLRRRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRRRR : nodesOK entryOK certTreeLLRRRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRRR : nodesOK entryOK certTreeLLRRRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w195, w310, w409, w551, w696, w888, w939]) (by decide +kernel) checked_certTreeLLRRRRRL checked_certTreeLLRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRRR : nodesOK entryOK certTreeLLRRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w195, w299, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRRRRL checked_certTreeLLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRRR : nodesOK entryOK certTreeLLRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w177, w409, w551, w636, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRRRL checked_certTreeLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLRR : nodesOK entryOK certTreeLLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w136, w310, w409, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeLLRRL checked_certTreeLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLLR : nodesOK entryOK certTreeLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w34, w40, w310, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLLRL checked_certTreeLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLL : nodesOK entryOK certTreeLL = true :=
  nodesBranch (p := entryOK) (k := [5, w310, w486, w663, w836, w878, w939]) (by decide +kernel) checked_certTreeLLL checked_certTreeLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLLLL : nodesOK entryOK certTreeLRLLLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLLLR : nodesOK entryOK certTreeLRLLLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLLL : nodesOK entryOK certTreeLRLLLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w195, w310, w409, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLLLLLL checked_certTreeLRLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLLRL : nodesOK entryOK certTreeLRLLLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLLRR : nodesOK entryOK certTreeLRLLLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLLR : nodesOK entryOK certTreeLRLLLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w195, w409, w527, w636, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLLLLRL checked_certTreeLRLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLL : nodesOK entryOK certTreeLRLLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w195, w310, w551, w696, w805, w896, w939]) (by decide +kernel) checked_certTreeLRLLLLL checked_certTreeLRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLRLL : nodesOK entryOK certTreeLRLLLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLRLR : nodesOK entryOK certTreeLRLLLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLRL : nodesOK entryOK certTreeLRLLLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w205, w310, w398, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLLLRLL checked_certTreeLRLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLRRL : nodesOK entryOK certTreeLRLLLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLRRR : nodesOK entryOK certTreeLRLLLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLRR : nodesOK entryOK certTreeLRLLLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w217, w310, w409, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLLLRRL checked_certTreeLRLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLLR : nodesOK entryOK certTreeLRLLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w210, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLLLRL checked_certTreeLRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLL : nodesOK entryOK certTreeLRLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w195, w409, w636, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLLLL checked_certTreeLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRLLL : nodesOK entryOK certTreeLRLLRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRLLR : nodesOK entryOK certTreeLRLLRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRLL : nodesOK entryOK certTreeLRLLRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w257, w428, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLLRLLL checked_certTreeLRLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRLRL : nodesOK entryOK certTreeLRLLRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRLRR : nodesOK entryOK certTreeLRLLRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRLR : nodesOK entryOK certTreeLRLLRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w287, w409, w533, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLLRLRL checked_certTreeLRLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRL : nodesOK entryOK certTreeLRLLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w275, w310, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLLRLL checked_certTreeLRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRRLL : nodesOK entryOK certTreeLRLLRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRRLR : nodesOK entryOK certTreeLRLLRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRRL : nodesOK entryOK certTreeLRLLRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w307, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLLRRLL checked_certTreeLRLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRRRL : nodesOK entryOK certTreeLRLLRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRRRR : nodesOK entryOK certTreeLRLLRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRRR : nodesOK entryOK certTreeLRLLRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w404, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLLRRRL checked_certTreeLRLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLRR : nodesOK entryOK certTreeLRLLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w393, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLLRRL checked_certTreeLRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLLR : nodesOK entryOK certTreeLRLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w298, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLLRL checked_certTreeLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLL : nodesOK entryOK certTreeLRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w221, w310, w409, w551, w691, w878, w939]) (by decide +kernel) checked_certTreeLRLLL checked_certTreeLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLLLL : nodesOK entryOK certTreeLRLRLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLLLR : nodesOK entryOK certTreeLRLRLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLLL : nodesOK entryOK certTreeLRLRLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w551, w691, w878, w939]) (by decide +kernel) checked_certTreeLRLRLLLL checked_certTreeLRLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLLRL : nodesOK entryOK certTreeLRLRLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLLRR : nodesOK entryOK certTreeLRLRLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLLR : nodesOK entryOK certTreeLRLRLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w551, w696, w908, w939]) (by decide +kernel) checked_certTreeLRLRLLRL checked_certTreeLRLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLL : nodesOK entryOK certTreeLRLRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w551, w696, w878, w958]) (by decide +kernel) checked_certTreeLRLRLLL checked_certTreeLRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLRLL : nodesOK entryOK certTreeLRLRLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLRLR : nodesOK entryOK certTreeLRLRLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLRL : nodesOK entryOK certTreeLRLRLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w551, w797, w914, w939]) (by decide +kernel) checked_certTreeLRLRLRLL checked_certTreeLRLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLRRL : nodesOK entryOK certTreeLRLRLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLRRR : nodesOK entryOK certTreeLRLRLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLRR : nodesOK entryOK certTreeLRLRLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w598, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLRLRRL checked_certTreeLRLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRLR : nodesOK entryOK certTreeLRLRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w556, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLRLRL checked_certTreeLRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRL : nodesOK entryOK certTreeLRLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w551, w713, w878, w939]) (by decide +kernel) checked_certTreeLRLRLL checked_certTreeLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRLLL : nodesOK entryOK certTreeLRLRRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRLLR : nodesOK entryOK certTreeLRLRRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRLL : nodesOK entryOK certTreeLRLRRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w689, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLRRLLL checked_certTreeLRLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRLRL : nodesOK entryOK certTreeLRLRRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRLRR : nodesOK entryOK certTreeLRLRRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRLR : nodesOK entryOK certTreeLRLRRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w696, w868, w878, w939]) (by decide +kernel) checked_certTreeLRLRRLRL checked_certTreeLRLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRL : nodesOK entryOK certTreeLRLRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w696, w844, w878, w939]) (by decide +kernel) checked_certTreeLRLRRLL checked_certTreeLRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRRLL : nodesOK entryOK certTreeLRLRRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRRLR : nodesOK entryOK certTreeLRLRRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRRL : nodesOK entryOK certTreeLRLRRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w850, w878, w930, w939]) (by decide +kernel) checked_certTreeLRLRRRLL checked_certTreeLRLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRRRL : nodesOK entryOK certTreeLRLRRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRRRR : nodesOK entryOK certTreeLRLRRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRRR : nodesOK entryOK certTreeLRLRRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w461, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLRRRRL checked_certTreeLRLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRRR : nodesOK entryOK certTreeLRLRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w426, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLRRRL checked_certTreeLRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLRR : nodesOK entryOK certTreeLRLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w762, w850, w878, w939]) (by decide +kernel) checked_certTreeLRLRRL checked_certTreeLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRLR : nodesOK entryOK certTreeLRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w655, w696, w878, w939]) (by decide +kernel) checked_certTreeLRLRL checked_certTreeLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRL : nodesOK entryOK certTreeLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w409, w533, w838, w878, w939]) (by decide +kernel) checked_certTreeLRLL checked_certTreeLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLLLL : nodesOK entryOK certTreeLRRLLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLLLR : nodesOK entryOK certTreeLRRLLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLLL : nodesOK entryOK certTreeLRRLLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w551, w663, w696, w914, w939]) (by decide +kernel) checked_certTreeLRRLLLLL checked_certTreeLRRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLLRL : nodesOK entryOK certTreeLRRLLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLLRR : nodesOK entryOK certTreeLRRLLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLLR : nodesOK entryOK certTreeLRRLLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w551, w696, w805, w864, w939]) (by decide +kernel) checked_certTreeLRRLLLRL checked_certTreeLRRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLL : nodesOK entryOK certTreeLRRLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w551, w696, w785, w878, w978]) (by decide +kernel) checked_certTreeLRRLLLL checked_certTreeLRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLRLL : nodesOK entryOK certTreeLRRLLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLRLR : nodesOK entryOK certTreeLRRLLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLRL : nodesOK entryOK certTreeLRRLLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w551, w805, w831, w878, w939]) (by decide +kernel) checked_certTreeLRRLLRLL checked_certTreeLRRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLRRL : nodesOK entryOK certTreeLRRLLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLRRR : nodesOK entryOK certTreeLRRLLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLRR : nodesOK entryOK certTreeLRRLLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w696, w785, w831, w878, w939]) (by decide +kernel) checked_certTreeLRRLLRRL checked_certTreeLRRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLLR : nodesOK entryOK certTreeLRRLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w596, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeLRRLLRL checked_certTreeLRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLL : nodesOK entryOK certTreeLRRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w551, w717, w810, w878, w939]) (by decide +kernel) checked_certTreeLRRLLL checked_certTreeLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRLLL : nodesOK entryOK certTreeLRRLRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRLLR : nodesOK entryOK certTreeLRRLRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRLL : nodesOK entryOK certTreeLRRLRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w805, w850, w878, w915, w939]) (by decide +kernel) checked_certTreeLRRLRLLL checked_certTreeLRRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRLRL : nodesOK entryOK certTreeLRRLRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRLRR : nodesOK entryOK certTreeLRRLRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRLR : nodesOK entryOK certTreeLRRLRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w331, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRLRLRL checked_certTreeLRRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRL : nodesOK entryOK certTreeLRRLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w311, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRLRLL checked_certTreeLRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRRLL : nodesOK entryOK certTreeLRRLRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRRLR : nodesOK entryOK certTreeLRRLRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRRL : nodesOK entryOK certTreeLRRLRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w398, w513, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRLRRLL checked_certTreeLRRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRRRL : nodesOK entryOK certTreeLRRLRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRRRR : nodesOK entryOK certTreeLRRLRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRRR : nodesOK entryOK certTreeLRRLRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w513, w551, w750, w878, w939]) (by decide +kernel) checked_certTreeLRRLRRRL checked_certTreeLRRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLRR : nodesOK entryOK certTreeLRRLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w497, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRLRRL checked_certTreeLRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRLR : nodesOK entryOK certTreeLRRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w362, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRLRL checked_certTreeLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRL : nodesOK entryOK certTreeLRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w793, w850, w878, w939]) (by decide +kernel) checked_certTreeLRRLL checked_certTreeLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLLLL : nodesOK entryOK certTreeLRRRLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLLLR : nodesOK entryOK certTreeLRRRLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLLL : nodesOK entryOK certTreeLRRRLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w551, w619, w696, w878, w973]) (by decide +kernel) checked_certTreeLRRRLLLL checked_certTreeLRRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLLRL : nodesOK entryOK certTreeLRRRLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLLRR : nodesOK entryOK certTreeLRRRLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLLR : nodesOK entryOK certTreeLRRRLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w551, w640, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRRLLRL checked_certTreeLRRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLL : nodesOK entryOK certTreeLRRRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w551, w636, w691, w878, w939]) (by decide +kernel) checked_certTreeLRRRLLL checked_certTreeLRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLRLL : nodesOK entryOK certTreeLRRRLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLRLR : nodesOK entryOK certTreeLRRRLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLRL : nodesOK entryOK certTreeLRRRLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w551, w696, w775, w878, w978]) (by decide +kernel) checked_certTreeLRRRLRLL checked_certTreeLRRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLRRL : nodesOK entryOK certTreeLRRRLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLRRR : nodesOK entryOK certTreeLRRRLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLRR : nodesOK entryOK certTreeLRRRLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w551, w805, w863, w878, w939]) (by decide +kernel) checked_certTreeLRRRLRRL checked_certTreeLRRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRLR : nodesOK entryOK certTreeLRRRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w551, w696, w863, w878, w939]) (by decide +kernel) checked_certTreeLRRRLRL checked_certTreeLRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRL : nodesOK entryOK certTreeLRRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w551, w696, w761, w878, w939]) (by decide +kernel) checked_certTreeLRRRLL checked_certTreeLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRLLL : nodesOK entryOK certTreeLRRRRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRLLR : nodesOK entryOK certTreeLRRRRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRLL : nodesOK entryOK certTreeLRRRRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w636, w696, w871, w878, w939]) (by decide +kernel) checked_certTreeLRRRRLLL checked_certTreeLRRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRLRL : nodesOK entryOK certTreeLRRRRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRLRR : nodesOK entryOK certTreeLRRRRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRLR : nodesOK entryOK certTreeLRRRRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w745, w850, w863, w878, w939]) (by decide +kernel) checked_certTreeLRRRRLRL checked_certTreeLRRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRL : nodesOK entryOK certTreeLRRRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w696, w758, w850, w878, w939]) (by decide +kernel) checked_certTreeLRRRRLL checked_certTreeLRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRRLL : nodesOK entryOK certTreeLRRRRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRRLR : nodesOK entryOK certTreeLRRRRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRRL : nodesOK entryOK certTreeLRRRRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w551, w619, w653, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRRRRLL checked_certTreeLRRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRRRL : nodesOK entryOK certTreeLRRRRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRRRR : nodesOK entryOK certTreeLRRRRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRRR : nodesOK entryOK certTreeLRRRRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w551, w750, w775, w805, w878, w939]) (by decide +kernel) checked_certTreeLRRRRRRL checked_certTreeLRRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRRR : nodesOK entryOK certTreeLRRRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w551, w653, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeLRRRRRL checked_certTreeLRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRRR : nodesOK entryOK certTreeLRRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w502, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeLRRRRL checked_certTreeLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRRR : nodesOK entryOK certTreeLRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w619, w663, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRRL checked_certTreeLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLRR : nodesOK entryOK certTreeLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w409, w536, w636, w696, w878, w939]) (by decide +kernel) checked_certTreeLRRL checked_certTreeLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeLR : nodesOK entryOK certTreeLR = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w310, w533, w654, w696, w878, w939]) (by decide +kernel) checked_certTreeLRL checked_certTreeLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeL : nodesOK entryOK certTreeL = true :=
  nodesBranch (p := entryOK) (k := [6, w195, w310, w409, w570, w696, w878, w939]) (by decide +kernel) checked_certTreeLL checked_certTreeLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLLLL : nodesOK entryOK certTreeRLLLLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLLLR : nodesOK entryOK certTreeRLLLLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLLL : nodesOK entryOK certTreeRLLLLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w551, w775, w805, w878, w939, w979]) (by decide +kernel) checked_certTreeRLLLLLLL checked_certTreeRLLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLLRL : nodesOK entryOK certTreeRLLLLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLLRR : nodesOK entryOK certTreeRLLLLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLLR : nodesOK entryOK certTreeRLLLLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w237, w409, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeRLLLLLRL checked_certTreeRLLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLL : nodesOK entryOK certTreeRLLLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w805, w850, w863, w878, w939]) (by decide +kernel) checked_certTreeRLLLLLL checked_certTreeRLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLRLL : nodesOK entryOK certTreeRLLLLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLRLR : nodesOK entryOK certTreeRLLLLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLRL : nodesOK entryOK certTreeRLLLLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w277, w310, w409, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeRLLLLRLL checked_certTreeRLLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLRRL : nodesOK entryOK certTreeRLLLLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLRRR : nodesOK entryOK certTreeRLLLLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLRR : nodesOK entryOK certTreeRLLLLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w348, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLLLRRL checked_certTreeRLLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLLR : nodesOK entryOK certTreeRLLLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w305, w409, w486, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLLLRL checked_certTreeRLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLL : nodesOK entryOK certTreeRLLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w262, w409, w475, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLLLL checked_certTreeRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRLLL : nodesOK entryOK certTreeRLLLRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRLLR : nodesOK entryOK certTreeRLLLRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRLL : nodesOK entryOK certTreeRLLLRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w430, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLLRLLL checked_certTreeRLLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRLRL : nodesOK entryOK certTreeRLLLRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRLRR : nodesOK entryOK certTreeRLLLRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRLR : nodesOK entryOK certTreeRLLLRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w471, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLLRLRL checked_certTreeRLLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRL : nodesOK entryOK certTreeRLLLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w453, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLLRLL checked_certTreeRLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRRLL : nodesOK entryOK certTreeRLLLRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRRLR : nodesOK entryOK certTreeRLLLRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRRL : nodesOK entryOK certTreeRLLLRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w486, w551, w696, w878, w973]) (by decide +kernel) checked_certTreeRLLLRRLL checked_certTreeRLLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRRRL : nodesOK entryOK certTreeRLLLRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRRRR : nodesOK entryOK certTreeRLLLRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRRR : nodesOK entryOK certTreeRLLLRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w522, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeRLLLRRRL checked_certTreeRLLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLRR : nodesOK entryOK certTreeRLLLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w486, w649, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLLRRL checked_certTreeRLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLLR : nodesOK entryOK certTreeRLLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w477, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLLRL checked_certTreeRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLL : nodesOK entryOK certTreeRLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w382, w409, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeRLLLL checked_certTreeRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLLLL : nodesOK entryOK certTreeRLLRLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLLLR : nodesOK entryOK certTreeRLLRLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLLL : nodesOK entryOK certTreeRLLRLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w551, w668, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLRLLLL checked_certTreeRLLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLLRL : nodesOK entryOK certTreeRLLRLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLLRR : nodesOK entryOK certTreeRLLRLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLLR : nodesOK entryOK certTreeRLLRLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w551, w696, w743, w878, w939]) (by decide +kernel) checked_certTreeRLLRLLRL checked_certTreeRLLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLL : nodesOK entryOK certTreeRLLRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w551, w696, w730, w932, w939]) (by decide +kernel) checked_certTreeRLLRLLL checked_certTreeRLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLRLL : nodesOK entryOK certTreeRLLRLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLRLR : nodesOK entryOK certTreeRLLRLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLRL : nodesOK entryOK certTreeRLLRLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w551, w717, w745, w878, w939]) (by decide +kernel) checked_certTreeRLLRLRLL checked_certTreeRLLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLRRL : nodesOK entryOK certTreeRLLRLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLRRR : nodesOK entryOK certTreeRLLRLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLRR : nodesOK entryOK certTreeRLLRLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w685, w731, w850, w878, w939]) (by decide +kernel) checked_certTreeRLLRLRRL checked_certTreeRLLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRLR : nodesOK entryOK certTreeRLLRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w551, w781, w807, w878, w939]) (by decide +kernel) checked_certTreeRLLRLRL checked_certTreeRLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRL : nodesOK entryOK certTreeRLLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w551, w696, w812, w878, w939]) (by decide +kernel) checked_certTreeRLLRLL checked_certTreeRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRLLL : nodesOK entryOK certTreeRLLRRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRLLR : nodesOK entryOK certTreeRLLRRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRLL : nodesOK entryOK certTreeRLLRRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w745, w850, w871, w878, w939]) (by decide +kernel) checked_certTreeRLLRRLLL checked_certTreeRLLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRLRL : nodesOK entryOK certTreeRLLRRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRLRR : nodesOK entryOK certTreeRLLRRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRLR : nodesOK entryOK certTreeRLLRRLR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w471, w551, w663, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLRRLRL checked_certTreeRLLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRL : nodesOK entryOK certTreeRLLRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w745, w850, w878, w939, w974]) (by decide +kernel) checked_certTreeRLLRRLL checked_certTreeRLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRRLL : nodesOK entryOK certTreeRLLRRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRRLR : nodesOK entryOK certTreeRLLRRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRRL : nodesOK entryOK certTreeRLLRRRL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w502, w518, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLRRRLL checked_certTreeRLLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRRRL : nodesOK entryOK certTreeRLLRRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRRRR : nodesOK entryOK certTreeRLLRRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRRR : nodesOK entryOK certTreeRLLRRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w551, w696, w805, w814, w878, w939]) (by decide +kernel) checked_certTreeRLLRRRRL checked_certTreeRLLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRRR : nodesOK entryOK certTreeRLLRRR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w551, w679, w805, w823, w878, w939]) (by decide +kernel) checked_certTreeRLLRRRL checked_certTreeRLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLRR : nodesOK entryOK certTreeRLLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w486, w551, w663, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLRRL checked_certTreeRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLLR : nodesOK entryOK certTreeRLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w721, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeRLLRL checked_certTreeRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLL : nodesOK entryOK certTreeRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w409, w551, w586, w696, w878, w939]) (by decide +kernel) checked_certTreeRLLL checked_certTreeRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLLLL : nodesOK entryOK certTreeRLRLLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLLLR : nodesOK entryOK certTreeRLRLLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLLL : nodesOK entryOK certTreeRLRLLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w409, w439, w551, w636, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRLLLLL checked_certTreeRLRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLLRL : nodesOK entryOK certTreeRLRLLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLLRR : nodesOK entryOK certTreeRLRLLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLLR : nodesOK entryOK certTreeRLRLLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w409, w486, w551, w696, w758, w878, w939]) (by decide +kernel) checked_certTreeRLRLLLRL checked_certTreeRLRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLL : nodesOK entryOK certTreeRLRLLL = true :=
  nodesBranch (p := entryOK) (k := [6, w409, w472, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeRLRLLLL checked_certTreeRLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLRLL : nodesOK entryOK certTreeRLRLLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLRLR : nodesOK entryOK certTreeRLRLLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLRL : nodesOK entryOK certTreeRLRLLRL = true :=
  nodesBranch (p := entryOK) (k := [6, w409, w551, w636, w696, w738, w878, w939]) (by decide +kernel) checked_certTreeRLRLLRLL checked_certTreeRLRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLRRL : nodesOK entryOK certTreeRLRLLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLRRR : nodesOK entryOK certTreeRLRLLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLRR : nodesOK entryOK certTreeRLRLLRR = true :=
  nodesBranch (p := entryOK) (k := [6, w486, w551, w636, w696, w805, w878, w939]) (by decide +kernel) checked_certTreeRLRLLRRL checked_certTreeRLRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLLR : nodesOK entryOK certTreeRLRLLR = true :=
  nodesBranch (p := entryOK) (k := [6, w409, w551, w696, w775, w823, w878, w939]) (by decide +kernel) checked_certTreeRLRLLRL checked_certTreeRLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLL : nodesOK entryOK certTreeRLRLL = true :=
  nodesBranch (p := entryOK) (k := [6, w409, w551, w580, w636, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRLLL checked_certTreeRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRLLL : nodesOK entryOK certTreeRLRLRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRLLR : nodesOK entryOK certTreeRLRLRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRLL : nodesOK entryOK certTreeRLRLRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w13, w136, w310, w409, w551, w696, w878]) (by decide +kernel) checked_certTreeRLRLRLLL checked_certTreeRLRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRLRL : nodesOK entryOK certTreeRLRLRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRLRR : nodesOK entryOK certTreeRLRLRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRLR : nodesOK entryOK certTreeRLRLRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w25, w51, w226, w310, w409, w551, w939]) (by decide +kernel) checked_certTreeRLRLRLRL checked_certTreeRLRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRL : nodesOK entryOK certTreeRLRLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w13, w310, w409, w486, w551, w696, w878]) (by decide +kernel) checked_certTreeRLRLRLL checked_certTreeRLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRRLL : nodesOK entryOK certTreeRLRLRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRRLR : nodesOK entryOK certTreeRLRLRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRRL : nodesOK entryOK certTreeRLRLRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w31, w226, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRLRRLL checked_certTreeRLRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRRRL : nodesOK entryOK certTreeRLRLRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRRRR : nodesOK entryOK certTreeRLRLRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRRR : nodesOK entryOK certTreeRLRLRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w51, w226, w310, w409, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeRLRLRRRL checked_certTreeRLRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLRR : nodesOK entryOK certTreeRLRLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w40, w226, w310, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRLRRL checked_certTreeRLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRLR : nodesOK entryOK certTreeRLRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w25, w226, w409, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeRLRLRL checked_certTreeRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRL : nodesOK entryOK certTreeRLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w3, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRLL checked_certTreeRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLLLL : nodesOK entryOK certTreeRLRRLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLLLR : nodesOK entryOK certTreeRLRRLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLLL : nodesOK entryOK certTreeRLRRLLL = true :=
  nodesBranch (p := entryOK) (k := [7, w73, w116, w226, w409, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRLLLL checked_certTreeRLRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLLRL : nodesOK entryOK certTreeRLRRLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLLRR : nodesOK entryOK certTreeRLRRLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLLR : nodesOK entryOK certTreeRLRRLLR = true :=
  nodesBranch (p := entryOK) (k := [7, w93, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRLLRL checked_certTreeRLRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLL : nodesOK entryOK certTreeRLRRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w73, w310, w409, w551, w696, w745, w878, w939]) (by decide +kernel) checked_certTreeRLRRLLL checked_certTreeRLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLRLL : nodesOK entryOK certTreeRLRRLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLRLR : nodesOK entryOK certTreeRLRRLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLRL : nodesOK entryOK certTreeRLRRLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w115, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRLRLL checked_certTreeRLRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLRRL : nodesOK entryOK certTreeRLRRLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLRRR : nodesOK entryOK certTreeRLRRLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLRR : nodesOK entryOK certTreeRLRRLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w136, w226, w310, w409, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeRLRRLRRL checked_certTreeRLRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRLR : nodesOK entryOK certTreeRLRRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w116, w409, w551, w696, w745, w878, w939]) (by decide +kernel) checked_certTreeRLRRLRL checked_certTreeRLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRL : nodesOK entryOK certTreeRLRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w99, w226, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeRLRRLL checked_certTreeRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRLLL : nodesOK entryOK certTreeRLRRRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRLLR : nodesOK entryOK certTreeRLRRRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRLL : nodesOK entryOK certTreeRLRRRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w149, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRRLLL checked_certTreeRLRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRLRL : nodesOK entryOK certTreeRLRRRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRLRR : nodesOK entryOK certTreeRLRRRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRLR : nodesOK entryOK certTreeRLRRRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w167, w226, w310, w409, w551, w717, w878, w939]) (by decide +kernel) checked_certTreeRLRRRLRL checked_certTreeRLRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRL : nodesOK entryOK certTreeRLRRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w160, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRRLL checked_certTreeRLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRRLL : nodesOK entryOK certTreeRLRRRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRRLR : nodesOK entryOK certTreeRLRRRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRRL : nodesOK entryOK certTreeRLRRRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w182, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRRRLL checked_certTreeRLRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRRRL : nodesOK entryOK certTreeRLRRRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRRRR : nodesOK entryOK certTreeRLRRRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRRR : nodesOK entryOK certTreeRLRRRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w195, w282, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRRRRL checked_certTreeRLRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRRR : nodesOK entryOK certTreeRLRRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w187, w310, w409, w551, w696, w745, w878, w939]) (by decide +kernel) checked_certTreeRLRRRRL checked_certTreeRLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRRR : nodesOK entryOK certTreeRLRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w176, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRRL checked_certTreeRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLRR : nodesOK entryOK certTreeRLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w138, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRRL checked_certTreeRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRLR : nodesOK entryOK certTreeRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w55, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRLRL checked_certTreeRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRL : nodesOK entryOK certTreeRL = true :=
  nodesBranch (p := entryOK) (k := [6, w310, w745, w805, w850, w878, w939]) (by decide +kernel) checked_certTreeRLL checked_certTreeRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLLLL : nodesOK entryOK certTreeRRLLLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLLLR : nodesOK entryOK certTreeRRLLLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLLL : nodesOK entryOK certTreeRRLLLLL = true :=
  nodesBranch (p := entryOK) (k := [7, w195, w310, w409, w551, w696, w872, w878, w939]) (by decide +kernel) checked_certTreeRRLLLLLL checked_certTreeRRLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLLRL : nodesOK entryOK certTreeRRLLLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLLRR : nodesOK entryOK certTreeRRLLLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLLR : nodesOK entryOK certTreeRRLLLLR = true :=
  nodesBranch (p := entryOK) (k := [7, w217, w226, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLLLRL checked_certTreeRRLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLL : nodesOK entryOK certTreeRRLLLL = true :=
  nodesBranch (p := entryOK) (k := [7, w195, w310, w409, w551, w696, w878, w939, w985]) (by decide +kernel) checked_certTreeRRLLLLL checked_certTreeRRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLRLL : nodesOK entryOK certTreeRRLLLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLRLR : nodesOK entryOK certTreeRRLLLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLRL : nodesOK entryOK certTreeRRLLLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w257, w409, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeRRLLLRLL checked_certTreeRRLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLRRL : nodesOK entryOK certTreeRRLLLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLRRR : nodesOK entryOK certTreeRRLLLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLRR : nodesOK entryOK certTreeRRLLLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w282, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLLRRL checked_certTreeRRLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLLR : nodesOK entryOK certTreeRRLLLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w274, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLLRL checked_certTreeRRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLL : nodesOK entryOK certTreeRRLLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w248, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLLL checked_certTreeRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRLLL : nodesOK entryOK certTreeRRLLRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRLLR : nodesOK entryOK certTreeRRLLRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRLL : nodesOK entryOK certTreeRRLLRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w310, w551, w696, w805, w878, w939]) (by decide +kernel) checked_certTreeRRLLRLLL checked_certTreeRRLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRLRL : nodesOK entryOK certTreeRRLLRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRLRR : nodesOK entryOK certTreeRRLLRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRLR : nodesOK entryOK certTreeRRLLRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w375, w409, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeRRLLRLRL checked_certTreeRRLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRL : nodesOK entryOK certTreeRRLLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w362, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLRLL checked_certTreeRRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRRLL : nodesOK entryOK certTreeRRLLRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRRLR : nodesOK entryOK certTreeRRLLRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRRL : nodesOK entryOK certTreeRRLLRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w396, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLRRLL checked_certTreeRRLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRRRL : nodesOK entryOK certTreeRRLLRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRRRR : nodesOK entryOK certTreeRRLLRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRRR : nodesOK entryOK certTreeRRLLRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w486, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLRRRL checked_certTreeRRLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLRR : nodesOK entryOK certTreeRRLLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w422, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLRRL checked_certTreeRRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLLR : nodesOK entryOK certTreeRRLLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w387, w393, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLLRL checked_certTreeRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLL : nodesOK entryOK certTreeRRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w294, w310, w551, w696, w805, w878, w939]) (by decide +kernel) checked_certTreeRRLLL checked_certTreeRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLLLL : nodesOK entryOK certTreeRRLRLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLLLR : nodesOK entryOK certTreeRRLRLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLLL : nodesOK entryOK certTreeRRLRLLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w527, w551, w836, w878, w939]) (by decide +kernel) checked_certTreeRRLRLLLL checked_certTreeRRLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLLRL : nodesOK entryOK certTreeRRLRLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLLRR : nodesOK entryOK certTreeRRLRLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLLR : nodesOK entryOK certTreeRRLRLLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w584, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLRLLRL checked_certTreeRRLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLL : nodesOK entryOK certTreeRRLRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w545, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLRLLL checked_certTreeRRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLRLL : nodesOK entryOK certTreeRRLRLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLRLR : nodesOK entryOK certTreeRRLRLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLRL : nodesOK entryOK certTreeRRLRLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w670, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLRLRLL checked_certTreeRRLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLRRL : nodesOK entryOK certTreeRRLRLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLRRR : nodesOK entryOK certTreeRRLRLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLRR : nodesOK entryOK certTreeRRLRLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w717, w878, w939]) (by decide +kernel) checked_certTreeRRLRLRRL checked_certTreeRRLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRLR : nodesOK entryOK certTreeRRLRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w688, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLRLRL checked_certTreeRRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRL : nodesOK entryOK certTreeRRLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w625, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLRLL checked_certTreeRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRLLL : nodesOK entryOK certTreeRRLRRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRLLR : nodesOK entryOK certTreeRRLRRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRLL : nodesOK entryOK certTreeRRLRRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w831, w878, w939]) (by decide +kernel) checked_certTreeRRLRRLLL checked_certTreeRRLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRLRL : nodesOK entryOK certTreeRRLRRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRLRR : nodesOK entryOK certTreeRRLRRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRLR : nodesOK entryOK certTreeRRLRRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w878, w899, w939]) (by decide +kernel) checked_certTreeRRLRRLRL checked_certTreeRRLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRL : nodesOK entryOK certTreeRRLRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w878, w878, w939]) (by decide +kernel) checked_certTreeRRLRRLL checked_certTreeRRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRRLL : nodesOK entryOK certTreeRRLRRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRRLR : nodesOK entryOK certTreeRRLRRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRRL : nodesOK entryOK certTreeRRLRRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w878, w934, w939]) (by decide +kernel) checked_certTreeRRLRRRLL checked_certTreeRRLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRRRL : nodesOK entryOK certTreeRRLRRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRRRR : nodesOK entryOK certTreeRRLRRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRRR : nodesOK entryOK certTreeRRLRRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w878, w939, w973]) (by decide +kernel) checked_certTreeRRLRRRRL checked_certTreeRRLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRRR : nodesOK entryOK certTreeRRLRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w878, w939, w952]) (by decide +kernel) checked_certTreeRRLRRRL checked_certTreeRRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLRR : nodesOK entryOK certTreeRRLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w878, w917, w939]) (by decide +kernel) checked_certTreeRRLRRL checked_certTreeRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRLR : nodesOK entryOK certTreeRRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w765, w878, w939]) (by decide +kernel) checked_certTreeRRLRL checked_certTreeRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRL : nodesOK entryOK certTreeRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w513, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRLL checked_certTreeRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLLLL : nodesOK entryOK certTreeRRRLLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLLLR : nodesOK entryOK certTreeRRRLLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLLL : nodesOK entryOK certTreeRRRLLLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w745, w850, w878, w939]) (by decide +kernel) checked_certTreeRRRLLLLL checked_certTreeRRRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLLRL : nodesOK entryOK certTreeRRRLLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLLRR : nodesOK entryOK certTreeRRRLLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLLR : nodesOK entryOK certTreeRRRLLLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w696, w831, w878, w939]) (by decide +kernel) checked_certTreeRRRLLLRL checked_certTreeRRRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLL : nodesOK entryOK certTreeRRRLLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w649, w696, w878, w939]) (by decide +kernel) checked_certTreeRRRLLLL checked_certTreeRRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLRLL : nodesOK entryOK certTreeRRRLLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLRLR : nodesOK entryOK certTreeRRRLLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLRL : nodesOK entryOK certTreeRRRLLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w486, w551, w696, w805, w878, w939]) (by decide +kernel) checked_certTreeRRRLLRLL checked_certTreeRRRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLRRL : nodesOK entryOK certTreeRRRLLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLRRR : nodesOK entryOK certTreeRRRLLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLRR : nodesOK entryOK certTreeRRRLLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w551, w696, w805, w823, w878, w939]) (by decide +kernel) checked_certTreeRRRLLRRL checked_certTreeRRRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLLR : nodesOK entryOK certTreeRRRLLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w551, w663, w696, w878, w915, w939]) (by decide +kernel) checked_certTreeRRRLLRL checked_certTreeRRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLL : nodesOK entryOK certTreeRRRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w696, w850, w878, w939]) (by decide +kernel) checked_certTreeRRRLLL checked_certTreeRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRLLL : nodesOK entryOK certTreeRRRLRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRLLR : nodesOK entryOK certTreeRRRLRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRLL : nodesOK entryOK certTreeRRRLRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w371, w409, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeRRRLRLLL checked_certTreeRRRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRLRL : nodesOK entryOK certTreeRRRLRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRLRR : nodesOK entryOK certTreeRRRLRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRLR : nodesOK entryOK certTreeRRRLRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w409, w527, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeRRRLRLRL checked_certTreeRRRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRL : nodesOK entryOK certTreeRRRLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w409, w409, w551, w696, w775, w878, w939]) (by decide +kernel) checked_certTreeRRRLRLL checked_certTreeRRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRRLL : nodesOK entryOK certTreeRRRLRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRRLR : nodesOK entryOK certTreeRRRLRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRRL : nodesOK entryOK certTreeRRRLRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w409, w551, w636, w696, w878, w878, w939]) (by decide +kernel) checked_certTreeRRRLRRLL checked_certTreeRRRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRRRL : nodesOK entryOK certTreeRRRLRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRRRR : nodesOK entryOK certTreeRRRLRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRRR : nodesOK entryOK certTreeRRRLRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w409, w551, w696, w775, w805, w878, w939]) (by decide +kernel) checked_certTreeRRRLRRRL checked_certTreeRRRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLRR : nodesOK entryOK certTreeRRRLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w409, w551, w636, w696, w878, w939, w985]) (by decide +kernel) checked_certTreeRRRLRRL checked_certTreeRRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRLR : nodesOK entryOK certTreeRRRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w409, w551, w625, w636, w696, w878, w939]) (by decide +kernel) checked_certTreeRRRLRL checked_certTreeRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRL : nodesOK entryOK certTreeRRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w551, w696, w805, w878, w939, w953]) (by decide +kernel) checked_certTreeRRRLL checked_certTreeRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLLLL : nodesOK entryOK certTreeRRRRLLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLLLR : nodesOK entryOK certTreeRRRRLLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLLL : nodesOK entryOK certTreeRRRRLLL = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w551, w696, w775, w805, w878, w939]) (by decide +kernel) checked_certTreeRRRRLLLL checked_certTreeRRRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLLRL : nodesOK entryOK certTreeRRRRLLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLLRR : nodesOK entryOK certTreeRRRRLLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLLR : nodesOK entryOK certTreeRRRRLLR = true :=
  nodesBranch (p := entryOK) (k := [7, w310, w383, w409, w551, w696, w745, w878, w939]) (by decide +kernel) checked_certTreeRRRRLLRL checked_certTreeRRRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLL : nodesOK entryOK certTreeRRRRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w282, w310, w409, w551, w696, w745, w878, w939]) (by decide +kernel) checked_certTreeRRRRLLL checked_certTreeRRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLRLL : nodesOK entryOK certTreeRRRRLRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLRLR : nodesOK entryOK certTreeRRRRLRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLRL : nodesOK entryOK certTreeRRRRLRL = true :=
  nodesBranch (p := entryOK) (k := [7, w310, w409, w486, w551, w670, w696, w878, w939]) (by decide +kernel) checked_certTreeRRRRLRLL checked_certTreeRRRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLRRL : nodesOK entryOK certTreeRRRRLRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLRRR : nodesOK entryOK certTreeRRRRLRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLRR : nodesOK entryOK certTreeRRRRLRR = true :=
  nodesBranch (p := entryOK) (k := [7, w310, w409, w523, w551, w696, w745, w878, w939]) (by decide +kernel) checked_certTreeRRRRLRRL checked_certTreeRRRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRLR : nodesOK entryOK certTreeRRRRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w310, w409, w486, w551, w696, w878, w924, w939]) (by decide +kernel) checked_certTreeRRRRLRL checked_certTreeRRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRL : nodesOK entryOK certTreeRRRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w310, w409, w466, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRRRLL checked_certTreeRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRLLL : nodesOK entryOK certTreeRRRRRLLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRLLR : nodesOK entryOK certTreeRRRRRLLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRLL : nodesOK entryOK certTreeRRRRRLL = true :=
  nodesBranch (p := entryOK) (k := [7, w310, w409, w551, w696, w745, w853, w878, w939]) (by decide +kernel) checked_certTreeRRRRRLLL checked_certTreeRRRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRLRL : nodesOK entryOK certTreeRRRRRLRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRLRR : nodesOK entryOK certTreeRRRRRLRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRLR : nodesOK entryOK certTreeRRRRRLR = true :=
  nodesBranch (p := entryOK) (k := [7, w409, w551, w696, w745, w775, w878, w939]) (by decide +kernel) checked_certTreeRRRRRLRL checked_certTreeRRRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRL : nodesOK entryOK certTreeRRRRRL = true :=
  nodesBranch (p := entryOK) (k := [7, w310, w409, w551, w696, w745, w878, w939, w979]) (by decide +kernel) checked_certTreeRRRRRLL checked_certTreeRRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRRLL : nodesOK entryOK certTreeRRRRRRLL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRRLR : nodesOK entryOK certTreeRRRRRRLR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRRL : nodesOK entryOK certTreeRRRRRRL = true :=
  nodesBranch (p := entryOK) (k := [8, w226, w310, w371, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRRRRRLL checked_certTreeRRRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRRRL : nodesOK entryOK certTreeRRRRRRRL = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRRRR : nodesOK entryOK certTreeRRRRRRRR = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRRR : nodesOK entryOK certTreeRRRRRRR = true :=
  nodesBranch (p := entryOK) (k := [8, w226, w310, w409, w551, w696, w878, w939, w939]) (by decide +kernel) checked_certTreeRRRRRRRL checked_certTreeRRRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRRR : nodesOK entryOK certTreeRRRRRR = true :=
  nodesBranch (p := entryOK) (k := [8, w226, w310, w409, w551, w679, w696, w878, w939]) (by decide +kernel) checked_certTreeRRRRRRL checked_certTreeRRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRRR : nodesOK entryOK certTreeRRRRR = true :=
  nodesBranch (p := entryOK) (k := [8, w136, w310, w409, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRRRRRL checked_certTreeRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRRR : nodesOK entryOK certTreeRRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w310, w409, w551, w685, w696, w745, w878, w939]) (by decide +kernel) checked_certTreeRRRRL checked_certTreeRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRRR : nodesOK entryOK certTreeRRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w409, w551, w696, w775, w878, w939, w953]) (by decide +kernel) checked_certTreeRRRL checked_certTreeRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeRR : nodesOK entryOK certTreeRR = true :=
  nodesBranch (p := entryOK) (k := [7, w226, w310, w409, w551, w696, w878, w939, w988]) (by decide +kernel) checked_certTreeRRL checked_certTreeRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTreeR : nodesOK entryOK certTreeR = true :=
  nodesBranch (p := entryOK) (k := [7, w195, w310, w409, w527, w551, w696, w878, w939]) (by decide +kernel) checked_certTreeRL checked_certTreeRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_certTree : nodesOK entryOK certTree = true :=
  nodesBranch (p := entryOK) (k := [6, w226, w551, w775, w805, w872, w878, w939]) (by decide +kernel) checked_certTreeL checked_certTreeR

theorem certTreeSound : ∀ x, certTree.mem x = true →
    ∃ h, stepOK full table distances negatives [] certTree x h = true := by
  intro x hx
  exact ⟨[], nodesGood certTree checked_certTree hx⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 10 ≤ t :=
  lb_cert target rows full table inputWords distances negatives [] certTree 9 10 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨pt 7 127, pt 7 0, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) certTreeSound (by decide +kernel)

end PEqualNP.Outside.V_meta_104279__k10

open PEqualNP.Outside.V_meta_104279__k10 in
theorem PEqualNP.Outside.V_meta_104279__k10 :
    (PEqualNP.MetaComplexity.HasCircuitSize 7
      (fun x : Fin 7 → Bool =>
        (18446744043644779256 * 18446744073709551616 + 18446743798831644672 : ℕ).testBit
          (PEqualNP.MetaComplexity.tableIndex x)) 10) ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7
      (fun x : Fin 7 → Bool =>
        (18446744043644779256 * 18446744073709551616 + 18446743798831644672 : ℕ).testBit
          (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨upper, lower⟩
