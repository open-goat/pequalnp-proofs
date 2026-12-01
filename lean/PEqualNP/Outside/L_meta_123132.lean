import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123132_aux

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
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)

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

def L_ : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
def M_ : ℕ := 2 ^ 64 - 1
def wd (a b : ℕ) : ℕ := a * 2 ^ 64 + b
def a0 : ℕ := 0
def a1 : ℕ := 65535
def a2 : ℕ := 16711935
def a3 : ℕ := 252645135
def a4 : ℕ := 1431655765
def a5 : ℕ := 2863311530
def a6 : ℕ := 3435973836
def a7 : ℕ := 4278255360
def a8 : ℕ := 4294901760
def a9 : ℕ := 4294967295
def a10 : ℕ := 281470681808895
def a11 : ℕ := 281474976710655
def a12 : ℕ := 4222189076152335
def a13 : ℕ := 23925738098196565
def a14 : ℕ := 47851476196393130
def a15 : ℕ := 57421771435671756
def a16 : ℕ := 71776119077928960
def a17 : ℕ := 71776123356119040
def a18 : ℕ := 71777214294589695
def a19 : ℕ := 71777218572845055
def a20 : ℕ := 217020518514230019
def a21 : ℕ := 361700864190383365
def a22 : ℕ := 723401728380766730
def a23 : ℕ := 868082074056920076
def a24 : ℕ := 1080880403494997760
def a25 : ℕ := 1085086035472220160
def a26 : ℕ := 1085102592571150095
def a27 : ℕ := 1085102596613472255
def a28 : ℕ := 1152657617789587455
def a29 : ℕ := 3038287259199220266
def a30 : ℕ := 3689348814741910323
def a31 : ℕ := 4539697694678990592
def a32 : ℕ := 4557430888798830399
def a33 : ℕ := 4919131752989213764
def a34 : ℕ := 4957412933946328268
def a35 : ℕ := 6124988953138320640
def a36 : ℕ := 6148820867675914240
def a37 : ℕ := 6148914691236517205
def a38 : ℕ := 6148914694099828735
def a39 : ℕ := 6196766167432910335
def a40 : ℕ := 6872316419617283935
def a41 : ℕ := 9259542123273814144
def a42 : ℕ := 9799982325021313024
def a43 : ℕ := 9838113388281462784
def a44 : ℕ := 9838263505978427528
def a45 : ℕ := 12153149036796881064
def a46 : ℕ := 12249790989299875840
def a47 : ℕ := 12249977906276597760
def a48 : ℕ := 12249977906276641280
def a49 : ℕ := 12249977907702726400
def a50 : ℕ := 12286007253059807872
def a51 : ℕ := 12288259087233755784
def a52 : ℕ := 12297266423929547432
def a53 : ℕ := 12297641732488560640
def a54 : ℕ := 12297641735351828480
def a55 : ℕ := 12297641736783462400
def a56 : ℕ := 12297791853048793224
def a57 : ℕ := 12297828652317452800
def a58 : ℕ := 12297828652328550400
def a59 : ℕ := 12297828652328593920
def a60 : ℕ := 12297829236444146312
def a61 : ℕ := 12297829379609722880
def a62 : ℕ := 12297829382472990720
def a63 : ℕ := 12297829382473025672
def a64 : ℕ := 12297829382473034240
def a65 : ℕ := 12297829382473034410
def a66 : ℕ := 12297829382473056255
def a67 : ℕ := 12297829382478605055
def a68 : ℕ := 12297829383904690175
def a69 : ℕ := 12321755120571230975
def a70 : ℕ := 12610271374108307200
def a71 : ℕ := 12659530246663417775
def a72 : ℕ := 13835269164735971328
def a73 : ℕ := 13889101254044418048
def a74 : ℕ := 13889313184910721216
def a75 : ℕ := 13892690936171643084
def a76 : ℕ := 14468025737162571968
def a77 : ℕ := 14468034567615334600
def a78 : ℕ := 14699749187159851008
def a79 : ℕ := 14699973487531969536
def a80 : ℕ := 14738254668489084040
def a81 : ℕ := 14754017507706719424
def a82 : ℕ := 14756269341880667336
def a83 : ℕ := 14757170078986272768
def a84 : ℕ := 14757170082422194176
def a85 : ℕ := 14757320200119158920
def a86 : ℕ := 14757382013086384320
def a87 : ℕ := 14757382013288448000
def a88 : ℕ := 14757382013288497344
def a89 : ℕ := 14757390843741259976
def a90 : ℕ := 14757394382794312704
def a91 : ℕ := 14757395207428033728
def a92 : ℕ := 14757395255531667456
def a93 : ℕ := 14757395258967588864
def a94 : ℕ := 14757395258967623816
def a95 : ℕ := 14757395258967638208
def a96 : ℕ := 14757395258967641088
def a97 : ℕ := 14757395258967641292
def a98 : ℕ := 14757395259826634751
def a99 : ℕ := 14771750701826559231
def a100 : ℕ := 14974415777481871311
def a101 : ℕ := 15987178197214944733
def a102 : ℕ := 16861734294521965056
def a103 : ℕ := 16909585770718358186
def a104 : ℕ := 16915778314696714944
def a105 : ℕ := 16927342153366634496
def a106 : ℕ := 16927529800487840426
def a107 : ℕ := 16927600440168677376
def a108 : ℕ := 16927600444109941482
def a109 : ℕ := 17072280789786094828
def a110 : ℕ := 17149894301996591616
def a111 : ℕ := 17149969068787297792
def a112 : ℕ := 17197820544983690922
def a113 : ℕ := 17207390840222969548
def a114 : ℕ := 17216698429492559872
def a115 : ℕ := 17216886076613765802
def a116 : ℕ := 17216923606038006988
def a117 : ℕ := 17216961131453612032
def a118 : ℕ := 17216961135462248174
def a119 : ℕ := 17361641481138339840
def a120 : ℕ := 17361641481138401520
def a121 : ℕ := 17361641481138405375
def a122 : ℕ := 17361641481188930547
def a123 : ℕ := 17433981653976478193
def a124 : ℕ := 17577817561837401072
def a125 : ℕ := 17938111029669066992
def a126 : ℕ := 18014673391583296000
def a127 : ℕ := 18082217421685453040
def a128 : ℕ := 18082228416801733360
def a129 : ℕ := 18084767257870336000
def a130 : ℕ := 18085043209519168250
def a131 : ℕ := 18158790778715962368
def a132 : ℕ := 18216212550151634124
def a133 : ℕ := 18229445395933298688
def a134 : ℕ := 18229670572478745804
def a135 : ℕ := 18229723555195321596
def a136 : ℕ := 18302908165848628736
def a137 : ℕ := 18374123533996261376
def a138 : ℕ := 18374403900871474942
def a139 : ℕ := 18374686479671623680
def a140 : ℕ := 18374686483949813760
def a141 : ℕ := 18374873399500515840
def a142 : ℕ := 18374873400926535680
def a143 : ℕ := 18374873400926579200
def a144 : ℕ := 18374910784321932288
def a145 : ℕ := 18374948167717285376
def a146 : ℕ := 18374966855136706560
def a147 : ℕ := 18374966859414896640
def a148 : ℕ := 18374966859414940160
def a149 : ℕ := 18374966859414948864
def a150 : ℕ := 18374966859414961920
def a151 : ℕ := 18374966859414962175
def a152 : ℕ := 18374966859420532565
def a153 : ℕ := 18374966859431673855
def a154 : ℕ := 18376374255773679365
def a155 : ℕ := 18379189048491114255
def a156 : ℕ := 18394107449893519172
def a157 : ℕ := 18398892232440938240
def a158 : ℕ := 18398892597513158485
def a159 : ℕ := 18410996206198128512
def a160 : ℕ := 18413248040372076424
def a161 : ℕ := 18422537230001766400
def a162 : ℕ := 18422724877122972330
def a163 : ℕ := 18422817605466914560
def a164 : ℕ := 18422818335611355050
def a165 : ℕ := 18429010054955990784
def a166 : ℕ := 18429010879589711808
def a167 : ℕ := 18432107379212156928
def a168 : ℕ := 18432332555757604044
def a169 : ℕ := 18432387754663935744
def a170 : ℕ := 18432387754677305088
def a171 : ℕ := 18432388630850633676
def a172 : ℕ := 18441677528422547456
def a173 : ℕ := 18441958926089912302
def a174 : ℕ := 18442521884633399280
def a175 : ℕ := 18445618178097414144
def a176 : ℕ := 18445899635894321148
def a177 : ℕ := 18446462598732840960
def a178 : ℕ := 18446462601596108800
def a179 : ℕ := 18446462602168762368
def a180 : ℕ := 18446462602741415936
def a181 : ℕ := 18446462603011031040
def a182 : ℕ := 18446462603024400384
def a183 : ℕ := 18446462603027742720
def a184 : ℕ := 18446462603027808255
def a185 : ℕ := 18446463698244403455
def a186 : ℕ := 18446479160126672655
def a187 : ℕ := 18446556426588345685
def a188 : ℕ := 18446612720724707464
def a189 : ℕ := 18446649520004508160
def a190 : ℕ := 18446650248717314730
def a191 : ℕ := 18446650250148904960
def a192 : ℕ := 18446650250148948650
def a193 : ℕ := 18446674533894045888
def a194 : ℕ := 18446686903399861248
def a195 : ℕ := 18446687778714209484
def a196 : ℕ := 18446687779573137408
def a197 : ℕ := 18446687779573189836
def a198 : ℕ := 18446725308997431022
def a199 : ℕ := 18446727516610621680
def a200 : ℕ := 18446740762289765628
def a201 : ℕ := 18446742978476179200
def a202 : ℕ := 18446742978492825600
def a203 : ℕ := 18446742978492890880
def a204 : ℕ := 18446743708637331370
def a205 : ℕ := 18446743854666219468
def a206 : ℕ := 18446744069414584320
def a207 : ℕ := 18446744069498799365
def a208 : ℕ := 18446744070846218240
def a209 : ℕ := 18446744072266711040
def a210 : ℕ := 18446744072648392704
def a211 : ℕ := 18446744072837136384
def a212 : ℕ := 18446744073692774400
def a213 : ℕ := 18446744073692839680
def a214 : ℕ := 18446744073709486080
def a215 : ℕ := 18446744073709529770
def a216 : ℕ := 18446744073709538508
def a217 : ℕ := 18446744073709551360
def a218 : ℕ := 18446744073709551615
def TT : ℕ := 16927037313765081088
def Y_ : ℕ := 16927037313765081088
def XS_ : List ℕ := [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]
def PD_ : List (ℕ × ℕ) := [(1,2277871023764275200),(2,1176231635649036288),(4,308044043372986368),(8,565330072748032),(16,171798751936),(32,2681536)]
def PM_ : List (ℕ × ℕ) := [(0,16927037313765081088),(1,16927037313765081088),(2,16927037313765081088),(3,16927037313765081088),(4,16927037313765081088),(5,16927037313765081088),(6,16927037313765081088),(7,16927037313765081088),(8,16927037313765081088),(9,16927037313765081088),(10,16927037313765081088),(11,16927037313765081088),(12,16927037313765081088),(13,16927037313765081088),(14,16927037313765081088),(15,16927037313765081088),(16,16927037313765081088),(17,16927037313765081088),(18,16927037313765081088),(19,16927037313765081088),(20,16927037313765081088),(21,16927037313765081088),(24,16927037313765081088),(26,16927037313765081088),(28,16927037313765081088),(32,16927037313765081088),(33,16927037313765081088),(34,16927037313765081088),(35,16927037313765081088),(36,16927037313765081088),(37,16927037313765081088),(40,16927037313765081088),(42,16927037313765081088),(44,16927037313765081088),(48,16927037313765081088),(49,16927037313765081088),(50,16927037313765081088),(52,16927037313765081088),(56,16927037313765081088),(58,16927037313765081088),(60,16927037313765081088)]
def G_ : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31,32,33,36,37,34,35,38,39,40,41,44,45,42,43,46,47,48,49,52,53,50,51,54,55,56,57,60,61,58,59,62,63],[0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,32,33,36,37,34,35,38,39,40,41,44,45,42,43,46,47,16,17,20,21,18,19,22,23,24,25,28,29,26,27,30,31,48,49,52,53,50,51,54,55,56,57,60,61,58,59,62,63]]

noncomputable def T_cert : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [3,a45,a104,a183,a206] BT.lf) [4,a45,a48,a74,a183,a206] (BT.nd BT.lf [4,a48,a53,a97,a120,a214] BT.lf)) [4,a48,a54,a93,a120,a206] (BT.nd (BT.nd BT.lf [4,a48,a55,a97,a120,a206] BT.lf) [4,a48,a97,a105,a120,a206] BT.lf)) [4,a52,a74,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [4,a54,a61,a93,a120,a150] BT.lf) [4,a54,a113,a128,a183,a206] (BT.nd BT.lf [4,a57,a97,a120,a150,a214] BT.lf)) [4,a62,a93,a120,a150,a177] (BT.nd (BT.nd BT.lf [4,a65,a74,a150,a175,a206] BT.lf) [4,a65,a93,a120,a147,a177] BT.lf))) [4,a65,a104,a135,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,a65,a113,a128,a183,a206] BT.lf) [4,a97,a102,a105,a120,a206] (BT.nd BT.lf [4,a97,a105,a107,a120,a150] BT.lf)) [4,a108,a135,a166,a183,a206] (BT.nd (BT.nd BT.lf [4,a108,a171,a174,a183,a206] BT.lf) [5,a14,a48,a97,a120,a183,a206] BT.lf)) [5,a17,a65,a97,a120,a150,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a29,a97,a120,a150,a183,a206] BT.lf) [5,a31,a65,a97,a120,a183,a206] (BT.nd BT.lf [5,a34,a48,a65,a120,a183,a206] BT.lf)) [5,a34,a65,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [5,a45,a48,a97,a120,a183,a206] BT.lf) [5,a45,a65,a74,a150,a183,a206] BT.lf)))) [5,a47,a62,a97,a120,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a47,a65,a97,a120,a183,a206] BT.lf) [5,a48,a53,a97,a120,a183,a206] (BT.nd BT.lf [5,a48,a54,a84,a97,a120,a206] BT.lf)) [5,a48,a54,a97,a120,a183,a206] (BT.nd (BT.nd BT.lf [5,a48,a54,a97,a120,a206,a214] BT.lf) [5,a48,a54,a97,a128,a183,a206] BT.lf)) [5,a48,a56,a97,a120,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a48,a59,a97,a120,a183,a206] BT.lf) [5,a48,a62,a97,a120,a183,a206] (BT.nd BT.lf [5,a48,a65,a74,a135,a183,a206] BT.lf)) [5,a48,a65,a77,a120,a183,a206] (BT.nd (BT.nd BT.lf [5,a48,a65,a88,a120,a183,a206] BT.lf) [5,a48,a65,a93,a120,a183,a206] BT.lf))) [5,a48,a65,a97,a114,a120,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a48,a65,a97,a120,a177,a214] BT.lf) [5,a48,a65,a97,a120,a183,a206] (BT.nd BT.lf [5,a48,a65,a97,a120,a183,a209] BT.lf)) [5,a48,a65,a97,a120,a183,a212] (BT.nd (BT.nd BT.lf [5,a48,a65,a97,a125,a183,a206] BT.lf) [5,a48,a65,a97,a127,a183,a206] BT.lf)) [5,a48,a65,a97,a128,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a48,a65,a113,a128,a183,a206] BT.lf) [5,a48,a68,a97,a120,a183,a206] BT.lf) [5,a48,a97,a108,a120,a183,a206] (BT.nd (BT.nd BT.lf [5,a49,a65,a97,a120,a183,a206] BT.lf) [5,a50,a65,a97,a120,a183,a206] BT.lf))))) [5,a52,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a53,a65,a97,a120,a150,a214] BT.lf) [5,a54,a61,a97,a120,a150,a214] (BT.nd BT.lf [5,a54,a65,a93,a120,a150,a206] BT.lf)) [5,a55,a65,a97,a120,a150,a206] (BT.nd (BT.nd BT.lf [5,a57,a97,a120,a150,a183,a206] BT.lf) [5,a58,a97,a120,a150,a183,a206] BT.lf)) [5,a58,a97,a120,a150,a202,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a59,a97,a120,a150,a183,a206] BT.lf) [5,a59,a97,a120,a150,a206,a214] (BT.nd BT.lf [5,a60,a97,a120,a150,a183,a206] BT.lf)) [5,a62,a93,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [5,a62,a97,a120,a147,a183,a206] BT.lf) [5,a62,a97,a120,a150,a177,a214] BT.lf))) [5,a62,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a63,a97,a120,a150,a183,a206] BT.lf) [5,a64,a97,a120,a150,a183,a206] (BT.nd BT.lf [5,a65,a70,a97,a120,a183,a206] BT.lf)) [5,a65,a74,a109,a150,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a74,a133,a150,a183,a206] BT.lf) [5,a65,a74,a134,a150,a183,a206] BT.lf)) [5,a65,a74,a135,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a74,a135,a166,a183,a206] BT.lf) [5,a65,a74,a150,a176,a183,a206] BT.lf) [5,a65,a74,a171,a174,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a75,a120,a150,a183,a206] BT.lf) [5,a65,a76,a120,a150,a183,a206] BT.lf)))) [5,a65,a77,a120,a126,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a77,a120,a129,a150,a206] BT.lf) [5,a65,a77,a120,a150,a183,a206] (BT.nd BT.lf [5,a65,a77,a150,a174,a183,a206] BT.lf)) [5,a65,a82,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a86,a120,a150,a183,a206] BT.lf) [5,a65,a87,a120,a150,a183,a206] BT.lf)) [5,a65,a88,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a89,a120,a150,a183,a206] BT.lf) [5,a65,a91,a120,a150,a183,a206] (BT.nd BT.lf [5,a65,a93,a119,a150,a183,a206] BT.lf)) [5,a65,a93,a120,a147,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a93,a120,a150,a177,a214] BT.lf) [5,a65,a93,a120,a150,a183,a206] BT.lf))) [5,a65,a94,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a95,a120,a150,a183,a206] BT.lf) [5,a65,a96,a120,a150,a183,a206] (BT.nd BT.lf [5,a65,a97,a102,a120,a183,a206] BT.lf)) [5,a65,a97,a104,a120,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a97,a105,a120,a150,a206] BT.lf) [5,a65,a97,a110,a120,a183,a206] BT.lf)) [5,a65,a97,a111,a114,a120,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a97,a111,a120,a183,a206] BT.lf) [5,a65,a97,a113,a128,a183,a206] BT.lf) [5,a65,a97,a114,a117,a120,a150] (BT.nd (BT.nd BT.lf [5,a65,a97,a114,a120,a150,a206] BT.lf) [5,a65,a97,a120,a136,a183,a206] BT.lf)))))) [5,a65,a97,a120,a137,a150,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a141,a183,a206] BT.lf) [5,a65,a97,a120,a142,a183,a206] (BT.nd BT.lf [5,a65,a97,a120,a143,a183,a206] BT.lf)) [5,a65,a97,a120,a145,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a147,a177,a214] BT.lf) [5,a65,a97,a120,a147,a183,a206] BT.lf)) [5,a65,a97,a120,a147,a183,a212] (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a148,a183,a206] BT.lf) [5,a65,a97,a120,a149,a183,a206] (BT.nd BT.lf [5,a65,a97,a120,a150,a172,a206] BT.lf)) [5,a65,a97,a120,a150,a175,a206] (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a150,a177,a214] BT.lf) [5,a65,a97,a120,a150,a180,a206] BT.lf))) [5,a65,a97,a120,a150,a181,a214] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a150,a182,a206] BT.lf) [5,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [5,a65,a97,a120,a150,a183,a207] BT.lf)) [5,a65,a97,a120,a150,a183,a208] (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a150,a183,a209] BT.lf) [5,a65,a97,a120,a150,a183,a210] BT.lf)) [5,a65,a97,a120,a150,a183,a211] (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a150,a183,a212] BT.lf) [5,a65,a97,a120,a150,a201,a214] BT.lf) [5,a65,a97,a120,a151,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a152,a183,a206] BT.lf) [5,a65,a97,a120,a154,a183,a206] BT.lf)))) [5,a65,a97,a120,a156,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a157,a183,a206] BT.lf) [5,a65,a97,a120,a158,a183,a206] (BT.nd BT.lf [5,a65,a97,a120,a159,a183,a206] BT.lf)) [5,a65,a97,a120,a165,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a97,a120,a166,a183,a206] BT.lf) [5,a65,a97,a120,a169,a183,a206] BT.lf)) [5,a65,a97,a121,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a97,a122,a150,a183,a206] BT.lf) [5,a65,a97,a123,a150,a183,a206] (BT.nd BT.lf [5,a65,a97,a124,a150,a183,a206] BT.lf)) [5,a65,a97,a125,a150,a183,a206] (BT.nd (BT.nd BT.lf [5,a65,a97,a126,a128,a183,a206] BT.lf) [5,a65,a97,a127,a150,a183,a206] BT.lf))) [5,a65,a97,a128,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a65,a97,a128,a171,a183,a206] BT.lf) [5,a65,a113,a128,a150,a183,a206] (BT.nd BT.lf [5,a65,a113,a128,a183,a206] BT.lf)) [5,a66,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [5,a67,a97,a120,a150,a183,a206] BT.lf) [5,a74,a108,a135,a150,a183,a206] BT.lf)) [5,a77,a108,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [5,a97,a102,a108,a120,a183,a206] BT.lf) [5,a97,a103,a120,a150,a183,a206] BT.lf) [5,a97,a105,a108,a120,a150,a206] (BT.nd (BT.nd BT.lf [5,a97,a106,a120,a150,a183,a206] BT.lf) [5,a97,a108,a120,a150,a183,a206] BT.lf))))) [5,a97,a108,a120,a166,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,a97,a108,a150,a174,a183,a206] BT.lf) [6,a0,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a1,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a2,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a3,a65,a97,a120,a150,a183,a206] BT.lf) [6,a4,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a5,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a6,a65,a97,a120,a150,a183,a206] BT.lf) [6,a7,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a8,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a9,a10,a65,a97,a120,a150] (BT.nd (BT.nd BT.lf [6,a9,a18,a65,a97,a120,a183] BT.lf) [6,a9,a26,a65,a97,a150,a183] BT.lf))) [6,a9,a37,a97,a120,a150,a183] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a9,a48,a65,a97,a120,a183] BT.lf) [6,a9,a48,a65,a97,a120,a183,a206] (BT.nd BT.lf [6,a9,a65,a97,a120,a150,a183] BT.lf)) [6,a9,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a11,a65,a97,a120,a150,a183,a206] BT.lf) [6,a12,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a13,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a14,a65,a97,a120,a150,a183,a206] BT.lf) [6,a14,a65,a97,a120,a183,a206] BT.lf) [6,a15,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a16,a65,a97,a120,a150,a183,a206] BT.lf) [6,a18,a26,a65,a97,a183,a206] BT.lf)))) [6,a18,a37,a97,a120,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a18,a48,a65,a97,a120,a183,a206] BT.lf) [6,a18,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a18,a65,a97,a120,a183,a206] BT.lf)) [6,a19,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a20,a65,a97,a120,a150,a183,a206] BT.lf) [6,a21,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a22,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a23,a65,a97,a120,a150,a183,a206] BT.lf) [6,a24,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a25,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a26,a30,a65,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a26,a37,a97,a150,a183,a206] BT.lf) [6,a26,a48,a65,a97,a120,a183,a206] BT.lf))) [6,a26,a48,a65,a97,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a26,a65,a97,a120,a150,a183,a206] BT.lf) [6,a26,a65,a97,a150,a183,a206] (BT.nd BT.lf [6,a27,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a28,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a32,a65,a97,a120,a150,a183,a206] BT.lf) [6,a33,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a35,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a36,a65,a97,a120,a150,a183,a206] BT.lf) [6,a37,a48,a65,a97,a120,a183,a206] BT.lf) [6,a37,a48,a97,a120,a183,a206] (BT.nd (BT.nd BT.lf [6,a37,a65,a97,a120,a150,a183,a206] BT.lf) [6,a37,a65,a97,a120,a158,a183,a206] BT.lf))))))) [6,a37,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a37,a97,a120,a158,a183,a206] BT.lf) [6,a38,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a39,a48,a65,a97,a120,a183,a206] BT.lf)) [6,a39,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a39,a65,a97,a120,a183,a206] BT.lf) [6,a40,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a41,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a42,a48,a65,a97,a120,a183,a206] BT.lf) [6,a42,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a43,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a44,a48,a65,a97,a120,a183,a206] (BT.nd (BT.nd BT.lf [6,a44,a65,a74,a120,a150,a183,a206] BT.lf) [6,a44,a65,a97,a120,a150,a183,a206] BT.lf))) [6,a45,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a46,a48,a65,a97,a120,a183,a206] BT.lf) [6,a46,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a48,a48,a65,a97,a120,a183,a206] BT.lf)) [6,a48,a54,a65,a97,a120,a183,a206] (BT.nd (BT.nd BT.lf [6,a48,a54,a97,a120,a150,a183,a206] BT.lf) [6,a48,a54,a97,a120,a183,a206] BT.lf)) [6,a48,a65,a65,a97,a120,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a48,a65,a74,a97,a120,a183,a206] BT.lf) [6,a48,a65,a79,a97,a120,a183,a206] BT.lf) [6,a48,a65,a84,a97,a120,a183,a206] (BT.nd (BT.nd BT.lf [6,a48,a65,a97,a97,a120,a183,a206] BT.lf) [6,a48,a65,a97,a113,a120,a183,a206] BT.lf)))) [6,a48,a65,a97,a118,a120,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a48,a65,a97,a120,a135,a183,a206] BT.lf) [6,a48,a65,a97,a120,a140,a183,a206] (BT.nd BT.lf [6,a48,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a48,a65,a97,a120,a164,a183,a206] (BT.nd (BT.nd BT.lf [6,a48,a65,a97,a120,a171,a183,a206] BT.lf) [6,a48,a65,a97,a120,a177,a183,a206] BT.lf)) [6,a48,a65,a97,a120,a183,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a48,a65,a97,a120,a183,a189,a206] BT.lf) [6,a48,a65,a97,a120,a183,a192,a206] (BT.nd BT.lf [6,a48,a65,a97,a120,a183,a197,a206] BT.lf)) [6,a48,a65,a97,a120,a183,a203,a206] (BT.nd (BT.nd BT.lf [6,a48,a65,a97,a120,a183,a206] BT.lf) [6,a48,a65,a97,a120,a183,a206,a214] BT.lf))) [6,a48,a65,a97,a128,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a48,a65,a97,a128,a183,a206] BT.lf) [6,a48,a97,a120,a164,a183,a206] (BT.nd BT.lf [6,a51,a65,a97,a120,a150,a183,a206] BT.lf)) [6,a53,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a54,a61,a97,a120,a150,a183,a206] BT.lf) [6,a54,a65,a84,a97,a120,a150,a206] BT.lf)) [6,a54,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a54,a65,a97,a120,a150,a206,a214] BT.lf) [6,a54,a97,a120,a150,a192,a206] BT.lf) [6,a56,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a59,a65,a97,a120,a150,a183,a206] BT.lf) [6,a59,a97,a120,a150,a183,a203,a206] BT.lf))))) [6,a59,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a62,a65,a97,a120,a150,a183,a206] BT.lf) [6,a62,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a62,a97,a120,a150,a183,a206,a214] BT.lf)) [6,a65,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a68,a97,a120,a150,a183,a206] BT.lf) [6,a65,a69,a97,a120,a150,a183,a206] BT.lf)) [6,a65,a71,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a72,a97,a120,a150,a183,a206] BT.lf) [6,a65,a73,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a65,a74,a84,a120,a150,a183,a206] BT.lf)) [6,a65,a74,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a74,a97,a120,a166,a183,a206] BT.lf) [6,a65,a74,a97,a135,a150,a183,a206] BT.lf))) [6,a65,a74,a97,a150,a174,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a74,a135,a150,a183,a206] BT.lf) [6,a65,a77,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a65,a77,a120,a130,a150,a183,a206] BT.lf)) [6,a65,a77,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a78,a97,a120,a150,a183,a206] BT.lf) [6,a65,a79,a97,a120,a150,a183,a206] BT.lf)) [6,a65,a79,a120,a171,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a80,a97,a120,a150,a183,a206] BT.lf) [6,a65,a81,a97,a120,a150,a183,a206] BT.lf) [6,a65,a83,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a84,a92,a120,a150,a183,a206] BT.lf) [6,a65,a84,a97,a120,a150,a183,a206] BT.lf)))) [6,a65,a84,a120,a150,a197,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a85,a97,a120,a150,a183,a206] BT.lf) [6,a65,a88,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a65,a88,a120,a150,a183,a199,a206] BT.lf)) [6,a65,a88,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a90,a97,a120,a150,a183,a206] BT.lf) [6,a65,a93,a97,a120,a150,a183,a206] BT.lf)) [6,a65,a93,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a93,a120,a150,a183,a206,a214] BT.lf) [6,a65,a97,a97,a120,a150,a183,a206] (BT.nd BT.lf [6,a65,a97,a98,a120,a150,a183,a206] BT.lf)) [6,a65,a97,a99,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a100,a120,a150,a183,a206] BT.lf) [6,a65,a97,a101,a120,a150,a183,a206] BT.lf))) [6,a65,a97,a108,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a109,a120,a150,a183,a206] BT.lf) [6,a65,a97,a111,a118,a120,a183,a206] (BT.nd BT.lf [6,a65,a97,a111,a120,a150,a183,a206] BT.lf)) [6,a65,a97,a111,a120,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a112,a120,a150,a183,a206] BT.lf) [6,a65,a97,a113,a120,a150,a183,a206] BT.lf)) [6,a65,a97,a114,a118,a120,a150,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a114,a120,a150,a183,a206] BT.lf) [6,a65,a97,a114,a120,a150,a206] BT.lf) [6,a65,a97,a115,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a116,a120,a150,a183,a206] BT.lf) [6,a65,a97,a118,a120,a150,a183,a206] BT.lf)))))) [6,a65,a97,a120,a131,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a132,a150,a183,a206] BT.lf) [6,a65,a97,a120,a133,a150,a183,a206] (BT.nd BT.lf [6,a65,a97,a120,a134,a150,a183,a206] BT.lf)) [6,a65,a97,a120,a135,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a138,a150,a183,a206] BT.lf) [6,a65,a97,a120,a139,a150,a183,a206] BT.lf)) [6,a65,a97,a120,a140,a146,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a140,a150,a183,a206] BT.lf) [6,a65,a97,a120,a140,a150,a183,a212] (BT.nd BT.lf [6,a65,a97,a120,a143,a150,a183,a206] BT.lf)) [6,a65,a97,a120,a143,a183,a192,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a143,a183,a206] BT.lf) [6,a65,a97,a120,a144,a150,a183,a206] BT.lf))) [6,a65,a97,a120,a147,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a147,a183,a206] BT.lf) [6,a65,a97,a120,a147,a183,a206,a214] (BT.nd BT.lf [6,a65,a97,a120,a150,a150,a183,a206] BT.lf)) [6,a65,a97,a120,a150,a153,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a155,a183,a206] BT.lf) [6,a65,a97,a120,a150,a158,a183,a206] BT.lf)) [6,a65,a97,a120,a150,a160,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a161,a183,a206] BT.lf) [6,a65,a97,a120,a150,a162,a183,a206] BT.lf) [6,a65,a97,a120,a150,a163,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a164,a183,a206] BT.lf) [6,a65,a97,a120,a150,a166,a183,a206] BT.lf)))) [6,a65,a97,a120,a150,a167,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a168,a183,a206] BT.lf) [6,a65,a97,a120,a150,a170,a183,a206] (BT.nd BT.lf [6,a65,a97,a120,a150,a171,a183,a206] BT.lf)) [6,a65,a97,a120,a150,a173,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a176,a183,a206] BT.lf) [6,a65,a97,a120,a150,a177,a183,a206] BT.lf)) [6,a65,a97,a120,a150,a177,a183,a214] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a177,a214] BT.lf) [6,a65,a97,a120,a150,a178,a183,a206] (BT.nd BT.lf [6,a65,a97,a120,a150,a179,a183,a206] BT.lf)) [6,a65,a97,a120,a150,a181,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a183,a206] BT.lf) [6,a65,a97,a120,a150,a183,a184,a206] BT.lf))) [6,a65,a97,a120,a150,a183,a185,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a186,a206] BT.lf) [6,a65,a97,a120,a150,a183,a187,a206] (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a188,a206] BT.lf)) [6,a65,a97,a120,a150,a183,a189,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a190,a206] BT.lf) [6,a65,a97,a120,a150,a183,a191,a206] BT.lf)) [6,a65,a97,a120,a150,a183,a192,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a193,a206] BT.lf) [6,a65,a97,a120,a150,a183,a194,a206] BT.lf) [6,a65,a97,a120,a150,a183,a195,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a196,a206] BT.lf) [6,a65,a97,a120,a150,a183,a197,a206] BT.lf))))) [6,a65,a97,a120,a150,a183,a198,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a200,a206] BT.lf) [6,a65,a97,a120,a150,a183,a201,a206] (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a202,a206] BT.lf)) [6,a65,a97,a120,a150,a183,a203,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a204,a206] BT.lf) [6,a65,a97,a120,a150,a183,a205,a206] BT.lf)) [6,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a206,a214] BT.lf) [6,a65,a97,a120,a150,a183,a206,a215] (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a206,a216] BT.lf)) [6,a65,a97,a120,a150,a183,a206,a217] (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a150,a183,a206,a218] BT.lf) [6,a65,a97,a120,a150,a183,a212] BT.lf))) [6,a65,a97,a120,a150,a183,a213,a214] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,a65,a97,a120,a158,a183,a206] BT.lf) [6,a65,a97,a120,a166,a183,a206] (BT.nd BT.lf [6,a65,a97,a120,a171,a174,a183,a206] BT.lf)) [6,a65,a97,a128,a150,a183,a206] (BT.nd (BT.nd BT.lf [6,a65,a97,a130,a150,a174,a183,a206] BT.lf) [6,a74,a97,a108,a120,a150,a183,a206] BT.lf)) [6,a97,a108,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [6,a97,a118,a120,a130,a150,a183,a206] BT.lf) [7,a9,a65,a97,a120,a150,a183] BT.lf) [7,a9,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [7,a18,a65,a97,a120,a150,a183,a206] BT.lf) [7,a18,a65,a97,a120,a183,a206] BT.lf)))) [7,a26,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,a26,a65,a97,a150,a183,a206] BT.lf) [7,a37,a65,a97,a120,a150,a183,a206] (BT.nd BT.lf [7,a37,a97,a120,a150,a183,a206] BT.lf)) [7,a44,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [7,a48,a65,a97,a120,a150,a183,a206] BT.lf) [7,a48,a65,a97,a120,a183,a206] BT.lf)) [7,a54,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd (BT.nd BT.lf [7,a65,a65,a97,a120,a150,a183,a206] BT.lf) [7,a65,a74,a97,a120,a150,a183,a206] (BT.nd BT.lf [7,a65,a79,a97,a120,a150,a183,a206] BT.lf)) [7,a65,a84,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [7,a65,a97,a97,a120,a150,a183,a206] BT.lf) [7,a65,a97,a118,a120,a150,a183,a206] BT.lf))) [7,a65,a97,a120,a135,a150,a183,a206] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,a65,a97,a120,a140,a150,a183,a206] BT.lf) [7,a65,a97,a120,a150,a150,a183,a206] (BT.nd BT.lf [7,a65,a97,a120,a150,a164,a183,a206] BT.lf)) [7,a65,a97,a120,a150,a171,a183,a206] (BT.nd (BT.nd BT.lf [7,a65,a97,a120,a150,a177,a183,a206] BT.lf) [7,a65,a97,a120,a150,a183,a183,a206] BT.lf)) [7,a65,a97,a120,a150,a183,a192,a206] (BT.nd (BT.nd (BT.nd BT.lf [7,a65,a97,a120,a150,a183,a197,a206] BT.lf) [7,a65,a97,a120,a150,a183,a203,a206] BT.lf) [7,a65,a97,a120,a150,a183,a206] (BT.nd (BT.nd BT.lf [7,a65,a97,a120,a150,a183,a206,a214] BT.lf) [8,a65,a97,a120,a150,a183,a206] BT.lf))))))))

noncomputable def K_0 : List (List ℕ × List (ℕ × ℕ)) := [
([3,a45,a104,a183,a206],[]),
([4,a45,a48,a74,a183,a206],[]),
([4,a48,a53,a97,a120,a214],[]),
([4,a48,a54,a93,a120,a206],[]),
([4,a48,a55,a97,a120,a206],[]),
([4,a48,a97,a105,a120,a206],[]),
([4,a52,a74,a150,a183,a206],[]),
([4,a54,a61,a93,a120,a150],[]),
([4,a54,a113,a128,a183,a206],[]),
([4,a57,a97,a120,a150,a214],[]),
([4,a62,a93,a120,a150,a177],[]),
([4,a65,a74,a150,a175,a206],[]),
([4,a65,a93,a120,a147,a177],[]),
([4,a65,a104,a135,a183,a206],[]),
([4,a65,a113,a128,a183,a206],[]),
([4,a97,a102,a105,a120,a206],[]),
([4,a97,a105,a107,a120,a150],[]),
([4,a108,a135,a166,a183,a206],[]),
([4,a108,a171,a174,a183,a206],[]),
([5,a14,a48,a97,a120,a183,a206],[]),
([5,a17,a65,a97,a120,a150,a206],[]),
([5,a29,a97,a120,a150,a183,a206],[]),
([5,a31,a65,a97,a120,a183,a206],[]),
([5,a34,a48,a65,a120,a183,a206],[]),
([5,a34,a65,a120,a150,a183,a206],[]),
([5,a45,a48,a97,a120,a183,a206],[]),
([5,a45,a65,a74,a150,a183,a206],[]),
([5,a47,a62,a97,a120,a183,a206],[]),
([5,a47,a65,a97,a120,a183,a206],[]),
([5,a48,a53,a97,a120,a183,a206],[])
]
noncomputable def K_1 : List (List ℕ × List (ℕ × ℕ)) := [
([5,a48,a54,a84,a97,a120,a206],[]),
([5,a48,a54,a97,a120,a183,a206],[]),
([5,a48,a54,a97,a120,a206,a214],[(196,2)]),
([5,a48,a54,a97,a128,a183,a206],[]),
([5,a48,a56,a97,a120,a183,a206],[]),
([5,a48,a59,a97,a120,a183,a206],[]),
([5,a48,a62,a97,a120,a183,a206],[]),
([5,a48,a65,a74,a135,a183,a206],[]),
([5,a48,a65,a77,a120,a183,a206],[]),
([5,a48,a65,a88,a120,a183,a206],[]),
([5,a48,a65,a93,a120,a183,a206],[(180,1)]),
([5,a48,a65,a97,a114,a120,a206],[]),
([5,a48,a65,a97,a120,a177,a214],[]),
([5,a48,a65,a97,a120,a183,a206],[]),
([5,a48,a65,a97,a120,a183,a209],[]),
([5,a48,a65,a97,a120,a183,a212],[]),
([5,a48,a65,a97,a125,a183,a206],[]),
([5,a48,a65,a97,a127,a183,a206],[]),
([5,a48,a65,a97,a128,a183,a206],[]),
([5,a48,a65,a113,a128,a183,a206],[]),
([5,a48,a68,a97,a120,a183,a206],[]),
([5,a48,a97,a108,a120,a183,a206],[(188,1)]),
([5,a49,a65,a97,a120,a183,a206],[]),
([5,a50,a65,a97,a120,a183,a206],[]),
([5,a52,a97,a120,a150,a183,a206],[]),
([5,a53,a65,a97,a120,a150,a214],[]),
([5,a54,a61,a97,a120,a150,a214],[(196,2)]),
([5,a54,a65,a93,a120,a150,a206],[]),
([5,a55,a65,a97,a120,a150,a206],[]),
([5,a57,a97,a120,a150,a183,a206],[])
]
noncomputable def K_2 : List (List ℕ × List (ℕ × ℕ)) := [
([5,a58,a97,a120,a150,a183,a206],[]),
([5,a58,a97,a120,a150,a202,a206],[]),
([5,a59,a97,a120,a150,a183,a206],[]),
([5,a59,a97,a120,a150,a206,a214],[]),
([5,a60,a97,a120,a150,a183,a206],[]),
([5,a62,a93,a120,a150,a183,a206],[]),
([5,a62,a97,a120,a147,a183,a206],[]),
([5,a62,a97,a120,a150,a177,a214],[(188,2)]),
([5,a62,a97,a120,a150,a183,a206],[]),
([5,a63,a97,a120,a150,a183,a206],[]),
([5,a64,a97,a120,a150,a183,a206],[]),
([5,a65,a70,a97,a120,a183,a206],[]),
([5,a65,a74,a109,a150,a183,a206],[]),
([5,a65,a74,a133,a150,a183,a206],[]),
([5,a65,a74,a134,a150,a183,a206],[]),
([5,a65,a74,a135,a150,a183,a206],[]),
([5,a65,a74,a135,a166,a183,a206],[]),
([5,a65,a74,a150,a176,a183,a206],[(196,1)]),
([5,a65,a74,a171,a174,a183,a206],[]),
([5,a65,a75,a120,a150,a183,a206],[]),
([5,a65,a76,a120,a150,a183,a206],[]),
([5,a65,a77,a120,a126,a183,a206],[]),
([5,a65,a77,a120,a129,a150,a206],[]),
([5,a65,a77,a120,a150,a183,a206],[]),
([5,a65,a77,a150,a174,a183,a206],[]),
([5,a65,a82,a120,a150,a183,a206],[]),
([5,a65,a86,a120,a150,a183,a206],[]),
([5,a65,a87,a120,a150,a183,a206],[]),
([5,a65,a88,a120,a150,a183,a206],[]),
([5,a65,a89,a120,a150,a183,a206],[])
]
noncomputable def K_3 : List (List ℕ × List (ℕ × ℕ)) := [
([5,a65,a91,a120,a150,a183,a206],[]),
([5,a65,a93,a119,a150,a183,a206],[]),
([5,a65,a93,a120,a147,a183,a206],[]),
([5,a65,a93,a120,a150,a177,a214],[]),
([5,a65,a93,a120,a150,a183,a206],[]),
([5,a65,a94,a120,a150,a183,a206],[]),
([5,a65,a95,a120,a150,a183,a206],[]),
([5,a65,a96,a120,a150,a183,a206],[]),
([5,a65,a97,a102,a120,a183,a206],[]),
([5,a65,a97,a104,a120,a183,a206],[]),
([5,a65,a97,a105,a120,a150,a206],[]),
([5,a65,a97,a110,a120,a183,a206],[]),
([5,a65,a97,a111,a114,a120,a206],[]),
([5,a65,a97,a111,a120,a183,a206],[]),
([5,a65,a97,a113,a128,a183,a206],[]),
([5,a65,a97,a114,a117,a120,a150],[]),
([5,a65,a97,a114,a120,a150,a206],[]),
([5,a65,a97,a120,a136,a183,a206],[]),
([5,a65,a97,a120,a137,a150,a206],[]),
([5,a65,a97,a120,a141,a183,a206],[]),
([5,a65,a97,a120,a142,a183,a206],[]),
([5,a65,a97,a120,a143,a183,a206],[]),
([5,a65,a97,a120,a145,a183,a206],[]),
([5,a65,a97,a120,a147,a177,a214],[(188,2)]),
([5,a65,a97,a120,a147,a183,a206],[]),
([5,a65,a97,a120,a147,a183,a212],[]),
([5,a65,a97,a120,a148,a183,a206],[]),
([5,a65,a97,a120,a149,a183,a206],[]),
([5,a65,a97,a120,a150,a172,a206],[]),
([5,a65,a97,a120,a150,a175,a206],[])
]
noncomputable def K_4 : List (List ℕ × List (ℕ × ℕ)) := [
([5,a65,a97,a120,a150,a177,a214],[]),
([5,a65,a97,a120,a150,a180,a206],[]),
([5,a65,a97,a120,a150,a181,a214],[]),
([5,a65,a97,a120,a150,a182,a206],[]),
([5,a65,a97,a120,a150,a183,a206],[]),
([5,a65,a97,a120,a150,a183,a207],[]),
([5,a65,a97,a120,a150,a183,a208],[]),
([5,a65,a97,a120,a150,a183,a209],[]),
([5,a65,a97,a120,a150,a183,a210],[]),
([5,a65,a97,a120,a150,a183,a211],[]),
([5,a65,a97,a120,a150,a183,a212],[]),
([5,a65,a97,a120,a150,a201,a214],[]),
([5,a65,a97,a120,a151,a183,a206],[]),
([5,a65,a97,a120,a152,a183,a206],[]),
([5,a65,a97,a120,a154,a183,a206],[]),
([5,a65,a97,a120,a156,a183,a206],[]),
([5,a65,a97,a120,a157,a183,a206],[]),
([5,a65,a97,a120,a158,a183,a206],[]),
([5,a65,a97,a120,a159,a183,a206],[]),
([5,a65,a97,a120,a165,a183,a206],[]),
([5,a65,a97,a120,a166,a183,a206],[]),
([5,a65,a97,a120,a169,a183,a206],[]),
([5,a65,a97,a121,a150,a183,a206],[]),
([5,a65,a97,a122,a150,a183,a206],[]),
([5,a65,a97,a123,a150,a183,a206],[]),
([5,a65,a97,a124,a150,a183,a206],[]),
([5,a65,a97,a125,a150,a183,a206],[]),
([5,a65,a97,a126,a128,a183,a206],[]),
([5,a65,a97,a127,a150,a183,a206],[]),
([5,a65,a97,a128,a150,a183,a206],[])
]
noncomputable def K_5 : List (List ℕ × List (ℕ × ℕ)) := [
([5,a65,a97,a128,a171,a183,a206],[]),
([5,a65,a113,a128,a150,a183,a206],[]),
([5,a65,a113,a128,a183,a206],[(133,1)]),
([5,a66,a97,a120,a150,a183,a206],[]),
([5,a67,a97,a120,a150,a183,a206],[]),
([5,a74,a108,a135,a150,a183,a206],[]),
([5,a77,a108,a120,a150,a183,a206],[]),
([5,a97,a102,a108,a120,a183,a206],[(188,1)]),
([5,a97,a103,a120,a150,a183,a206],[]),
([5,a97,a105,a108,a120,a150,a206],[]),
([5,a97,a106,a120,a150,a183,a206],[]),
([5,a97,a108,a120,a150,a183,a206],[]),
([5,a97,a108,a120,a166,a183,a206],[]),
([5,a97,a108,a150,a174,a183,a206],[]),
([6,a0,a65,a97,a120,a150,a183,a206],[]),
([6,a1,a65,a97,a120,a150,a183,a206],[(72,2)]),
([6,a2,a65,a97,a120,a150,a183,a206],[]),
([6,a3,a65,a97,a120,a150,a183,a206],[(72,2)]),
([6,a4,a65,a97,a120,a150,a183,a206],[]),
([6,a5,a65,a97,a120,a150,a183,a206],[]),
([6,a6,a65,a97,a120,a150,a183,a206],[]),
([6,a7,a65,a97,a120,a150,a183,a206],[]),
([6,a8,a65,a97,a120,a150,a183,a206],[]),
([6,a9,a10,a65,a97,a120,a150],[]),
([6,a9,a18,a65,a97,a120,a183],[]),
([6,a9,a26,a65,a97,a150,a183],[]),
([6,a9,a37,a97,a120,a150,a183],[]),
([6,a9,a48,a65,a97,a120,a183],[]),
([6,a9,a48,a65,a97,a120,a183,a206],[]),
([6,a9,a65,a97,a120,a150,a183],[])
]
noncomputable def K_6 : List (List ℕ × List (ℕ × ℕ)) := [
([6,a9,a65,a97,a120,a150,a183,a206],[]),
([6,a11,a65,a97,a120,a150,a183,a206],[]),
([6,a12,a65,a97,a120,a150,a183,a206],[]),
([6,a13,a65,a97,a120,a150,a183,a206],[]),
([6,a14,a65,a97,a120,a150,a183,a206],[]),
([6,a14,a65,a97,a120,a183,a206],[]),
([6,a15,a65,a97,a120,a150,a183,a206],[]),
([6,a16,a65,a97,a120,a150,a183,a206],[]),
([6,a18,a26,a65,a97,a183,a206],[]),
([6,a18,a37,a97,a120,a183,a206],[]),
([6,a18,a48,a65,a97,a120,a183,a206],[]),
([6,a18,a65,a97,a120,a150,a183,a206],[]),
([6,a18,a65,a97,a120,a183,a206],[]),
([6,a19,a65,a97,a120,a150,a183,a206],[]),
([6,a20,a65,a97,a120,a150,a183,a206],[]),
([6,a21,a65,a97,a120,a150,a183,a206],[(72,2),(168,1)]),
([6,a22,a65,a97,a120,a150,a183,a206],[]),
([6,a23,a65,a97,a120,a150,a183,a206],[]),
([6,a24,a65,a97,a120,a150,a183,a206],[(72,2)]),
([6,a25,a65,a97,a120,a150,a183,a206],[]),
([6,a26,a30,a65,a150,a183,a206],[]),
([6,a26,a37,a97,a150,a183,a206],[]),
([6,a26,a48,a65,a97,a120,a183,a206],[]),
([6,a26,a48,a65,a97,a183,a206],[]),
([6,a26,a65,a97,a120,a150,a183,a206],[]),
([6,a26,a65,a97,a150,a183,a206],[]),
([6,a27,a65,a97,a120,a150,a183,a206],[]),
([6,a28,a65,a97,a120,a150,a183,a206],[]),
([6,a32,a65,a97,a120,a150,a183,a206],[]),
([6,a33,a65,a97,a120,a150,a183,a206],[])
]
noncomputable def K_7 : List (List ℕ × List (ℕ × ℕ)) := [
([6,a35,a65,a97,a120,a150,a183,a206],[]),
([6,a36,a65,a97,a120,a150,a183,a206],[]),
([6,a37,a48,a65,a97,a120,a183,a206],[]),
([6,a37,a48,a97,a120,a183,a206],[]),
([6,a37,a65,a97,a120,a150,a183,a206],[]),
([6,a37,a65,a97,a120,a158,a183,a206],[]),
([6,a37,a97,a120,a150,a183,a206],[]),
([6,a37,a97,a120,a158,a183,a206],[]),
([6,a38,a65,a97,a120,a150,a183,a206],[]),
([6,a39,a48,a65,a97,a120,a183,a206],[(132,2)]),
([6,a39,a65,a97,a120,a150,a183,a206],[(100,2)]),
([6,a39,a65,a97,a120,a183,a206],[]),
([6,a40,a65,a97,a120,a150,a183,a206],[]),
([6,a41,a65,a97,a120,a150,a183,a206],[]),
([6,a42,a48,a65,a97,a120,a183,a206],[]),
([6,a42,a65,a97,a120,a150,a183,a206],[]),
([6,a43,a65,a97,a120,a150,a183,a206],[]),
([6,a44,a48,a65,a97,a120,a183,a206],[]),
([6,a44,a65,a74,a120,a150,a183,a206],[(96,2)]),
([6,a44,a65,a97,a120,a150,a183,a206],[]),
([6,a45,a65,a97,a120,a150,a183,a206],[]),
([6,a46,a48,a65,a97,a120,a183,a206],[(96,2)]),
([6,a46,a65,a97,a120,a150,a183,a206],[(72,2)]),
([6,a48,a48,a65,a97,a120,a183,a206],[(96,2)]),
([6,a48,a54,a65,a97,a120,a183,a206],[]),
([6,a48,a54,a97,a120,a150,a183,a206],[]),
([6,a48,a54,a97,a120,a183,a206],[(74,2),(158,2)]),
([6,a48,a65,a65,a97,a120,a183,a206],[]),
([6,a48,a65,a74,a97,a120,a183,a206],[]),
([6,a48,a65,a79,a97,a120,a183,a206],[])
]
noncomputable def K_8 : List (List ℕ × List (ℕ × ℕ)) := [
([6,a48,a65,a84,a97,a120,a183,a206],[]),
([6,a48,a65,a97,a97,a120,a183,a206],[]),
([6,a48,a65,a97,a113,a120,a183,a206],[(112,2)]),
([6,a48,a65,a97,a118,a120,a183,a206],[(156,2),(244,1)]),
([6,a48,a65,a97,a120,a135,a183,a206],[]),
([6,a48,a65,a97,a120,a140,a183,a206],[]),
([6,a48,a65,a97,a120,a150,a183,a206],[(72,2)]),
([6,a48,a65,a97,a120,a164,a183,a206],[]),
([6,a48,a65,a97,a120,a171,a183,a206],[]),
([6,a48,a65,a97,a120,a177,a183,a206],[]),
([6,a48,a65,a97,a120,a183,a183,a206],[]),
([6,a48,a65,a97,a120,a183,a189,a206],[]),
([6,a48,a65,a97,a120,a183,a192,a206],[]),
([6,a48,a65,a97,a120,a183,a197,a206],[(196,2)]),
([6,a48,a65,a97,a120,a183,a203,a206],[]),
([6,a48,a65,a97,a120,a183,a206],[(74,2),(181,1)]),
([6,a48,a65,a97,a120,a183,a206,a214],[(180,1),(244,2)]),
([6,a48,a65,a97,a128,a150,a183,a206],[]),
([6,a48,a65,a97,a128,a183,a206],[(181,1)]),
([6,a48,a97,a120,a164,a183,a206],[]),
([6,a51,a65,a97,a120,a150,a183,a206],[(72,2)]),
([6,a53,a65,a97,a120,a150,a183,a206],[]),
([6,a54,a61,a97,a120,a150,a183,a206],[]),
([6,a54,a65,a84,a97,a120,a150,a206],[]),
([6,a54,a65,a97,a120,a150,a183,a206],[]),
([6,a54,a65,a97,a120,a150,a206,a214],[(244,2)]),
([6,a54,a97,a120,a150,a192,a206],[]),
([6,a56,a65,a97,a120,a150,a183,a206],[]),
([6,a59,a65,a97,a120,a150,a183,a206],[]),
([6,a59,a97,a120,a150,a183,a203,a206],[])
]
noncomputable def K_9 : List (List ℕ × List (ℕ × ℕ)) := [
([6,a59,a97,a120,a150,a183,a206],[]),
([6,a62,a65,a97,a120,a150,a183,a206],[]),
([6,a62,a97,a120,a150,a183,a206],[]),
([6,a62,a97,a120,a150,a183,a206,a214],[(236,2)]),
([6,a65,a65,a97,a120,a150,a183,a206],[]),
([6,a65,a68,a97,a120,a150,a183,a206],[]),
([6,a65,a69,a97,a120,a150,a183,a206],[]),
([6,a65,a71,a97,a120,a150,a183,a206],[]),
([6,a65,a72,a97,a120,a150,a183,a206],[]),
([6,a65,a73,a97,a120,a150,a183,a206],[]),
([6,a65,a74,a84,a120,a150,a183,a206],[(112,2)]),
([6,a65,a74,a97,a120,a150,a183,a206],[]),
([6,a65,a74,a97,a120,a166,a183,a206],[]),
([6,a65,a74,a97,a135,a150,a183,a206],[]),
([6,a65,a74,a97,a150,a174,a183,a206],[]),
([6,a65,a74,a135,a150,a183,a206],[(189,1)]),
([6,a65,a77,a97,a120,a150,a183,a206],[]),
([6,a65,a77,a120,a130,a150,a183,a206],[(244,1)]),
([6,a65,a77,a120,a150,a183,a206],[]),
([6,a65,a78,a97,a120,a150,a183,a206],[]),
([6,a65,a79,a97,a120,a150,a183,a206],[]),
([6,a65,a79,a120,a171,a183,a206],[]),
([6,a65,a80,a97,a120,a150,a183,a206],[]),
([6,a65,a81,a97,a120,a150,a183,a206],[]),
([6,a65,a83,a97,a120,a150,a183,a206],[]),
([6,a65,a84,a92,a120,a150,a183,a206],[]),
([6,a65,a84,a97,a120,a150,a183,a206],[]),
([6,a65,a84,a120,a150,a197,a206],[]),
([6,a65,a85,a97,a120,a150,a183,a206],[]),
([6,a65,a88,a97,a120,a150,a183,a206],[])
]
noncomputable def K_10 : List (List ℕ × List (ℕ × ℕ)) := [
([6,a65,a88,a120,a150,a183,a199,a206],[]),
([6,a65,a88,a120,a150,a183,a206],[]),
([6,a65,a90,a97,a120,a150,a183,a206],[]),
([6,a65,a93,a97,a120,a150,a183,a206],[]),
([6,a65,a93,a120,a150,a183,a206],[(174,1)]),
([6,a65,a93,a120,a150,a183,a206,a214],[]),
([6,a65,a97,a97,a120,a150,a183,a206],[]),
([6,a65,a97,a98,a120,a150,a183,a206],[]),
([6,a65,a97,a99,a120,a150,a183,a206],[(116,2)]),
([6,a65,a97,a100,a120,a150,a183,a206],[]),
([6,a65,a97,a101,a120,a150,a183,a206],[]),
([6,a65,a97,a108,a120,a150,a183,a206],[(116,2),(236,1)]),
([6,a65,a97,a109,a120,a150,a183,a206],[(116,2)]),
([6,a65,a97,a111,a118,a120,a183,a206],[(156,2),(244,1)]),
([6,a65,a97,a111,a120,a150,a183,a206],[(80,2)]),
([6,a65,a97,a111,a120,a183,a206],[(81,2)]),
([6,a65,a97,a112,a120,a150,a183,a206],[]),
([6,a65,a97,a113,a120,a150,a183,a206],[(80,2)]),
([6,a65,a97,a114,a118,a120,a150,a206],[(156,2)]),
([6,a65,a97,a114,a120,a150,a183,a206],[]),
([6,a65,a97,a114,a120,a150,a206],[]),
([6,a65,a97,a115,a120,a150,a183,a206],[]),
([6,a65,a97,a116,a120,a150,a183,a206],[(116,2)]),
([6,a65,a97,a118,a120,a150,a183,a206],[(116,2),(236,1)]),
([6,a65,a97,a120,a131,a150,a183,a206],[]),
([6,a65,a97,a120,a132,a150,a183,a206],[]),
([6,a65,a97,a120,a133,a150,a183,a206],[]),
([6,a65,a97,a120,a134,a150,a183,a206],[(116,2)]),
([6,a65,a97,a120,a135,a150,a183,a206],[]),
([6,a65,a97,a120,a138,a150,a183,a206],[(244,1)])
]
noncomputable def K_11 : List (List ℕ × List (ℕ × ℕ)) := [
([6,a65,a97,a120,a139,a150,a183,a206],[]),
([6,a65,a97,a120,a140,a146,a183,a206],[]),
([6,a65,a97,a120,a140,a150,a183,a206],[]),
([6,a65,a97,a120,a140,a150,a183,a212],[]),
([6,a65,a97,a120,a143,a150,a183,a206],[]),
([6,a65,a97,a120,a143,a183,a192,a206],[]),
([6,a65,a97,a120,a143,a183,a206],[]),
([6,a65,a97,a120,a144,a150,a183,a206],[]),
([6,a65,a97,a120,a147,a150,a183,a206],[(192,1)]),
([6,a65,a97,a120,a147,a183,a206],[(154,1)]),
([6,a65,a97,a120,a147,a183,a206,a214],[(236,2)]),
([6,a65,a97,a120,a150,a150,a183,a206],[]),
([6,a65,a97,a120,a150,a153,a183,a206],[]),
([6,a65,a97,a120,a150,a155,a183,a206],[]),
([6,a65,a97,a120,a150,a158,a183,a206],[]),
([6,a65,a97,a120,a150,a160,a183,a206],[]),
([6,a65,a97,a120,a150,a161,a183,a206],[]),
([6,a65,a97,a120,a150,a162,a183,a206],[]),
([6,a65,a97,a120,a150,a163,a183,a206],[]),
([6,a65,a97,a120,a150,a164,a183,a206],[]),
([6,a65,a97,a120,a150,a166,a183,a206],[]),
([6,a65,a97,a120,a150,a167,a183,a206],[]),
([6,a65,a97,a120,a150,a168,a183,a206],[]),
([6,a65,a97,a120,a150,a170,a183,a206],[]),
([6,a65,a97,a120,a150,a171,a183,a206],[]),
([6,a65,a97,a120,a150,a173,a183,a206],[(148,2),(252,1)]),
([6,a65,a97,a120,a150,a176,a183,a206],[(252,1)]),
([6,a65,a97,a120,a150,a177,a183,a206],[]),
([6,a65,a97,a120,a150,a177,a183,a214],[]),
([6,a65,a97,a120,a150,a177,a214],[(189,2)])
]
noncomputable def K_12 : List (List ℕ × List (ℕ × ℕ)) := [
([6,a65,a97,a120,a150,a178,a183,a206],[]),
([6,a65,a97,a120,a150,a179,a183,a206],[]),
([6,a65,a97,a120,a150,a181,a183,a206],[]),
([6,a65,a97,a120,a150,a183,a183,a206],[]),
([6,a65,a97,a120,a150,a183,a184,a206],[]),
([6,a65,a97,a120,a150,a183,a185,a206],[]),
([6,a65,a97,a120,a150,a183,a186,a206],[]),
([6,a65,a97,a120,a150,a183,a187,a206],[]),
([6,a65,a97,a120,a150,a183,a188,a206],[]),
([6,a65,a97,a120,a150,a183,a189,a206],[]),
([6,a65,a97,a120,a150,a183,a190,a206],[]),
([6,a65,a97,a120,a150,a183,a191,a206],[]),
([6,a65,a97,a120,a150,a183,a192,a206],[]),
([6,a65,a97,a120,a150,a183,a193,a206],[(188,2)]),
([6,a65,a97,a120,a150,a183,a194,a206],[]),
([6,a65,a97,a120,a150,a183,a195,a206],[(188,2)]),
([6,a65,a97,a120,a150,a183,a196,a206],[(188,2)]),
([6,a65,a97,a120,a150,a183,a197,a206],[(188,2)]),
([6,a65,a97,a120,a150,a183,a198,a206],[(188,2),(260,1)]),
([6,a65,a97,a120,a150,a183,a200,a206],[]),
([6,a65,a97,a120,a150,a183,a201,a206],[]),
([6,a65,a97,a120,a150,a183,a202,a206],[(200,1)]),
([6,a65,a97,a120,a150,a183,a203,a206],[]),
([6,a65,a97,a120,a150,a183,a204,a206],[]),
([6,a65,a97,a120,a150,a183,a205,a206],[(188,2),(260,1)]),
([6,a65,a97,a120,a150,a183,a206],[]),
([6,a65,a97,a120,a150,a183,a206,a214],[(236,2)]),
([6,a65,a97,a120,a150,a183,a206,a215],[(236,2)]),
([6,a65,a97,a120,a150,a183,a206,a216],[(236,2)]),
([6,a65,a97,a120,a150,a183,a206,a217],[(236,2)])
]
noncomputable def K_13 : List (List ℕ × List (ℕ × ℕ)) := [
([6,a65,a97,a120,a150,a183,a206,a218],[]),
([6,a65,a97,a120,a150,a183,a212],[(173,1)]),
([6,a65,a97,a120,a150,a183,a213,a214],[(172,1)]),
([6,a65,a97,a120,a158,a183,a206],[]),
([6,a65,a97,a120,a166,a183,a206],[]),
([6,a65,a97,a120,a171,a174,a183,a206],[]),
([6,a65,a97,a128,a150,a183,a206],[]),
([6,a65,a97,a130,a150,a174,a183,a206],[]),
([6,a74,a97,a108,a120,a150,a183,a206],[]),
([6,a97,a108,a120,a150,a183,a206],[(97,2),(86,2),(182,1)]),
([6,a97,a118,a120,a130,a150,a183,a206],[]),
([7,a9,a65,a97,a120,a150,a183],[(10,2)]),
([7,a9,a65,a97,a120,a150,a183,a206],[(2,1),(97,2),(101,2)]),
([7,a18,a65,a97,a120,a150,a183,a206],[(97,2),(101,2),(217,1),(221,1)]),
([7,a18,a65,a97,a120,a183,a206],[(10,2),(18,1)]),
([7,a26,a65,a97,a120,a150,a183,a206],[(2,2),(217,1),(221,1)]),
([7,a26,a65,a97,a150,a183,a206],[(18,1)]),
([7,a37,a65,a97,a120,a150,a183,a206],[(97,2),(101,2),(217,1),(221,1)]),
([7,a37,a97,a120,a150,a183,a206],[(6,2),(18,1)]),
([7,a44,a65,a97,a120,a150,a183,a206],[(2,2),(97,2),(217,1),(221,1)]),
([7,a48,a65,a97,a120,a150,a183,a206],[(72,2),(74,2),(97,2),(101,2),(217,1),(221,1),(229,1),(154,2),(158,2),(249,1),(253,1)]),
([7,a48,a65,a97,a120,a183,a206],[(74,2),(99,2),(103,2),(171,1),(175,1),(107,2),(111,2),(179,1),(181,1),(183,1),(10,2),(11,2),(187,1),(191,1),(13,2),(155,2),(159,2),(195,3),(199,3),(18,1),(19,1),(21,1)]),
([7,a54,a65,a97,a120,a150,a183,a206],[(2,1),(97,2),(101,2),(217,1),(198,2)]),
([7,a65,a65,a97,a120,a150,a183,a206],[(97,2),(101,2),(217,1),(221,1)]),
([7,a65,a74,a97,a120,a150,a183,a206],[(102,2),(105,2),(225,1),(229,1),(113,2),(145,2),(237,1),(197,2),(245,3)]),
([7,a65,a79,a97,a120,a150,a183,a206],[(6,2),(105,2),(225,1),(229,1)]),
([7,a65,a84,a97,a120,a150,a183,a206],[(6,3),(105,2),(225,1)]),
([7,a65,a97,a97,a120,a150,a183,a206],[(6,2),(225,1),(229,1)]),
([7,a65,a97,a118,a120,a150,a183,a206],[(137,2),(10,2),(116,2),(118,2),(117,2),(233,1),(236,1),(238,1),(237,1)]),
([7,a65,a97,a120,a135,a150,a183,a206],[(85,2),(118,2),(241,1),(245,1)])
]
noncomputable def K_14 : List (List ℕ × List (ℕ × ℕ)) := [
([7,a65,a97,a120,a140,a150,a183,a206],[(114,2),(118,2),(14,1),(241,1)]),
([7,a65,a97,a120,a150,a150,a183,a206],[(114,2),(118,2),(241,1),(245,1)]),
([7,a65,a97,a120,a150,a164,a183,a206],[(146,2),(150,2),(249,1),(253,1)]),
([7,a65,a97,a120,a150,a171,a183,a206],[(58,2),(85,2),(150,2),(18,2),(249,1),(253,1)]),
([7,a65,a97,a120,a150,a177,a183,a206],[(146,2),(150,2),(249,1),(257,1)]),
([7,a65,a97,a120,a150,a183,a183,a206],[(146,2),(150,2),(18,1)]),
([7,a65,a97,a120,a150,a183,a192,a206],[(186,2),(190,2),(22,1),(261,1)]),
([7,a65,a97,a120,a150,a183,a197,a206],[(188,2),(190,2),(189,2),(22,3),(261,1)]),
([7,a65,a97,a120,a150,a183,a203,a206],[(186,2),(190,2),(249,1),(22,1),(261,1)]),
([7,a65,a97,a120,a150,a183,a206],[(75,2),(79,2),(171,1),(175,1),(6,2),(7,2),(179,1),(183,1),(9,2),(115,2),(119,2),(147,2),(151,2),(187,3),(191,3),(195,1),(199,1),(18,1),(19,1),(21,1)]),
([7,a65,a97,a120,a150,a183,a206,a214],[(174,1),(234,2),(236,2),(238,2),(237,2),(154,1),(205,1),(262,1)]),
([8,a65,a97,a120,a150,a183,a206],[(75,2),(79,2),(171,1),(175,1),(6,2),(7,2),(179,1),(183,1),(9,2),(115,2),(119,2),(147,2),(151,2),(187,3),(191,3),(195,1),(199,1),(18,1),(19,1),(21,1)])
]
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

set_option maxRecDepth 100000 in
theorem hK_cert : T_cert.toList = (((K_0 ++ (K_1 ++ K_2)) ++ ((K_3 ++ K_4) ++ (K_5 ++ K_6))) ++ (((K_7 ++ K_8) ++ (K_9 ++ K_10)) ++ ((K_11 ++ K_12) ++ (K_13 ++ K_14)))).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true := by
  intro x hx
  have h1 : x ∈ T_cert.toList := BT.mem_toList T_cert x hx
  have h2 : x ∈ (((K_0 ++ (K_1 ++ K_2)) ++ ((K_3 ++ K_4) ++ (K_5 ++ K_6))) ++ (((K_7 ++ K_8) ++ (K_9 ++ K_10)) ++ ((K_11 ++ K_12) ++ (K_13 ++ K_14)))).map Prod.fst := by rw [← hK_cert]; exact h1
  obtain ⟨a, ha, hfa⟩ := List.mem_map.1 h2
  cases a with
  | mk l r =>
    have hl : l = x := hfa
    subst hl
    have hall : (((K_0 ++ (K_1 ++ K_2)) ++ ((K_3 ++ K_4) ++ (K_5 ++ K_6))) ++ (((K_7 ++ K_8) ++ (K_9 ++ K_10)) ++ ((K_11 ++ K_12) ++ (K_13 ++ K_14)))).all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := (all_app (all_app (all_app c_0 (all_app c_1 c_2)) (all_app (all_app c_3 c_4) (all_app c_5 c_6))) (all_app (all_app (all_app c_7 c_8) (all_app c_9 c_10)) (all_app (all_app c_11 c_12) (all_app c_13 c_14))))
    exact ⟨r, List.all_eq_true.1 hall _ ha⟩

set_option maxRecDepth 100000 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => TT.testBit (tableIndex x)) 9 :=
  ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 13]⟩], 14⟩, by simp [FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => TT.testBit (tableIndex x)) t → 9 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 8 9 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨pt 6 22, pt 6 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.L_meta_123132_aux

open PEqualNP.Outside.L_meta_123132_aux in
theorem PEqualNP.Outside.L_meta_123132 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s hs
  have hfe : (fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 6 → Bool => PEqualNP.Outside.L_meta_123132_aux.TT.testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext x; rfl
  have hs' : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => PEqualNP.Outside.L_meta_123132_aux.TT.testBit (PEqualNP.MetaComplexity.tableIndex x)) s := by
    rw [← hfe]; exact hs
  have h9 : 9 ≤ s := lower s hs'
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 13]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · exact Nat.le_trans (by decide) h9
  · have hcorr : ∀ y : Fin 6 → Bool, (⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 13]⟩], 14⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn y) = Nat.testBit (3941132992 * 2 ^ 32 + 3938451456) (∑ i : Fin 6, if y i then 2 ^ (i : ℕ) else 0) := by
      decide +kernel
    exact hcorr
