import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105142__k11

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
  | fork : BT → List ℕ → BT → BT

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
  | .fork l k r, x => if ltL x k then l.mem x else r.mem x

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

def nodesOK (p : List ℕ → Bool) : BT → Bool
  | .lf => true
  | .nd l k r => p k && (nodesOK p l && nodesOK p r)
  | .fork l _ r => nodesOK p l && nodesOK p r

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
  | fork l k r ihl ihr =>
    simp only [nodesOK, Bool.and_eq_true] at h
    simp only [BT.mem] at hx
    split at hx
    · exact ihl h.1 hx
    · exact ihr h.2 hx

theorem nodesBranch {p : List ℕ → Bool} {l r : BT} {k : List ℕ}
    (hk : p k = true) (hl : nodesOK p l = true) (hr : nodesOK p r = true) :
    nodesOK p (BT.nd l k r) = true := by
  simp [nodesOK, hk, hl, hr]

theorem nodesFork {p : List ℕ → Bool} {l r : BT} {k : List ℕ}
    (hl : nodesOK p l = true) (hr : nodesOK p r = true) :
    nodesOK p (BT.fork l k r) = true := by
  simp [nodesOK, hl, hr]

def limbWord (lo hi : ℕ) : ℕ := lo + hi * 2 ^ 64

structure PackedRead where
  buffered : ℕ
  remaining : ℕ
  limbs : List ℕ

def PackedRead.read (s : PackedRead) (width : ℕ) : ℕ × PackedRead :=
  let low := (1 <<< width) - 1
  if width ≤ s.remaining then
    (s.buffered &&& low, ⟨s.buffered >>> width, s.remaining - width, s.limbs⟩)
  else
    let next := s.limbs.headD 0
    let used := width - s.remaining
    ((s.buffered ||| (next <<< s.remaining)) &&& low,
      ⟨next >>> used, 64 - used, s.limbs.tail⟩)

def packedFields (dict : ℕ → ℕ) (width : ℕ) :
    ℕ → PackedRead → List ℕ × PackedRead
  | 0, s => ([], s)
  | n + 1, s =>
    let (slot, afterSlot) := s.read width
    let (xs, afterFields) := packedFields dict width n afterSlot
    (dict slot :: xs, afterFields)

def packedRaw : ℕ → List ℕ → List ℕ
  | _, [] => []
  | mask, a :: rest =>
    let tail := packedRaw (mask >>> 1) rest
    if mask.testBit 0 then a :: tail else tail

def packedEntry (dict : ℕ → ℕ) (rawWords : List ℕ) (width : ℕ) (s : PackedRead) :
    List ℕ × PackedRead :=
  let (header, afterHead) := s.read (8 + rawWords.length)
  let (ws, afterFields) := packedFields dict width ((header >>> 4) &&& 15) afterHead
  let kept := packedRaw (header >>> 8) rawWords
  ((header &&& 15) :: isort (kept ++ ws), afterFields)

def unpackTree (dict : ℕ → ℕ) (rawWords : List ℕ) (width : ℕ) :
    ℕ → ℕ → PackedRead → BT × PackedRead
  | 0, _, s => (BT.lf, s)
  | _ + 1, 0, s => (BT.lf, s)
  | fuel + 1, count + 1, s =>
    let n := (count + 1) / 2
    let (key, afterKey) := packedEntry dict rawWords width s
    let (l, afterLeft) := unpackTree dict rawWords width fuel n afterKey
    let (r, afterRight) := unpackTree dict rawWords width fuel (count - n) afterLeft
    (BT.nd l key r, afterRight)

def packedTree (dict : ℕ → ℕ) (rawWords : List ℕ)
    (width fuel size : ℕ) (limbs : List ℕ) : BT :=
  (unpackTree dict rawWords width fuel size ⟨0, 0, limbs⟩).1

def limbExpand (dict : ℕ → ℕ) (width limbWidth : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, v =>
    dict (v &&& ((1 <<< width) - 1)) |||
      (limbExpand dict width limbWidth n (v >>> width) <<< limbWidth)

def oneFields (dict : ℕ → ℕ) (width : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, value =>
    dict (value &&& ((1 <<< width) - 1)) :: oneFields dict width n (value >>> width)

def packedSingle (dict : ℕ → ℕ) (rawWords : List ℕ) (width value : ℕ) : List ℕ :=
  let kept := packedRaw (value >>> 8) rawWords
  let ws := oneFields dict width ((value >>> 4) &&& 15) (value >>> (8 + rawWords.length))
  (value &&& 15) :: isort (kept ++ ws)

abbrev bN := BT.nd
abbrev bZ := BT.lf

def table : ℕ := 18446744000695107528 * 18446744073709551616 + 18445899429483380736

def target (x : Fin 7 → Bool) : Bool := table.testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 6]⟩,
    ⟨.or, [10, 4]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [8, 12]⟩,
    ⟨.and, [11, 13]⟩, ⟨.and, [14, 5]⟩, ⟨.or, [15, 16]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨witness, ?_, by decide +kernel, by intro x; revert x; decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def MatchExcept (p : ℕ) (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ j, j ≠ p → a.getD j false = b.getD j false

theorem match_append {p : ℕ} {a b : List Bool} (h : MatchExcept p a b) (v : Bool) :
    MatchExcept p (a ++ [v]) (b ++ [v]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro j hj
  by_cases he : j = a.length
  · rw [getD_snoc_len _ _ _ _ he.symm, getD_snoc_len _ _ _ _ (h.1.symm.trans he.symm)]
  · rw [getD_snoc_ne _ _ _ _ he, getD_snoc_ne _ _ _ _ (fun e => he (e.trans h.1.symm))]
    exact h.2 j hj

theorem match_without {p : ℕ} (gs : List Gate) (hn : ∀ g ∈ gs, p ∉ g.inputs) :
    ∀ {a b : List Bool}, MatchExcept p a b →
      MatchExcept p (wiresFrom gs a) (wiresFrom gs b) := by
  induction gs with
  | nil => exact fun h => h
  | cons g gs ih =>
    intro a b h
    have hg := hn g List.mem_cons_self
    have hread : (g.inputs.map fun j => a.getD j false) =
        (g.inputs.map fun j => b.getD j false) := by
      apply List.map_congr_left
      intro j hj
      exact h.2 j (fun e => hg (e ▸ hj))
    change MatchExcept p
      (wiresFrom gs (a ++ [g.op.eval (g.inputs.map fun j => a.getD j false)]))
      (wiresFrom gs (b ++ [g.op.eval (g.inputs.map fun j => b.getD j false)]))
    rw [hread]
    exact ih (fun g' hg' => hn g' (List.mem_cons_of_mem _ hg')) (match_append h _)

theorem match_input {n : ℕ} {p : Fin n} {x z : Fin n → Bool}
    (h : ∀ i : Fin n, i ≠ p → x i = z i) :
    MatchExcept p (List.ofFn x) (List.ofFn z) := by
  refine ⟨by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hjn, Option.getD_some]
    exact h ⟨j, hjn⟩ (fun e => hj (congrArg Fin.val e))
  · simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjn]

theorem or_partner_neutral {n : ℕ} {p : Fin n} {pre post : List Gate} {G : Gate} {j o : ℕ}
    (hop : G.op = .or) (hin : G.inputs = [(p : ℕ), j] ∨ G.inputs = [j, (p : ℕ)])
    (hnot : ∀ g ∈ pre ++ post, (p : ℕ) ∉ g.inputs)
    (hjl : j < n + pre.length) (hj : j ≠ (p : ℕ)) (ho : o ≠ (p : ℕ))
    {x z : Fin n → Bool} (hxz : ∀ i, i ≠ p → x i = z i)
    (hjx : val (pre ++ G :: post) n j x = true) :
    val (pre ++ G :: post) n o x = val (pre ++ G :: post) n o z := by
  let a := wiresFrom pre (List.ofFn x)
  let b := wiresFrom pre (List.ofFn z)
  have hpre : MatchExcept p a b :=
    match_without pre (fun g hg => hnot g (List.mem_append_left post hg)) (match_input hxz)
  have hjl' : j < a.length := by simp [a, length_wiresFrom, hjl]
  have ha : a.getD j false = true := by
    unfold val at hjx
    rw [wiresFrom_append] at hjx
    exact (getD_wiresFrom (G :: post) a j hjl').symm.trans hjx
  have hb : b.getD j false = true := (hpre.2 j hj).symm.trans ha
  have ha' := ha
  have hb' := hb
  simp only [List.getD_eq_getElem?_getD] at ha' hb'
  have hga : G.op.eval (G.inputs.map fun k => a.getD k false) = true := by
    rcases hin with hg | hg <;> simp [hop, hg, ha', GateOp.eval]
  have hgb : G.op.eval (G.inputs.map fun k => b.getD k false) = true := by
    rcases hin with hg | hg <;> simp [hop, hg, hb', GateOp.eval]
  unfold val
  rw [wiresFrom_append, wiresFrom_append]
  change (wiresFrom post (a ++ [G.op.eval (G.inputs.map fun k => a.getD k false)])).getD o false =
    (wiresFrom post (b ++ [G.op.eval (G.inputs.map fun k => b.getD k false)])).getD o false
  rw [hga, hgb]
  exact (match_without post (fun g hg => hnot g (List.mem_append_right pre hg)) (match_append hpre true)).2 o ho

def flipPivot {n : ℕ} (p : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x p (!x p)

def derivativeMask {n : ℕ} (f : BFn n) (p : Fin n) (rows : List ℕ) : ℕ :=
  encL (fun x => f x != f (flipPivot p x)) rows

theorem or_partner_mask {n : ℕ} {f : BFn n} {p : Fin n} {pre post : List Gate}
    {G : Gate} {j o : ℕ} (rows : List ℕ)
    (hop : G.op = .or) (hin : G.inputs = [(p : ℕ), j] ∨ G.inputs = [j, (p : ℕ)])
    (hnot : ∀ g ∈ pre ++ post, (p : ℕ) ∉ g.inputs)
    (hjl : j < n + pre.length) (hj : j ≠ (p : ℕ)) (ho : o ≠ (p : ℕ))
    (hev : ∀ x, val (pre ++ G :: post) n o x = f x) :
    encL (val (pre ++ G :: post) n j) rows &&& derivativeMask f p rows = 0 := by
  unfold derivativeMask
  rw [← encL_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [encL_testBit, Nat.zero_testBit]
  cases hi : rows[i]? with
  | none => simp [List.getD_eq_getElem?_getD, List.getElem?_map, hi]
  | some r =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hi, Option.map_some, Option.getD_some]
    change (val (pre ++ G :: post) n j (pt n r) && (f (pt n r) != f (flipPivot p (pt n r)))) = false
    cases ht : val (pre ++ G :: post) n j (pt n r)
    · rfl
    · have hagree : ∀ j' : Fin n, j' ≠ p → pt n r j' = flipPivot p (pt n r) j' := by
        intro j' hne
        exact (Function.update_of_ne hne _ _).symm
      have h := or_partner_neutral hop hin hnot hjl hj ho hagree ht
      rw [hev, hev] at h
      simp [h]

open Classical in
theorem run_live_with {α : Type} (n : ℕ) (gs : List Gate) (o : ℕ)
    (hcl : CleanL n gs) (ho : o < n + gs.length) (wire : ℕ → α)
    (R : ℕ → List α → Prop) (base : R 0 [wire o])
    (perm : ∀ {t a b}, a.Perm b → R t a → R t b)
    (stepOne : ∀ p G, gs[p]? = some G → ∀ j, (∀ k, k ∈ G.inputs ↔ k = j) → ∀ {t r},
      R t (wire (n + p) :: kept (decide (Live n gs o (p + 1) j)) (wire j) r) →
      R (t + 1) (wire j :: r))
    (stepTwo : ∀ p G, gs[p]? = some G → ∀ j k, G.inputs = [j, k] → j ≠ k → ∀ {t r},
      R t (wire (n + p) :: kept (decide (Live n gs o (p + 1) j)) (wire j)
        (kept (decide (Live n gs o (p + 1) k)) (wire k) r)) →
      R (t + 1) (wire j :: wire k :: r)) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧ R d' ((liveList gs n o p).map wire) := by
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
    exact ⟨0, le_rfl, perm (hperm.map wire) base⟩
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
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ j : ℕ, (∀ a, a ∈ g.inputs ↔ a = j) →
          R (d' + 1) ((liveList gs n o p).map wire) := by
        intro j hmem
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
        have IH' := perm (hp2.map wire) IH
        rw [List.map_cons, kept_map] at IH'
        exact perm (hp1.map wire).symm (stepOne p g hg j hmem IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨_, j, _, hinp⟩ | ⟨_, j, k, _, _, hinp⟩
      · apply single j
        intro a; simp [hinp]
      · by_cases hjk : j = k
        · subst hjk
          apply single j
          intro a; simp [hinp]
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
          have IH' := perm (hp2.map wire) IH
          rw [List.map_cons, kept_map, kept_map] at IH'
          exact perm (hp1.map wire).symm (stepTwo p g hg j k hinp hjk IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, perm (hp.map wire) IH⟩

def markedValue (prim : Bool → ℕ) (a : ℕ) : ℕ :=
  if a = 1 then prim false else if a = 2 then prim true else a / 4

theorem markedValue_plain (prim : Bool → ℕ) (a : ℕ) : markedValue prim (4 * a) = a := by
  have h1 : 4 * a ≠ 1 := by omega
  have h2 : 4 * a ≠ 2 := by omega
  have hd : 4 * a / 4 = a := by omega
  simp [markedValue, h1, h2, hd]

def markedUnary (prim : Bool → ℕ) (m : ℕ) (neg : Bool) (a : ℕ) : ℕ :=
  if neg then 4 * (markedValue prim a ^^^ m) else a

def markedBinary (prim : Bool → ℕ) (conj : Bool) (a b : ℕ) : ℕ :=
  4 * (if conj then markedValue prim a &&& markedValue prim b else markedValue prim a ||| markedValue prim b)

def markedOneOK (a : ℕ) (neg keep : Bool) : Bool :=
  if a = 1 ∨ a = 2 then !neg && !keep else true

def markedSideOK (prim der : Bool → ℕ) (a b : ℕ) (conj keep : Bool) : Bool :=
  if a = 1 then !conj && !keep && ((markedValue prim b &&& der false) == 0)
  else if a = 2 then !conj && !keep && ((markedValue prim b &&& der true) == 0)
  else true

def markedTwoOK (prim der : Bool → ℕ) (a b : ℕ) (conj keepA keepB : Bool) : Bool :=
  markedSideOK prim der a b conj keepA && markedSideOK prim der b a conj keepB

def MarkedRun (prim der : Bool → ℕ) (mask target : ℕ) (t : ℕ) (ws : List ℕ) : Prop :=
  ∀ P : ℕ → List ℕ → Prop, P 0 [4 * target] →
    (∀ {s xs zs}, xs.Perm zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), markedOneOK a neg save = true →
      P s (markedUnary prim mask neg a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (conj ka kb : Bool), markedTwoOK prim der a b conj ka kb = true →
      P s (markedBinary prim conj a b :: kept ka a (kept kb b r)) → P (s + 1) (a :: b :: r)) → P t ws

theorem MarkedRun.done {prim der m y} : MarkedRun prim der m y 0 [4 * y] := fun _ base _ _ _ => base

theorem MarkedRun.perm {prim der m y t a b} (hp : a.Perm b)
    (h : MarkedRun prim der m y t a) : MarkedRun prim der m y t b :=
  fun P base q u z => q hp (h P base q u z)

theorem MarkedRun.one {prim der m y t a r} (neg save : Bool) (ok : markedOneOK a neg save = true)
    (h : MarkedRun prim der m y t (markedUnary prim m neg a :: kept save a r)) :
    MarkedRun prim der m y (t + 1) (a :: r) := fun P base q u z => u neg save ok (h P base q u z)

theorem MarkedRun.two {prim der m y t a b r} (conj ka kb : Bool)
    (ok : markedTwoOK prim der a b conj ka kb = true)
    (h : MarkedRun prim der m y t (markedBinary prim conj a b :: kept ka a (kept kb b r))) :
    MarkedRun prim der m y (t + 1) (a :: b :: r) := fun P base q u z => z conj ka kb ok (h P base q u z)

theorem MarkedRun.fold {prim der m y} {P : ∀ t ws, MarkedRun prim der m y t ws → Prop}
    (done : P 0 [4 * y] MarkedRun.done)
    (perm : ∀ {t a b} (p : a.Perm b) (h : MarkedRun prim der m y t a), P t a h → P t b (h.perm p))
    (one : ∀ {t a r} (neg save : Bool) (ok : markedOneOK a neg save = true)
      (h : MarkedRun prim der m y t (markedUnary prim m neg a :: kept save a r)),
      P _ _ h → P _ _ (MarkedRun.one neg save ok h))
    (two : ∀ {t a b r} (conj ka kb : Bool) (ok : markedTwoOK prim der a b conj ka kb = true)
      (h : MarkedRun prim der m y t (markedBinary prim conj a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (MarkedRun.two conj ka kb ok h))
    {t ws} (h : MarkedRun prim der m y t ws) : P t ws h := by
  have e := h (fun t ws => ∃ h' : MarkedRun prim der m y t ws, P t ws h')
    ⟨MarkedRun.done, done⟩
    (fun p ⟨h', ih⟩ => ⟨MarkedRun.perm p h', perm p h' ih⟩)
    (fun n s ok ⟨h', ih⟩ => ⟨MarkedRun.one n s ok h', one n s ok h' ih⟩)
    (fun c a b ok ⟨h', ih⟩ => ⟨MarkedRun.two c a b ok h', two c a b ok h' ih⟩)
  exact e.elim fun _ hp => hp

theorem MarkedRun.forget {prim der m y t ws} (h : MarkedRun prim der m y t ws) :
    NatRun m y t (ws.map (markedValue prim)) := by
  apply h (fun t ws => NatRun m y t (ws.map (markedValue prim)))
  · simpa [markedValue_plain] using (Run.done : NatRun m y 0 [y])
  · intro s xs zs hp hr
    exact Run.perm (hp.map _) hr
  · intro s a r neg save _ hr
    simp only [List.map_cons, kept_map] at hr ⊢
    apply Run.one neg save
    cases neg <;> simpa [markedUnary, markedValue_plain] using hr
  · intro s a b r conj ka kb _ hr
    simp only [List.map_cons, kept_map, markedBinary, markedValue_plain] at hr ⊢
    exact Run.two conj ka kb hr

theorem MarkedRun.extend {prim der m y s t a r} (h : MarkedRun prim der m y s (a :: r))
    (hle : s ≤ t) : MarkedRun prim der m y t (a :: r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih =>
    exact MarkedRun.one false false (by simp [markedOneOK]) ih

def markedNext (prim der : Bool → ℕ) (m slack : ℕ) (ws : List ℕ) (f : List ℕ → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false, true].any fun neg =>
      let w := markedUnary prim m neg a
      (markedOneOK a neg false && f (w :: ra)) ||
        (slack ≥ 2 && (markedOneOK a neg true && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := markedBinary prim conj a b
          (markedTwoOK prim der a b conj false false && f (w :: r)) ||
          (slack ≥ 1 && ((markedTwoOK prim der a b conj true false && f (w :: a :: r)) ||
            (markedTwoOK prim der a b conj false true && f (w :: b :: r)))) ||
          (slack ≥ 2 && (markedTwoOK prim der a b conj true true && f (w :: a :: b :: r))))

theorem markedNext_one {prim der m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (ok : markedOneOK a neg save = true)
    (h : MarkedRun prim der m y s (markedUnary prim m neg a :: kept save a rest))
    (f : List ℕ → Bool) (hf : ∀ ys, MarkedRun prim der m y s ys → f ys = true) :
    markedNext prim der m (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h.forget
  simp only [List.length_map] at hh
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht := hf _ (MarkedRun.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht, ok]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s + 2 - ws.length := by omega
    simp [ht, ok, hsl2]

theorem markedNext_two_sorted {prim der m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws) (ok : markedTwoOK prim der a b conj ka kb = true)
    (h : MarkedRun prim der m y s (markedBinary prim conj a b :: kept ka a (kept kb b rest)))
    (f : List ℕ → Bool) (hf : ∀ ys, MarkedRun prim der m y s ys → f ys = true) :
    markedNext prim der m (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have left := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := left.mem_iff.1 List.mem_cons_self
  have pr := (left.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h.forget
  simp only [List.length_map] at hh
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht := hf _ (MarkedRun.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, ok, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem markedNext_two {prim der m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws) (ok : markedTwoOK prim der a b conj ka kb = true)
    (h : MarkedRun prim der m y s (markedBinary prim conj a b :: kept ka a (kept kb b rest)))
    (f : List ℕ → Bool) (hf : ∀ ys, MarkedRun prim der m y s ys → f ys = true) :
    markedNext prim der m (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact markedNext_two_sorted hab p ok h f hf
  · apply markedNext_two_sorted (conj := conj) (ka := kb) (kb := ka) hba
      ((List.Perm.swap _ _ _).trans p) _ _ f hf
    · simpa [markedTwoOK, Bool.and_comm] using ok
    · have eq : markedBinary prim conj a b = markedBinary prim conj b a := by
        cases conj <;> simp [markedBinary, Nat.and_comm, Nat.or_comm]
      rw [eq] at h
      apply MarkedRun.perm (List.Perm.cons _ ?_) h
      cases ka <;> cases kb <;> simp [kept]
      exact List.Perm.swap _ _ _

theorem markedNext_complete {prim der m y t ws} (h : MarkedRun prim der m y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List ℕ → Bool,
      (∀ ys, MarkedRun prim der m y s ys → f ys = true) →
      markedNext prim der m (s + 2 - zs.length) zs f = true := by
  induction h using MarkedRun.fold with
  | done => simp
  | perm p h ih => intro s e zs q; exact ih s e zs (p.trans q)
  | one neg save ok h ih => intro s e zs p f hf; cases e; exact markedNext_one p ok h f hf
  | two conj ka kb ok h ih => intro s e zs p f hf; cases e; exact markedNext_two p ok h f hf

def markedStep (prim der : Bool → ℕ) (m y : ℕ) (pD pM : List (ℕ × ℕ)) (T : BT) : List ℕ → Bool
  | [] => false
  | 0 :: _ => false
  | (t + 1) :: ws => !(markedNext prim der m (t + 2 - ws.length) ws fun ys =>
      via y pD pM t (ys.map (markedValue prim)) && !T.mem (t :: isort ys))

theorem markedClosure {prim der m y pD pM T} (hp : prsOK m y pD pM = true)
    (hc : ∀ key, T.mem key = true → markedStep prim der m y pD pM T key = true) :
    ∀ t ws, MarkedRun prim der m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · have hs := hc _ hm
      simp [markedStep] at hs
  | succ t ih =>
    intro ws h
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · have hs := hc _ hm
      simp only [markedStep, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hn := markedNext_complete h t rfl (isort ws) hperm.symm
        (fun ys => via y pD pM t (ys.map (markedValue prim)) && !T.mem (t :: isort ys))
        (fun ys hy => by simp [via_sound hp hy.forget, ih ys hy])
      rw [hn] at hs
      cases hs

def markedRoot (prim : Bool → ℕ) (y : ℕ) (pD pM : List (ℕ × ℕ)) (T : BT) (cap : ℕ) (xs : List ℕ) :=
  !via y pD pM cap (xs.map (markedValue prim)) || T.mem (cap :: isort xs)

theorem markedCert {prim der m y pD pM T cap inputs} (hp : prsOK m y pD pM = true)
    (hc : ∀ key, T.mem key = true → markedStep prim der m y pD pM T key = true)
    (hr : inputs.sublists.all (markedRoot prim y pD pM T cap) = true)
    {s ws} (hs : s ≤ cap) (hsub : ws.Sublist inputs) (h : MarkedRun prim der m y s ws) : False := by
  have hroot := List.all_eq_true.1 hr _ (List.mem_sublists.2 hsub)
  cases ws with
  | nil => exact run_nil h.forget
  | cons a r =>
    have ht := h.extend hs
    unfold markedRoot at hroot
    rw [via_sound hp ht.forget, markedClosure hp hc cap _ ht] at hroot
    simp at hroot

namespace Restrictions

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma false_input_kills_nonor (m : Nat) (op : GateOp) (ins : List Stat)
    (hop : op = .and ∨ op = .or ∨ op = .not) (hnotOr : op ≠ .or)
    (hlen : ins.length ≤ 2) (hnot : op = .not → ins.length ≤ 1)
    (hf : Sum.inl false ∈ ins) : ∃ b, (qg op m ins).2 = Sum.inl b := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp at hf
    · simp only [List.mem_singleton] at hf
      subst a
      exact ⟨false, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with ha | hb
      · subst a
        cases b <;> exact ⟨false, rfl⟩
      · subst b
        cases a with
        | inl k => cases k <;> exact ⟨false, rfl⟩
        | inr k => exact ⟨false, rfl⟩
    · simp at hlen
  · exact absurd rfl hnotOr
  · have hlen' := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hf
    · simp only [List.mem_singleton] at hf
      subst a
      exact ⟨true, rfl⟩
    · simp at hlen'

lemma false_inputs_or_status (m : Nat) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hf : ∀ a ∈ ins, a = Sum.inl false) : (qg .or m ins).2 = Sum.inl false := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · have ha := hf a (by simp)
    subst a
    rfl
  · have ha := hf a (by simp)
    have hb := hf b (by simp)
    subst a
    subst b
    rfl
  · simp at hlen

lemma length_supports {m : Nat} (gs : List Gate) (L : List (Finset (Fin m))) :
    (zb gs L).length = L.length + gs.length := by
  induction gs generalizing L with
  | nil => simp [zb]
  | cons g gs ih =>
    change (zb gs (L ++ [yb L g])).length = _
    rw [ih]
    simp
    omega

lemma support_excluding (n : Nat) (gs : List Gate) (D : Nat → Prop)
    (hno : ∀ g ∈ gs, ∀ j ∈ g.inputs, ¬D j)
    (L : List (Finset (Fin (n + 1))))
    (hL : ∀ j, ¬D j → Fin.last n ∉ L.getD j ∅) :
    ∀ j, ¬D j → Fin.last n ∉ (zb gs L).getD j ∅ := by
  induction gs generalizing L with
  | nil => exact hL
  | cons g gs ih =>
    apply ih (fun a ha => hno a (List.mem_cons_of_mem _ ha)) (L ++ [yb L g])
    intro j hj
    by_cases hlen : j = L.length
    · subst j
      rw [z0]
      intro hm
      obtain ⟨q, hq, hi⟩ := (kf L g _).1 hm
      exact hL q (hno g List.mem_cons_self q hq) hi
    · rw [q8 _ _ _ _ hlen]
      exact hL j hj

lemma forced_or_core (n s : Nat) (gs : List Gate) (out : Nat)
    (hnok : ∀ g ∈ gs, NOk g) (hsz : gs.length ≤ s)
    (hdep : Fin.last n ∈ (zb gs (qr (n + 1))).getD out ∅)
    (hout : ∀ b, (elim n gs (qd n false, [])).1.getD out (Sum.inl false) ≠ Sum.inl b)
    (htight : s - 1 ≤ (elim n gs (qd n false, [])).2.length) :
    ∃ pre g post, gs = pre ++ g :: post ∧ n ∈ g.inputs ∧ g.op = .or ∧
      (∃ k ∈ g.inputs, k ≠ n) ∧
      ∀ a ∈ pre ++ post, n ∉ a.inputs := by
  have houtn : out ≠ n := by
    intro e
    apply hout false
    rw [e, wy n n _ gs _ (by simp [qd])]
    exact kp _ _
  have hread : ∃ g ∈ gs, n ∈ g.inputs := by
    by_contra h
    push Not at h
    exact jr n gs _ h (yi n) out houtn hdep
  obtain ⟨g, hg, hgr⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have goodG := hnok g (List.mem_append_right _ List.mem_cons_self)
  have goodPre : ∀ a ∈ pre, NOk a := fun a ha => hnok a (List.mem_append_left _ ha)
  have goodPost : ∀ a ∈ post, NOk a :=
    fun a ha => hnok a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  let acc : List Stat × List Gate := (qd n false, [])
  let preA := elim n pre acc
  let mid := qa n preA g
  let j := n + 1 + pre.length
  have hfull : elim n (pre ++ g :: post) acc = elim n post mid := by
    rw [jz, k4]
  have preL : preA.1.length = j := by simp [preA, j, q50, acc, qd]
  have midL : mid.1.length = j + 1 := by simp [mid, qa, preL]
  have preN : preA.1.getD n (Sum.inl false) = Sum.inl false := by
    change (elim n pre acc).1.getD n (Sum.inl false) = _
    rw [wy n n _ pre acc (by simp [acc, qd])]
    exact kp _ _
  have midN : mid.1.getD n (Sum.inl false) = Sum.inl false := by
    change (preA.1 ++ [_]).getD n (Sum.inl false) = _
    rw [q8 _ _ _ _ (by rw [preL]; dsimp [j]; omega)]
    exact preN
  let ins := g.inputs.map fun k => preA.1.getD k (Sum.inl false)
  have inFalse : Sum.inl false ∈ ins := List.mem_map.2 ⟨n, hgr, preN⟩
  have skipG : (qg g.op (n + preA.2.length) ins).1 = none :=
    jh _ _ _ goodG.1.1 (by simpa [ins] using goodG.1.2)
      (fun h => by simpa [ins] using goodG.2 h) ⟨false, inFalse⟩
  have midG : mid.2.length = preA.2.length := by
    change (preA.2 ++ (qg g.op (n + preA.2.length) ins).1.toList).length = _
    simp [skipG]
  have lenPre : preA.2.length ≤ pre.length := by simpa [acc, preA] using q29 n pre acc
  have lenPost : (elim n post mid).2.length ≤ mid.2.length + post.length := q29 n post mid
  have lenFull : pre.length + 1 + post.length ≤ s := by
    simp only [List.length_append, List.length_cons] at hsz
    omega
  change s - 1 ≤ (elim n (pre ++ g :: post) acc).2.length at htight
  rw [hfull] at htight
  have noPre : ∀ a ∈ pre, n ∉ a.inputs := by
    intro a ha hn
    have short := zt n n pre acc goodPre (by simp [acc, qd]) ⟨false, kp _ _⟩ ⟨a, ha, hn⟩
    change preA.2.length + 1 ≤ 0 + pre.length at short
    omega
  have noPost : ∀ a ∈ post, n ∉ a.inputs := by
    intro a ha hn
    have short := zt n n post mid goodPost (by rw [midL]; dsimp [j]; omega) ⟨false, midN⟩ ⟨a, ha, hn⟩
    omega
  have isOr : g.op = .or ∧ (∃ k ∈ g.inputs, k ≠ n) := by
    by_contra hNot
    have killed : ∃ b, (qg g.op (n + preA.2.length) ins).2 = Sum.inl b := by
      by_cases hop : g.op = .or
      · rw [hop]
        refine ⟨false, false_inputs_or_status _ _ (by simpa [ins] using goodG.1.2) ?_⟩
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
        have he : k = n := by
          by_contra hne
          exact hNot ⟨hop, k, hk, hne⟩
        rw [he, preN]
      · exact false_input_kills_nonor (n + preA.2.length) g.op ins goodG.1.1
          hop (by simpa [ins] using goodG.1.2) (fun h => by simpa [ins] using goodG.2 h) inFalse
    obtain ⟨b, hb⟩ := killed
    have midJ : mid.1.getD j (Sum.inl false) = Sum.inl b := by
      change (preA.1 ++ [_]).getD j (Sum.inl false) = _
      rw [← preL, z0]
      exact hb
    have houtj : out ≠ j := by
      intro e
      apply hout b
      change (elim n (pre ++ g :: post) acc).1.getD out (Sum.inl false) = _
      rw [hfull, e, wy n j _ post mid (by omega)]
      exact midJ
    have noPostJ : ∀ a ∈ post, j ∉ a.inputs := by
      intro a ha hj
      have short := zt n j post mid goodPost (by omega) ⟨b, midJ⟩ ⟨a, ha, hj⟩
      omega
    have e : zb (pre ++ g :: post) (qr (n + 1))
        = zb post (zb pre (qr (n + 1)) ++ [yb (zb pre (qr (n + 1))) g]) := by
      simp [zb, List.foldl_append]
    rw [e] at hdep
    apply support_excluding n post (fun k => k = n ∨ k = j) _ _ _ out (by simp [houtn, houtj]) hdep
    · intro a ha k hk hk'
      rcases hk' with rfl | rfl
      · exact noPost a ha hk
      · exact noPostJ a ha hk
    · intro k hk
      have hkn : k ≠ n := fun he => hk (Or.inl he)
      have hkj : k ≠ j := fun he => hk (Or.inr he)
      have hL : (zb pre (qr (n + 1))).length = j := by
        simp [length_supports, qr, j]
      rw [q8 _ _ _ _ (by simpa [hL] using hkj)]
      exact jr n pre _ noPre (yi n) k hkn
  exact ⟨pre, g, post, rfl, hgr, isOr.1, isOr.2,
    fun a ha => (List.mem_append.1 ha).elim (noPre a) (noPost a)⟩

theorem forced_or_last (n s : Nat) (f : BFn (n + 1)) (C : Circuit)
    (ok : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin (n + 1) → Bool,
      f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false))
    (hlower : ∀ t, HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) t → s - 1 ≤ t) :
    ∃ pre g post, C.gates.map vg = pre ++ g :: post ∧ n ∈ g.inputs ∧ g.op = .or ∧
      (∃ k ∈ g.inputs, k ≠ n) ∧
      ∀ a ∈ pre ++ post, n ∉ a.inputs := by
  set gs := C.gates.map vg with hgs
  have hs : gs.length ≤ s := by simpa [hgs, Circuit.size] using hsz
  have legal : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact q45 g' (ok g' hg')
  have comp : ∀ x : Fin (n + 1) → Bool, (q3 gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, jd, ← hev x]
    rfl
  have depS : Fin.last n ∈ (zb gs (qr (n + 1))).getD C.output ∅ := by
    by_contra hn
    obtain ⟨x, hx⟩ := hdep
    apply hx
    rw [← comp, ← comp]
    exact (k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (j4 _ _)).2.2 C.output (by
        intro k hk
        have hne : k ≠ Fin.last n := fun e => hn (e ▸ hk)
        simp [fUN hne])
  set acc := elim n gs (qd n false, []) with hacc
  have values : ∀ y : Fin n → Bool,
      ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y false) := by
    intro y
    have hinv := j7 n (List.ofFn y) (by simp) gs _ _ (fun g hg => (legal g hg).1) (q159 n false y)
    rw [← q134] at hinv
    rw [hacc, (hinv.2 C.output).2, comp]
  have noConst : ∀ b, acc.1.getD C.output (Sum.inl false) ≠ Sum.inl b := by
    intro b hst
    obtain ⟨y, y', hne⟩ := hnc
    have h₁ := values y
    have h₂ := values y'
    rw [hst] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl b => exact absurd hst (noConst b)
  | inr j =>
    have hc : HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) acc.2.length := by
      refine ⟨⟨acc.2, j⟩, ?_, le_refl _, ?_⟩
      · rw [hacc]
        exact q156 n gs _ (by simp)
      · intro y
        have h := values y
        rw [hst] at h
        exact h
    exact forced_or_core n s gs C.output legal hs depS noConst (hlower _ hc)

lemma renamed_norm_gate (n m : Nat) (π : Fin n → Fin m) (g : Gate) :
    vg (jt n m π g) = jt n m π (vg g) := by
  obtain ⟨op, ins⟩ := g
  cases op <;> simp [vg, jt, List.map_take]

lemma input_map_involutive (m : Nat) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i, σ (σ i) = i) (w : Nat) : wmap m m (⇑σ) (wmap m m (⇑σ) w) = w := by
  by_cases hw : w < m
  · have hv : (σ ⟨w, hw⟩).val < m := (σ ⟨w, hw⟩).isLt
    simp only [wmap, dite_eq_left hw, dite_eq_left hv]
    exact congrArg Fin.val (hσ ⟨w, hw⟩)
  · have hfix : wmap m m (⇑σ) w = w := by
      simp [wmap, hw, Nat.sub_add_cancel (by omega : m ≤ w)]
    rw [hfix, hfix]

lemma renamed_gate_involutive (m : Nat) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i, σ (σ i) = i) (g : Gate) : jt m m (⇑σ) (jt m m (⇑σ) g) = g := by
  obtain ⟨op, ins⟩ := g
  simp only [jt, List.map_map]
  congr 1
  induction ins with
  | nil => rfl
  | cons a ins ih => simp [Function.comp_apply, input_map_involutive m σ hσ a, ih]

theorem forced_or_at (n s : Nat) (f : BFn (n + 1)) (C : Circuit) (p : Fin (n + 1))
    (ok : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool,
      f ((Fin.snoc y false) ∘ Equiv.swap p (Fin.last n)) ≠
        f ((Fin.snoc y' false) ∘ Equiv.swap p (Fin.last n)))
    (hlower : ∀ t, HasCircuitSize n
      (fun y : Fin n → Bool => f ((Fin.snoc y false) ∘ Equiv.swap p (Fin.last n))) t → s - 1 ≤ t) :
    ∃ pre g post, C.gates.map vg = pre ++ g :: post ∧ p.val ∈ g.inputs ∧ g.op = .or ∧
      (∃ k ∈ g.inputs, k ≠ p.val) ∧ ∀ a ∈ pre ++ post, p.val ∉ a.inputs := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n)
  let flip := jt (n + 1) (n + 1) (⇑σ)
  let D := q174 (n + 1) (n + 1) (⇑σ) C
  have hσ (i : Fin (n + 1)) : σ (σ i) = i := by simp [σ, Equiv.swap_apply_self]
  have hσσ (x : Fin (n + 1) → Bool) : (x ∘ σ) ∘ σ = x := by
    funext i
    simp only [Function.comp_apply, hσ]
  have hbound : D.size ≤ s := by simpa [D, q174, Circuit.size] using hsz
  have hlegal : FanInTwo D := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g' hg').1, by simpa [jt] using (ok g' hg').2⟩
  have hvalue (x : Fin (n + 1) → Bool) : D.eval (List.ofFn x) = f (x ∘ σ) := by
    rw [← hev (x ∘ σ)]
    exact (q184 (n + 1) (n + 1) (⇑σ) C.gates _ _ (q183 _ _ _ x)).2.2 C.output
  have hlast : ∃ x : Fin (n + 1) → Bool,
      (fun y => f (y ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n))) ≠
        (fun y => f (y ∘ σ)) x := by
    obtain ⟨x, hx⟩ := hdep
    refine ⟨x ∘ σ, ?_⟩
    simp only
    have hs : σ.symm (Fin.last n) = p := by simp [σ, Equiv.symm_swap, Equiv.swap_apply_right]
    rw [Function.update_comp_equiv, hs, hσσ]
    have hx' : (x ∘ ⇑σ) (Fin.last n) = x p := by simp [σ, Equiv.swap_apply_right]
    rw [hx']
    exact hx
  obtain ⟨pre, g, post, hsplit, hread, hor, hother, hno⟩ :=
    forced_or_last n s (fun x => f (x ∘ σ)) D hlegal hbound hvalue hlast hnc hlower
  have hback : (D.gates.map vg).map flip = C.gates.map vg := by
    simp only [D, q174, List.map_map]
    apply List.map_congr_left
    intro a _
    change flip (vg (flip a)) = vg a
    rw [renamed_norm_gate]
    exact renamed_gate_involutive (n + 1) σ hσ (vg a)
  let move := wmap (n + 1) (n + 1) (⇑σ)
  have hmp : move p.val = n := by simp [move, wmap, p.isLt, σ, Equiv.swap_apply_left]
  have hmn : move n = p.val := by
    exact (congrArg move hmp).symm.trans (input_map_involutive (n + 1) σ hσ p.val)
  refine ⟨pre.map flip, flip g, post.map flip, ?_, ?_, hor, ?_, ?_⟩
  · rw [← hback, hsplit, List.map_append]
    rfl
  · exact List.mem_map.2 ⟨n, hread, hmn⟩
  · obtain ⟨k, hk, hne⟩ := hother
    refine ⟨move k, List.mem_map.2 ⟨k, hk, rfl⟩, ?_⟩
    intro he
    have h := congrArg move he
    change wmap (n + 1) (n + 1) (⇑σ) (wmap (n + 1) (n + 1) (⇑σ) k) = move p.val at h
    rw [input_map_involutive (n + 1) σ hσ k, hmp] at h
    exact hne h
  · intro a ha hmem
    rw [← List.map_append] at ha
    obtain ⟨a', hsrc, heq⟩ := List.mem_map.1 ha
    subst a
    obtain ⟨j, hj, he⟩ := List.mem_map.1 hmem
    have h := congrArg move he
    change wmap (n + 1) (n + 1) (⇑σ) (wmap (n + 1) (n + 1) (⇑σ) j) = move p.val at h
    rw [input_map_involutive (n + 1) σ hσ j, hmp] at h
    exact hno a' hsrc (h ▸ hj)

end Restrictions

def lowRows : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

def lowMask : ℕ := 288230376151711743

def lowTarget : ℕ := 288155605669822464

def lowInputs : List ℕ := [192153584101141162, 230584300921998540, 271275648143524080, 287108857177575168, 288225978172305408, 288230376084602880]

def lowRaw : List ℕ := [192153584101141162, 230584300921998540, 271275648143524080, 287108857177575168, 288225978172305408, 288230376084602880]

def lowDist : List (ℕ × ℕ) :=
  [(8, 75062554082496),
  (2, 93462431264768),
  (16, 2550391804),
  (1, 112153172549632),
  (4, 70647141305344),
  (32, 228351),
  (26, 3692183496),
  (6, 75938770662144),
  (25, 3693166481),
  (22, 3709025423),
  (12, 4417844608972),
  (27, 1544273892),
  (9, 74916517723744),
  (13, 4410864689126),
  (7, 75354626275712),
  (24, 3695656739),
  (30, 201469948),
  (23, 3700112967),
  (10, 74843499544368),
  (21, 3726850335),
  (18, 3439528191),
  (14, 4405764050931),
  (3, 84115986798592)]

def lowNeg : List (ℕ × ℕ) := [(7, lowTarget), (17, lowTarget), (28, lowTarget), (11, lowTarget), (31, lowTarget), (46, lowTarget)]

def lowDict (i : ℕ) : ℕ :=
  if i < 400 then
    if i < 192 then
      if i < 96 then
        if i < 48 then
          if i < 16 then
            ([0, 4095, 1044735, 3211023, 12792627, 22369621, 44739242, 54316236, 63897840, 66064128, 67104768, 67108863, 16106127600, 17112760575, 258704674575, 879595881267] : List ℕ).getD (i &&& 15) 0
          else
            if i < 32 then
              ([1379758243920, 1465993135445, 2931986270890, 3311419785408, 3518383525068, 4139274731520, 4139274731760, 4139338629360, 4311744514810, 4380866645760, 4396972773360, 4397979402240, 4397979406335, 4398046511103, 52777363488780, 65971704360975] : List ℕ).getD (i &&& 15) 0
            else
              ([184720772210730, 224303794827315, 277081158316095, 351849089925200, 373839658045525, 747679315394560, 747679316091050, 747679360133802, 750599893854890, 844437815820480, 897215179309260, 897215232789708, 900719872625868, 1029158588031210, 1055547268792320, 1055547269775600] : List ℕ).getD (i &&& 15) 0
        else
          if i < 64 then
            ([1055547332690160, 1059670438379760, 1099528406016250, 1121501861376000, 1121501927436288, 1121517967503600, 1121518973091840, 1121518974136575, 1121519040200703, 1125899839733760, 1125899840782335, 3390945601008387, 5651576002729221, 11303152005458442, 12006850185308842, 13563782407179276] : List ℕ).getD (i &&& 15) 0
          else
            if i < 80 then
              ([14408220222999756, 16888756303826688, 16954469303513088, 16954728004976640, 16954728008187663, 16954728072085503, 16958867282919423, 18010000467161088, 18010275273768960, 18010275277963263, 19215358409904401, 23736619212297493, 38430716819808802, 38433062408825514, 39028860272681642, 47473238424594986] : List ℕ).getD (i &&& 15) 0
            else
              ([54255129628704816, 54258441048490224, 55099567444525296, 57421771434885888, 57425276128202496, 57645195633831936, 57646075216920576, 57646075229713203, 57646075284029439, 57649593600442368, 57649593613238271, 58543290409022463, 70932776478576384, 71209857636892479, 72340172838273088, 76861433640666180] : List ℕ).getD (i &&& 15) 0
      else
        if i < 144 then
          if i < 112 then
            ([77459577093539020, 90425216026542080, 90425216047841360, 90425216090439920, 90427975564329200, 91128914227691760, 95702952392525056, 96054801482450256, 96075326057435136, 96076705815679056, 96076792028200960, 96076792050570581, 96076792095309823, 96079724036841471, 96824471366661631, 107379944056029023] : List ℕ).getD (i &&& 15) 0
          else
            if i < 128 then
              ([126595302466977904, 133984133349115648, 134507508870379383, 144680345676546176, 153124723828459520, 153720521692315648, 153722867245121536, 153722867281332360, 153872403144550570, 154021939007768780, 180146733915832320, 180847672579194880, 180850432053084160, 180850432095682720, 180851811853926640, 180894413231923370] : List ℕ).getD (i &&& 15) 0
            else
              ([181202281185607920, 189892953700468904, 191402984207286272, 191405904741007360, 191405904785050112, 191968863328930432, 192004048237922952, 192109602964900512, 192150652070133760, 192150652114870272, 192150663523377322, 192150824584653322, 192152997659148288, 192152997695359112, 192152997703884800, 192152997703886984] : List ℕ).getD (i &&& 15) 0
        else
          if i < 160 then
            ([192153411631358112, 192153549607184552, 192153572692634112, 192153581819439752, 192153584056401920, 192153584056404650, 192153584057098410, 192153584058542602, 192153584064930338, 192153584090480768, 192153584092055552, 192153584092610560, 192153584092612744, 192153584098344960, 192153584099000320, 192153584099000480] : List ℕ).getD (i &&& 15) 0
          else
            if i < 176 then
              ([192153584100442112, 192153584100444672, 192153584100969088, 192153584101001864, 192153584101100192, 192153584101132456, 192153584101138432, 192153584101138592, 192153584101140616, 192153584101140992, 192153584101141162, 192153584101142527, 192153584101489407, 192153584102211503, 192153584105405371, 192153584119246574] : List ℕ).getD (i &&& 15) 0
            else
              ([192153584122440442, 192153584123162538, 192153584123509418, 192153584123510783, 192153589469850362, 192153877299768251, 192154687907736298, 192154963814645760, 192154963814646000, 192154963859385002, 192154963859385082, 192154963880684282, 192155044390023082, 192155049713991680, 192155049758732282, 192155050049536000] : List ℕ).getD (i &&& 15) 0
    else
      if i < 288 then
        if i < 240 then
          if i < 208 then
            ([192155050094276607, 192435063373081322, 192505433191066362, 192527423759186687, 197783169535750058, 197805160103870383, 211294174579436458, 211368942511045563, 216176080698998784, 217017207095033856, 217020518463700992, 217020518497779840, 217020518514032640, 217020518514819072, 217020518514819264, 217020518518017228] : List ℕ).getD (i &&& 15) 0
          else
            if i < 224 then
              ([217020518527598832, 217020518530809855, 217021346369765616, 217073295878308044, 217205239287029994, 217231627968774384, 226027855210612928, 226062902143779008, 226063040066355200, 226063040102566024, 226063040117473472, 226063040119605448, 229683581049372672, 229687085689208832, 229687085742689280, 230285229195562120] : List ℕ).getD (i &&& 15) 0
            else
              ([230531317400076480, 230531523504242688, 230531523555360960, 230531523557723136, 230531523558509760, 230566708467502280, 230580782484160512, 230580782538473472, 230580796228681932, 230583128127490184, 230584093903945728, 230584093955064000, 230584093958258688, 230584093958258880, 230584231934083072, 230584231934083264] : List ℕ).getD (i &&& 15) 0
        else
          if i < 256 then
            ([230584231934085256, 230584231934085320, 230584287231790080, 230584300116692160, 230584300653563080, 230584300867682304, 230584300868518092, 230584300903893128, 230584300918800576, 230584300921162752, 230584300921995264, 230584300921995456, 230584300921997448, 230584300921998336, 230584300921998540, 230584300921999359] : List ℕ).getD (i &&& 15) 0
          else
            if i < 272 then
              ([230584300934582220, 230584300934791167, 230585177095327692, 230585180517879807, 230805082910748672, 230808604716825855, 233962052182134732, 233975246523006927, 235105561724387536, 249724891400293836, 249799659331902941, 253049865297985728, 253190053030658240, 253190604874317824, 253190604916916384, 253190604925436096] : List ℕ).getD (i &&& 15) 0
            else
              ([253190604933955808, 263464598351383040, 264212277667474090, 264309036167203520, 264489721146548224, 264492653132819114, 264493032566333632, 264493170542160072, 264493756877635584, 264493756922374826, 264493756928753856, 264493756930885832, 264493756937273568, 264493756938455552, 264493756939152042, 264493756939242176] : List ℕ).getD (i &&& 15) 0
      else
        if i < 336 then
          if i < 304 then
            ([264493756939411456, 264493756939411648, 264493756939414186, 264493756939414250, 264493756940480238, 264493756943674106, 264493756944744447, 264494032891063034, 266613647705165004, 266754387341135084, 267968266699279872, 268714777784265386, 268715945952804864, 268715945997544106, 268715946006285312, 268715946015370922] : List ℕ).getD (i &&& 15) 0
          else
            if i < 320 then
              ([268864897763036364, 268865481870200012, 268865481878589132, 268953444151070432, 268997356567833322, 268997425224482816, 268997425269222058, 268997425278749888, 268997425286261482, 268997425287048874, 268997425287311082, 269010912952500224, 269010912961028096, 269013844884455424, 269013844929194666, 269013844938768384] : List ℕ).getD (i &&& 15) 0
            else
              ([269013844947298986, 269014431336025292, 269014431344553164, 269014776284111072, 269014948691050496, 269014948735789738, 269014948745363648, 269014948752829162, 269014948753894058, 269014948753894122, 269015013178404522, 269015017473371882, 269015017678962688, 269015017723701930, 269015017733278924, 269015017741807342] : List ℕ).getD (i &&& 15) 0
        else
          if i < 368 then
            if i < 352 then
              ([270215977705144320, 270220100810833920, 270220100873748480, 270220116979876080, 270571949963673680, 270923799053598880, 271063714055848128, 271064538625867776, 271064538676986048, 271064538688782336, 271064538689568960, 271205278325539040, 271271508804894720, 271271508868792320, 271271524974919920, 271272888627036240] : List ℕ).getD (i &&& 15) 0
            else
              ([271274268385280160, 271274820224679936, 271274820275798208, 271274820288577536, 271274820288577728, 271275372191875296, 271275632037396480, 271275644922298560, 271275648079626240, 271275648079626480, 271275648080609520, 271275648092405808, 271275648100925520, 271275648113705088, 271275648121569280, 271275648122224640] : List ℕ).getD (i &&& 15) 0
          else
            if i < 384 then
              ([271275648122224800, 271275648129957888, 271275648130744320, 271275648130744512, 271275648139264224, 271275648142540800, 271275648143196320, 271275648143327424, 271275648143523840, 271275648143524000, 271275648143524032, 271275648143524080, 271275648143527935, 271275648143537139, 271275648143585535, 271275648144594421] : List ℕ).getD (i &&& 15) 0
            else
              ([271275648145664762, 271275648146673648, 271275648146722044, 271275648146731248, 271275648146735103, 271275699884458995, 271275820613307130, 271275905841565680, 271275906848198655, 271288842484396275, 271319629279764730, 271341618841252080, 271341619847885055, 272405963343860209, 273536278544196338, 274653399403660272] : List ℕ).getD (i &&& 15) 0
  else
    if i < 592 then
      if i < 496 then
        if i < 448 then
          if i < 416 then
            ([274666542003597552, 274666593680621568, 274666593693414195, 274666593744519408, 274666593744532467, 274666593747730431, 276905233578132976, 276927137911361776, 276927224146253301, 280282984839317744, 280318031772483824, 280318169682280448, 280318169718491272, 280318169746178288, 280318169748310264, 281479271742966272] : List ℕ).getD (i &&& 15) 0
          else
            if i < 432 then
              ([282225576669522602, 282226950993346560, 282226951038085802, 282226951056261120, 282226951059057322, 282226956427766522, 282358894467779272, 282508155453090538, 282508430265024512, 282508430309763754, 282508430326803178, 282508430328725696, 282508430330735274, 282508430330997482, 282534647214047472, 282534818946744320] : List ℕ).getD (i &&& 15) 0
            else
              ([282534818990787072, 282534819010642160, 282534819012741872, 282570003921734392, 282574488404467712, 282577420390738602, 282577937800079560, 282578524197333738, 282578627613163520, 282578627657900032, 282578627677061360, 282578627679199472, 282578765655025912, 282578799477893872, 282578800082944000, 282578800127683242] : List ℕ).getD (i &&& 15) 0
        else
          if i < 464 then
            ([282578800136194248, 282578800144722666, 282578800146841840, 282578800147958272, 282578800148654762, 282578800148941552, 282578800148973816, 282578800148979712, 282578800148979952, 282578800148982442, 282578800148982522, 282578800150052863, 283709115349318651, 283731105917438976, 284627496463027404, 284628321084165324] : List ℕ).getD (i &&& 15) 0
          else
            if i < 480 then
              ([284628321096748236, 284786447028781296, 284786653120167936, 284786653173648384, 284786653184065776, 284786653187214576, 284821838096207096, 284835084312231936, 284838602695757004, 284839223519870976, 284839223574183936, 284839223583768816, 284839223586963696, 284839361562790136, 284839429745396976, 284839430483607552] : List ℕ).getD (i &&& 15) 0
            else
              ([284839430537923788, 284839430547505392, 284839430550703356, 286730619406954154, 286880155270172364, 287038487360638704, 287082468496879354, 287095680218947584, 287099819493679344, 287099991963462394, 287100060951375614, 287104476244869120, 287104476310929408, 287107396888693248, 287107981004246016, 287108599479533568] : List ℕ).getD (i &&& 15) 0
      else
        if i < 544 then
          if i < 512 then
            ([287108857111511040, 287108857124094720, 287108857155553792, 287108857164991488, 287108857174425600, 287108857176525312, 287108857177571328, 287108857177573888, 287108857177574400, 287108857177575168, 287108857177575423, 287108857177636623, 287108857178410956, 287108857178619903, 287108870062477248, 287108873283702768] : List ℕ).getD (i &&& 15) 0
          else
            if i < 528 then
              ([287108874290335743, 287174828881936143, 287333160972402483, 287390336449515328, 287460706267500368, 287482696835620693, 287671815721455488, 287706991503642368, 287707000629890816, 287707000630448008, 287812555357425568, 287852144218513408, 287855076138024960, 287855076182764202, 287855076204085248, 287855076204784298] : List ℕ).getD (i &&& 15) 0
            else
              ([287855658038635656, 287856244435889834, 287856450594319018, 287856525084462848, 287856525085159168, 287856534211268352, 287856534211825544, 287856534211964808, 287856536426905600, 287856536471644842, 287856536480943240, 287856536489471658, 287856536490475680, 287856536492616362, 287856536492969728, 287856536493526920] : List ℕ).getD (i &&& 15) 0
        else
          if i < 560 then
            ([287856536493625248, 287856536493662208, 287856536493664938, 287856536493666048, 287856536493666218, 287856536494014463, 287856541795614720, 287856541862375418, 287948901241847808, 287952212661633216, 287953282108493568, 287953294926544896, 287953294977663168, 287953294990246080, 287953294992609024, 287953294993133440] : List ℕ).getD (i &&& 15) 0
          else
            if i < 576 then
              ([287953294993391616, 287953294993391808, 287953294993395456, 287953294993395648, 287953294993444812, 287988479365517248, 287988479901568768, 287988479902125960, 287988479902355392, 287988479902388168, 288001677800030208, 288005196170972364, 288005196183555276, 288005780299108044, 288005813853536448, 288005986189101768] : List ℕ).getD (i &&& 15) 0
            else
              ([288006020817276108, 288006058665840384, 288006058666675968, 288006067793481608, 288006071550742272, 288006071551528896, 288006071551577856, 288006071551578048, 288006072088448768, 288006072088448904, 288006072088448960, 288006072088448968, 288006072289984512, 288006072344300748, 288006072352689868, 288006072356048640] : List ℕ).getD (i &&& 15) 0
    else
      if i < 688 then
        if i < 640 then
          if i < 608 then
            ([288006072356880384, 288006072356883660, 288006072356884224, 288006072356884428, 288094034629365728, 288136551181757098, 288137654988352234, 288138015698583552, 288138015743322794, 288138015749701824, 288138015760362218, 288138015762284736, 288138015764556522, 288138015764647680, 288138015765344170, 288138015765434304] : List ℕ).getD (i &&& 15) 0
          else
            if i < 624 then
              ([288138015765606378, 288151211381547008, 288154143367817898, 288155522052319978, 288155603656699818, 288155607884627968, 288155607951667178, 288155608153063424, 288155608220102638, 288160007474577408, 288163525052796096, 288164146682265600, 288164146746163440, 288164146748325888, 288164146749309168, 288164318548003568] : List ℕ).getD (i &&& 15) 0
            else
              ([288164352907742448, 288164388341223168, 288164401226125248, 288164404380303360, 288164404425001632, 288164404434570432, 288164404444201200, 288164404446300912, 288164404446367488, 288164404447023008, 288164404447154112, 288164404447346688, 288164404447346928, 288164404447350000, 288164404447350528, 288164404447350768] : List ℕ).getD (i &&& 15) 0
        else
          if i < 656 then
            ([288164404447412223, 288177598788222963, 288199589356343288, 288208127214461168, 288208299684244218, 288208384912502768, 288208385516503040, 288208385561242282, 288208385580400880, 288208385582541562, 288208385582567168, 288208385583263658, 288208385583550448, 288208385583591418, 288216923307491568, 288217181005533168] : List ℕ).getD (i &&& 15) 0
          else
            if i < 672 then
              ([288217181810839548, 288225978105200640, 288225978149937152, 288225978159513600, 288225978168041472, 288225978169098240, 288225978171260928, 288225978172096512, 288225978172293120, 288225978172305408, 288225978172306227, 288225978172309503, 288225994278433008, 288225995285065983, 288226236876979983, 288226271370932497] : List ℕ).getD (i &&& 15) 0
            else
              ([288226854345634560, 288226857768186675, 288227357930549248, 288227357930549328, 288227444165440853, 288228323761319936, 288228323761322120, 288228726951374848, 288228737688793248, 288228898750066688, 288228898750069248, 288228910091468800, 288228910136208042, 288228910158573568, 288228910158576298, 288229276707188736] : List ℕ).getD (i &&& 15) 0
      else
        if i < 736 then
          if i < 704 then
            ([288229289524985856, 288229289576104128, 288229289592090624, 288229289592090816, 288229427567915008, 288229427567917256, 288229482865618944, 288229482865622016, 288229495750520832, 288229495750524096, 288229496488722432, 288229496543038668, 288229496555827200, 288229496555830476, 288229841495388384, 288230013965171434] : List ℕ).getD (i &&& 15) 0
          else
            if i < 720 then
              ([288230082953084654, 288230101340909568, 288230114225811456, 288230114225811648, 288230117379932160, 288230117424668832, 288230117434245312, 288230117443830000, 288230117445968112, 288230117445992448, 288230117446975728, 288230117447024880, 288230117447036928, 288230117447037088, 288230117447037120, 288230117447037168] : List ℕ).getD (i &&& 15) 0
            else
              ([288230117447041023, 288230169187972083, 288230255422863608, 288230289245731568, 288230289849712640, 288230289894451882, 288230289913610480, 288230289915751162, 288230289916817408, 288230289916817648, 288230289916820138, 288230289916820218, 288230323605470448, 288230324410776828, 288230358971842560, 288230359037906688] : List ℕ).getD (i &&& 15) 0
        else
          if i < 768 then
            if i < 752 then
              ([288230359038947328, 288230359038951168, 288230370447458218, 288230371923849216, 288230371923853248, 288230372662050816, 288230372729159628, 288230375077969920, 288230375141867760, 288230375144034048, 288230375145017328, 288230375145074688, 288230375145074928, 288230375145078528, 288230375145078768, 288230375749058560] : List ℕ).getD (i &&& 15) 0
            else
              ([288230375816167418, 288230376084602880, 288230376084606975, 288230376085647615, 288230376087813903, 288230376097395507, 288230376106971136, 288230376106972501, 288230376120811520, 288230376120813704, 288230376126545920, 288230376127201440, 288230376128643072, 288230376128645632, 288230376129339392, 288230376129342122] : List ℕ).getD (i &&& 15) 0
          else
            if i < 784 then
              ([288230376134934528, 288230376135720960, 288230376135721152, 288230376138080256, 288230376138083328, 288230376138915840, 288230376138919116, 288230376146381546, 288230376147447534, 288230376147517440, 288230376148500480, 288230376148500720, 288230376150641402, 288230376150663168, 288230376150667008, 288230376151363498] : List ℕ).getD (i &&& 15) 0
            else
              ([288230376151449600, 288230376151453632, 288230376151498752, 288230376151502796, 288230376151650288, 288230376151698684, 288230376151707648, 288230376151707888, 288230376151710378, 288230376151710924, 288230376151711488, 288230376151711743] : List ℕ).getD (i &&& 15) 0

noncomputable def lowT0 : BT :=
  packedTree lowDict lowRaw 10 6 51 [2810872675753594931, 14237448897340594, 11903846154762343274, 1729605335712874508, 14021079479995992397, 3749434883678142666, 9262327264872404453, 911514161872733771, 11570874504520951088, 10296113898578257205, 11903617460866944960, 10667002539552023457, 2561432478026709196, 4083801968177980720, 4669917889556450533, 10577068800991641748, 14864346413442322723, 14502730919490393152, 16697461293078972052, 5153400998903497740, 1420926600455863026, 10552236922662785777, 6796851641566155043, 910867178237010489, 6018089747200496518, 9550135016961489806, 4133832988900424977, 9866023804188793249, 5658377426031874434, 153448]

noncomputable def lowT1 : BT :=
  packedTree lowDict lowRaw 10 6 52 [4252024075480420403, 10255677191124476821, 16535169588533279048, 2564205377631966852, 4149582483619812562, 10723690892703892226, 10233085644352032343, 10248032968060183860, 16250642234396723648, 232320567813878676, 5427946011738060093, 6056467629220511950, 4062642966413674007, 9661386219747346661, 11602180021075086930, 14868516333637918470, 16250127547798266944, 16747002499592799380, 12502219423708079116, 3717129087705024845, 4062531886949565968, 4186750645299289317, 9660277970064401667, 10801101476793627219, 6796847517406933027, 2320361933490415113, 16517111076438561673, 160733565600936891, 6310918790547138863, 8740644897214939278, 13875167783747325157, 10565546571032147]

noncomputable def lowT2 : BT := BT.fork lowT0 [3, lowDict 254, lowDict 505, lowDict 613, lowDict 665] lowT1

noncomputable def lowT3 : BT :=
  packedTree lowDict lowRaw 10 6 51 [5483911623915024932, 7294715280525034041, 6034980024668398487, 4325960094866094442, 4669773857406818277, 11071321267924213331, 6558167079807410227, 1902934464503538240, 14009723225755058762, 2217057664451617932, 2635980448823724236, 17963775623276202673, 16740534612815252775, 4549273942403092525, 4045513138664710961, 9388004703680393508, 3788871423629398567, 8205297152145234096, 2475331309440502052, 4576302843302548102, 15171946309013540562, 14482601306495946688, 9387710989598864524, 8328502906102682195, 5623069561433866450, 5175031955253902281, 2673489450497102147, 10168958498860749355, 17047365469542680898, 168347935305]

noncomputable def lowT4 : BT :=
  packedTree lowDict lowRaw 10 6 52 [5837872373644472372, 13300476130323338882, 14503430468345700936, 10693958420036986041, 3786650642205068204, 10543808863939011850, 14452920423089999139, 10170115677101804692, 2059491460945070404, 1332947724958499913, 1456005931086943249, 2666783824260518693, 10718798975152507149, 8328502913620326604, 4903618696327774418, 4128837965595251913, 5323909128692998119, 2932446566871618307, 5981704773719069235, 3626283013936751922, 15210520598230926410, 14527637306527749312, 3322317676941952140, 11513613524027440141, 3792001416109967564, 3640916524947155056, 3003958746913982755, 11521670828694044243, 11178578581752705076, 10583622732112274226, 3153564903496535748, 4123592073117867081, 586855279965955154]

noncomputable def lowT5 : BT := BT.fork lowT3 [4, lowDict 148, lowDict 254, lowDict 505, lowDict 646, lowDict 665] lowT4

noncomputable def lowT6 : BT := BT.fork lowT2 [3, lowDict 595, lowDict 602, lowDict 665, lowDict 753] lowT5

noncomputable def lowT7 : BT :=
  packedTree lowDict lowRaw 10 6 51 [10583581767724921620, 2644676287574637220, 2181166079773969989, 4411579926467856655, 14482103683967267108, 11233324557960647240, 13018870733107045501, 7805448903987473490, 1635700099259322967, 12775461660081697100, 5192423093082082058, 14497325576329100081, 11755675078360425268, 3444218175981531787, 5517527247104429138, 14208866501759075891, 15214499172507525948, 3714504548137764236, 3803618608390753030, 10129354830085669923, 14208303556100591155, 2548128245124244348, 39087509839045]

noncomputable def lowT8 : BT :=
  packedTree lowDict lowRaw 10 6 52 [10583622286446688532, 3551399679668933452, 6684796745885567251, 5558705026248787236, 5573913530070259336, 1239770636042710537, 3321759121347057754, 6015713869620886853, 4127884596468716754, 1500409599657031717, 10725723049159263827, 5605438725092929828, 10558290051786944009, 7293423548707490500, 3730267141059978424, 2639572518986533174, 5339671999625204969, 5272353206205755281, 10543911826282045516, 2682090469219773892, 4363127278434171977, 17955590345403057298, 10264025247661181228, 18019827134264283731, 10569546939885970744, 2880407182526269380, 2645553328458873925, 709969795977352305]

noncomputable def lowT9 : BT := BT.fork lowT7 [4, lowDict 170, lowDict 254, lowDict 578, lowDict 691, lowDict 753] lowT8

noncomputable def lowT10 : BT :=
  packedTree lowDict lowRaw 10 6 51 [5697700206810026292, 17376185495797180281, 1317863997421281428, 3788975602357762375, 1823416107653371089, 14164513060594950118, 5559475276784194131, 15732134058447971640, 16518157969054962249, 6036110451470836894, 4344046923705108962, 4959163118831050597, 11521677125838569043, 5559810281028506263, 18326207444434281780, 11906471953311928905, 1390348394444174496, 9193202763937872205, 2643727301720886326, 5332917012496749809, 11647773517258771730, 5697697938332226189, 17376190993355319417, 1317921176320905108, 2639783641192376655, 1889914823568495857, 10732399671197321518, 5697699621959406312, 17376218481146015305, 190868]

noncomputable def lowT11 : BT :=
  packedTree lowDict lowRaw 10 6 52 [15038900494987860516, 11906471977231995780, 6036110945392075963, 4056950350200064942, 5459017802069421285, 10727913765909122579, 13289217937631838927, 14916849433161556276, 5923127353430500658, 13251930662934461416, 16181636769068279888, 18276243817613577402, 14685403906776046754, 13972508361178227860, 17009292292527538384, 4062474191445920012, 3652477115789904165, 10800532651862740516, 4252323073030860852, 5858680329771213203, 2740806299113542888, 15843824376568724493, 2164298770433590584, 5282199250656317455, 4357272861350795011, 14376129088578425123, 6067554379912254611, 2469049577258227773, 2539669706891044617, 1]

noncomputable def lowT12 : BT := BT.fork lowT10 [4, lowDict 170, lowDict 595, lowDict 665, lowDict 747, lowDict 753] lowT11

noncomputable def lowT13 : BT := BT.fork lowT9 [4, lowDict 170, lowDict 593, lowDict 639, lowDict 665, lowDict 753] lowT12

noncomputable def lowT14 : BT := BT.fork lowT6 [4, lowDict 170, lowDict 239, lowDict 505, lowDict 665, lowDict 753] lowT13

noncomputable def lowT15 : BT :=
  packedTree lowDict lowRaw 10 6 51 [14779064181420782116, 1262847587801735752, 1353492436930929788, 2621554872652220621, 9876849752162600240, 10598735851159343500, 3108722489983310280, 12000142192079400581, 5094174014697686417, 5844801851511820851, 2299176811551072744, 4939218746165414033, 14074371748071247650, 10458458202885904932, 3460046141882442600, 380794019926652553, 2634221275150788755, 5256304035479849259, 10926097188998648326, 10537448014049387076, 2578471496979719307, 2634361984964970701, 5330595704014145828, 4185055140455758356, 77]

noncomputable def lowT16 : BT :=
  packedTree lowDict lowRaw 10 6 52 [16871700513442608660, 4028559175835566670, 14452395249654753361, 1702717912936664378, 10649475053177217605, 1464226319041172592, 5282186188083712442, 10508195943464385954, 1883721778183961108, 16233476987687147610, 6235552017971038557, 9576381813280245271, 15106735962575098541, 2442509218268716568, 2204672887847527571, 3857653273123244930, 7654452964216837603, 13408459612905667092, 14035628850926462058, 16034260766230202445, 8257953025149536538, 7035266406885659239, 15718861091868584040, 11694495937812661890, 2902113]

noncomputable def lowT17 : BT := BT.fork lowT15 [4, lowDict 254, lowDict 310, lowDict 505, lowDict 665, lowDict 753] lowT16

noncomputable def lowT18 : BT :=
  packedTree lowDict lowRaw 10 6 51 [5933747948809876004, 11694188126096467944, 2639568524534114425, 5389160210530535706, 10963299199473979810, 5933365902628469268, 7037035321876436968, 5290499524255631926, 9484943068374853537, 2943557151806693705, 5514981268655599237, 5229390113752254752, 10170140141235559987, 14851121779408364008, 16279537537400382024, 2650529130750289036, 4939646047797528762, 5268689057940411618, 10156220345556192547, 14925572939159474773, 17448235934423787016, 2470644631462893452, 2636896737048291615, 5281905290782131832, 5257992786824938243, 10226768056626]

noncomputable def lowT19 : BT :=
  packedTree lowDict lowRaw 10 6 52 [217097807010017332, 5634927755282867509, 1313939643121500745, 9387543570624435068, 6019362426085164175, 3800760223885680786, 5331790581585977317, 5255758593205243651, 11521673405674522195, 7015131379156301860, 8657208024618313016, 9388515666947064400, 6019365999497487623, 12397610262990930130, 4069383522514864405, 13894259636819463461, 10724667260111720795, 947225494045119072, 7018931566223447692, 5627346777227453000, 1744182655250793289, 16250574064946387034, 236806321910854804, 2619459135663654339, 3788901562924091726, 5030242922174635376, 5501801730116195554, 6786982452545478979, 10728214086485102116, 5627336598674076708, 12980663722443354345, 3317268472245932934, 6018836758725238025, 39965151378]

noncomputable def lowT20 : BT := BT.fork lowT18 [4, lowDict 291, lowDict 464, lowDict 505, lowDict 665, lowDict 753] lowT19

noncomputable def lowT21 : BT := BT.fork lowT17 [4, lowDict 254, lowDict 505, lowDict 537, lowDict 646, lowDict 665] lowT20

noncomputable def lowT22 : BT :=
  packedTree lowDict lowRaw 10 6 51 [10611126162581693492, 12980663724322399496, 4776434769763388807, 6022194394376247415, 17080237390131253458, 15029164554068464865, 658995056883617313, 15155607478321078845, 16304452518682698832, 4776430401781655444, 7031493721613211795, 4975678764293066962, 11046806865534424290, 15029362518474951984, 14169793999141424676, 12070293747519788084, 10543921894347580726, 2682059889057092560, 6039488593572022541, 3788901977455544706, 5087663817423610160, 5331790720098669794, 7653907788586187523, 13187464336611775059, 5616106864993690422, 6534170164797080137, 12520237657176417427, 3788893833696458897, 3942623621697203056, 5296887832650227685, 7831817566053388035, 609828]

noncomputable def lowT23 : BT :=
  packedTree lowDict lowRaw 10 6 52 [6558167010852106292, 11408588279102366279, 12696936947429081929, 16304982298335257711, 9460178410672239764, 2625792322698557226, 3788901569500760398, 5128196214069162672, 5282187393325372641, 8264163130280990467, 11521677219605335588, 5630731890850068516, 10543921913674934377, 16517020916732023776, 237061662697338015, 6018550954941823075, 3792634760308935222, 4064220805059544688, 5331790857537625509, 9777372605104820995, 11521677322684677715, 8864011222656643124, 5636687248765429048, 3473564916237140809, 11905427257286349705, 236863750709195931, 6019395379507050643, 3792845867346774490, 4076605704504576272, 5335168557258154213, 13894323525792600324, 10728220881748315684, 948915154278470278, 5630837444687749708, 15187427543059605721, 189939983552]

noncomputable def lowT24 : BT := BT.fork lowT22 [4, lowDict 443, lowDict 548, lowDict 595, lowDict 665, lowDict 753] lowT23

noncomputable def lowT25 : BT :=
  packedTree lowDict lowRaw 10 6 52 [14703070354491160869, 15195624414802740296, 16306422840835318976, 3204678529611648148, 2648348369891773453, 17191614493846604110, 4327158769693999314, 670530297783097381, 203547743551752486, 14224858714262786611, 17380878329573884110, 16514749394705076994, 851414675921446303, 6019343154571196560, 17029257996738620502, 5771055695259259920, 123718472683397714, 2595685428430050597, 5791542615460997270, 5576916933888994225, 14707785061098635724, 9353564535202722392, 1394425192203236654, 2596083522936844423, 14882516811657664846, 6435120530918295745, 10719125997458849554, 9746731394625738367, 6232709691358896704, 2476249646899916]

noncomputable def lowT26 : BT :=
  packedTree lowDict lowRaw 10 6 52 [4334407425807005989, 14000856999673963099, 2588538598600615316, 8001037506611302612, 700913414709774978, 11214620168441861514, 14010286409228045536, 3094137638982657439, 9188823872492950096, 738051117596739906, 6064638219541723429, 10544510208641870580, 2711099554510201003, 16470847720698546873, 12668995993834441775, 4814142814976459344, 1523627341182598853, 863043013055941755, 14677612974700271140, 5922479398227145040, 3822846991193570505, 4674528992031870449, 17606016861078918370, 18149879474335028288, 14131531841639658064, 148]

noncomputable def lowT27 : BT := BT.fork lowT25 [5, lowDict 35, lowDict 170, lowDict 254, lowDict 505, lowDict 665, lowDict 753] lowT26

noncomputable def lowT28 : BT := BT.fork lowT24 [4, lowDict 548, lowDict 595, lowDict 665, lowDict 711, lowDict 753] lowT27

noncomputable def lowT29 : BT := BT.fork lowT21 [4, lowDict 379, lowDict 541, lowDict 593, lowDict 665, lowDict 753] lowT28

noncomputable def lowT30 : BT := BT.fork lowT14 [4, lowDict 254, lowDict 274, lowDict 563, lowDict 665, lowDict 753] lowT29

noncomputable def lowT31 : BT :=
  packedTree lowDict lowRaw 10 6 51 [6110843709473316629, 7293738221762267260, 4957502764528979021, 8918625007813417164, 16759674911253597508, 3432395131021895756, 4962831845508338225, 9157211284952153289, 17029324018979826774, 10399894096119092306, 14230333937994932824, 4852853275824127892, 2528199606133735775, 16759127781008469077, 8300786619461700701, 4401578992265153761, 5987739273552139544, 5931349460308388950, 9873630400230821794, 6082089676755890981, 7409710448113903084, 11440630974776498508, 1943907475723684166, 966014751715153187, 10406640983651698364, 9528]

noncomputable def lowT32 : BT :=
  packedTree lowDict lowRaw 10 6 52 [17803672700777001269, 18326024230524675377, 5124468907831173721, 2705756540031667909, 6031577624612118003, 9895465969287029729, 5630658368823150462, 5160919990332240473, 9221215342998080589, 16035459241846100180, 2392296645276813511, 14737410293830014515, 4189918727830192984, 7293738505230164769, 9937358052494175309, 11153531379724211964, 13300750526768853768, 5574508712709239944, 14738536202304276636, 5231926439982883416, 9937356555927823787, 12647613956402337528, 2484339611428358472, 2855940807891391946, 15443813478276360402, 5251062360324475344, 18341270944855150469, 153512915848]

noncomputable def lowT33 : BT := BT.fork lowT31 [5, lowDict 112, lowDict 170, lowDict 254, lowDict 505, lowDict 665, lowDict 753] lowT32

noncomputable def lowT34 : BT :=
  packedTree lowDict lowRaw 10 6 51 [4364525239928175141, 5260069571284410971, 16655417691121188489, 11691241646326802580, 2610440092837120348, 4585325555983881674, 14487667998451920114, 10695086811026957750, 11694619331808811468, 2679982166409939292, 10188042114950626899, 4076998831868447052, 4189811693159280995, 7292234433721326117, 10729990971745453709, 2721739477134562408, 6021476428446246202, 4902536021023019970, 17335683815999617573, 14505682442374013524, 10729990369564042568, 5659150624028251496, 6642079534004132873, 6487794311059624866, 6026473622894843670, 3901662680851240754, 8171184026952266789, 17736607126824503177, 3161]

noncomputable def lowT35 : BT :=
  packedTree lowDict lowRaw 10 6 52 [9553323200178633253, 2172356290142630251, 16310433202111446565, 5154731854391620177, 13301105681439769161, 9903805159393895572, 10855123356978727239, 7787377837828248760, 3685411404309417609, 9390957778707994774, 2682497780295764320, 6026477144766977412, 4189868867763919634, 11697792808396365093, 2710262414919279187, 7424347163705287994, 2682497690101516657, 5882641232645625278, 10793480388618853538, 7147867515345474792, 8297066636713217673, 5659168729344534742, 6654771196723571913, 11351690687818126242, 3788908919601314341, 670624477554647642, 10729991894277432755, 2721771706567056144, 47129914]

noncomputable def lowT36 : BT := BT.fork lowT34 [5, lowDict 148, lowDict 254, lowDict 379, lowDict 505, lowDict 627, lowDict 665] lowT35

noncomputable def lowT37 : BT := BT.fork lowT33 [5, lowDict 143, lowDict 231, lowDict 254, lowDict 379, lowDict 505, lowDict 753] lowT36

noncomputable def lowT38 : BT :=
  packedTree lowDict lowRaw 10 6 51 [5999739451828680757, 15362100744196251394, 14505682555803309224, 10729991971586844086, 2711137505006279608, 3848489574975350066, 2683060504763500901, 6017749461985432882, 5630666340287436418, 668517797975016025, 14004207563790766995, 6018930391034155603, 5624276206725918934, 1822995573848109193, 16201276986521095534, 8253213611619077268, 7485358392960652883, 239350355465331026, 2676754553627816531, 8688737773446637178, 7773585072293942427, 9930025233047331410, 11306452680974148915, 3635216693000754968, 2826613246478748009, 8494447679116973695, 14541851934689947794, 11454998896627557780, 0]

noncomputable def lowT39 : BT :=
  packedTree lowDict lowRaw 10 6 52 [10710114432721730597, 6639009135989661672, 7505242342954761609, 6484233384781412437, 3713814418033901474, 10832045492664811029, 6292240760791408760, 2677669346130140809, 6274818201163343994, 8253442842771490274, 4369028845863992357, 5354645163464696411, 14855609516431130377, 16759206997389604948, 11214616851560135846, 13124995689891846018, 11697863254449976873, 8001008124559131291, 17894717947526878410, 2824420232387925160, 14604132680330470195, 12779188976612704148, 3370208967441666795, 3651053204204734796, 5533486419888854706, 151182324313]

noncomputable def lowT40 : BT := BT.fork lowT38 [5, lowDict 159, lowDict 254, lowDict 360, lowDict 505, lowDict 665, lowDict 753] lowT39

noncomputable def lowT41 : BT :=
  packedTree lowDict lowRaw 10 6 51 [2652176621266778405, 5539081604652806748, 16017417931957522117, 16471064837257248396, 14226874769203242190, 11179479694238633198, 3628780684385387827, 2715755146589016891, 6644162316058178475, 9335096477462248114, 14757957977318337317, 10154712686369911384, 14901449309910803850, 3691565568102586632, 16471444168768856037, 10727296389682360526, 14757949453636974885, 6220466198925894968, 14899267456736743660, 2217263254825998668, 3907740439683156301, 18092425880783928085, 2681465959188469045, 6405486241769535225, 11521671825395511217, 9449222949]

noncomputable def lowT42 : BT :=
  packedTree lowDict lowRaw 10 6 52 [5541614292827928869, 18092530691828443129, 1529037035820225848, 17029855361712339131, 10930615407690421476, 16944124979812963155, 7933456776108094265, 5132822804421311305, 17605955144056106070, 10731493336573301992, 10543990717034065380, 2708016730066375607, 15318134264307530873, 14223269047521761530, 8729584453410180926, 17711695201180241724, 8017932513273075896, 15318571459658141007, 5284837735538428149, 13341138727860834222, 15085955917714672190, 12558690067722425323, 17606399700622488527, 4394357189980214525, 2536647208717185371]

noncomputable def lowT43 : BT := BT.fork lowT41 [5, lowDict 170, lowDict 224, lowDict 254, lowDict 505, lowDict 665, lowDict 753] lowT42

noncomputable def lowT44 : BT := BT.fork lowT40 [5, lowDict 170, lowDict 203, lowDict 254, lowDict 505, lowDict 665, lowDict 753] lowT43

noncomputable def lowT45 : BT := BT.fork lowT37 [5, lowDict 148, lowDict 254, lowDict 505, lowDict 665, lowDict 729, lowDict 753] lowT44

noncomputable def lowT46 : BT :=
  packedTree lowDict lowRaw 10 6 51 [4257389265980570389, 1532062892004414788, 4898532398193787451, 13480758279177222933, 1533118423192245573, 13571262466060797563, 14781883343153419579, 6810835384233865560, 1552850153710537669, 6123511555894366843, 10764425914341438245, 12778233529130375884, 6152956496086914399, 14222092106223414193, 18092521928190940654, 2690895371474507094, 17029631830725777947, 10765270335791846756, 6865072643613747404, 385650567081789129, 6541875024182701143, 819306930]

noncomputable def lowT47 : BT :=
  packedTree lowDict lowRaw 10 6 52 [8869096450007399189, 7542568601764701530, 10144758475808463745, 14742043385416483414, 12659994274957938024, 12778317091961549141, 10796731762981557695, 14219885773552797040, 8869207621233104670, 1539662716807615837, 17030095210537115067, 9723649662015804792, 17390600969872961881, 6325148815505577886, 14005990097582281330, 3888397131362182949, 8167246525204492636, 6506842031597377503, 14224188162840184176, 12192310070302042427, 10071577464938628549, 13343421582787945]

noncomputable def lowT48 : BT := BT.fork lowT46 [5, lowDict 170, lowDict 254, lowDict 360, lowDict 505, lowDict 705, lowDict 753] lowT47

noncomputable def lowT49 : BT :=
  packedTree lowDict lowRaw 10 6 51 [6851568702681364245, 1567005373630453186, 13933879687007026847, 11463251697455914773, 1560549041402484164, 13571326654951041007, 6244166488773383858, 13167494800612962236, 6635738751307537494, 17253668350523572977, 8167506009969881431, 6349918622981380175, 12353752814937712497, 8167567582619726168, 6415784871002724583, 14220096879800010096, 8869197511198857166, 1540225666811368799, 6970188354559500603, 107181267598101]

noncomputable def lowT50 : BT :=
  packedTree lowDict lowRaw 10 6 52 [18092478932223539989, 1540929354299282787, 7186361144189477371, 8869106070734469909, 1541562673017853284, 7474591531078608251, 18092479756856916757, 1542336729245750629, 7618706745998010171, 6174413468417372965, 13397177270017568492, 17029714294091476053, 6176946741773620657, 13541292449503492076, 6323544725382687829, 266089577902962609, 15845573827845796439, 1544940372935513538, 8177153126635499643, 18092492676119214869, 113]

noncomputable def lowT51 : BT := BT.fork lowT49 [5, lowDict 170, lowDict 254, lowDict 391, lowDict 505, lowDict 665, lowDict 753] lowT50

noncomputable def lowT52 : BT := BT.fork lowT48 [5, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 762] lowT51

noncomputable def lowT53 : BT :=
  packedTree lowDict lowRaw 10 6 51 [6199612475805448981, 12850975128717478636, 12450584481828337450, 14742118257031216412, 14515338173100841418, 10882230085289663654, 7788741026088340140, 12450584619267206853, 14742026997968768604, 3724854332241807818, 12778774488826753367, 6294819893140346703, 14510016105998168882, 18092498173682015690, 15991252057870509430, 6312834298665553045, 14223273119150741425, 16099464175902088862, 17639639658406290867, 5533062708350573017, 14742110608097124319, 14224734398021497334, 7115341477378875470, 2268869]

noncomputable def lowT54 : BT :=
  packedTree lowDict lowRaw 10 6 52 [6272840946650381077, 3381172227026605292, 17029856131099192406, 6227612239913571911, 7776685630843939564, 17029919902777928790, 6228738140709607030, 8497261648532631532, 17029931997406227542, 16983456285685749367, 12851597343000605017, 1558711624430295549, 11509817046310690683, 10844646286232116005, 7789537072506896300, 1558380804473091785, 11644942639129010235, 6234086165552322189, 9686212036057794028, 17029950689105341526, 183500066314278536]

noncomputable def lowT55 : BT := BT.fork lowT53 [5, lowDict 170, lowDict 254, lowDict 505, lowDict 556, lowDict 665, lowDict 753] lowT54

noncomputable def lowT56 : BT :=
  packedTree lowDict lowRaw 10 6 52 [16944139917207993109, 12779863968841125796, 6503111387985828411, 12963913675864428210, 6243093365562038038, 12964832745172147436, 17030016659805629526, 6249285815267776195, 12780189642252533740, 6566161786728438547, 2860167481574235057, 8132161388393509211, 14899434646275948229, 14009843885819217260, 6256322690873023269, 15342733485862736364, 17030041948575231062, 6257448590011815641, 15775079097334946028, 17030054043204512854, 209958715702138596]

noncomputable def lowT57 : BT :=
  packedTree lowDict lowRaw 10 6 52 [4522085261966635813, 7993543460481839707, 16052358212467216069, 13563458565224188270, 9706291385642904357, 8172571739239919963, 14965227527695227593, 14664479436456971414, 12910454229746501998, 2824420550882662113, 3685527654977071096, 3627876157293474698, 13603512918513350695, 14742236017920937186, 14513158552360242739, 10832156504691843900, 7703634977782379468, 16252632498304138441, 15622760999838534806, 13340573356852561259, 3329229498847392549, 16374183828770468444, 3732524245573641663, 3227234753198578758, 14724096291192021988, 806807606303430201, 11513]

noncomputable def lowT58 : BT := BT.fork lowT56 [5, lowDict 170, lowDict 254, lowDict 505, lowDict 665, lowDict 747, lowDict 753] lowT57

noncomputable def lowT59 : BT := BT.fork lowT55 [5, lowDict 170, lowDict 254, lowDict 505, lowDict 653, lowDict 665, lowDict 753] lowT58

noncomputable def lowT60 : BT := BT.fork lowT52 [5, lowDict 170, lowDict 254, lowDict 457, lowDict 505, lowDict 665, lowDict 753] lowT59

noncomputable def lowT61 : BT := BT.fork lowT45 [5, lowDict 170, lowDict 254, lowDict 264, lowDict 505, lowDict 665, lowDict 753] lowT60

noncomputable def lowT62 : BT := BT.fork lowT30 [5, lowDict 68, lowDict 170, lowDict 254, lowDict 563, lowDict 665, lowDict 753] lowT61

noncomputable def lowT63 : BT :=
  packedTree lowDict lowRaw 10 6 51 [10738539015193803045, 7451574136141665228, 2707212125228825801, 6484712651622683891, 14794323974490246962, 13426299862525404472, 15083685249563742555, 13711601816927622343, 4916001435748224144, 10748109157450405459, 10544276727545803492, 2711117696452691147, 17964114290097671353, 6102717876975585639, 17497140994353266259, 10844550070218351924, 7189253064288458724, 17318224260788235849, 12415682025591298381, 4076138939202899157, 6429211123572951397, 7715608775404852819, 18326087452444878133, 15455871634789077593, 7558331333604877716, 3860955995867142385, 3865093817474767409, 37]

noncomputable def lowT64 : BT :=
  packedTree lowDict lowRaw 10 6 52 [419033326206000421, 15496404066872824411, 1394425193596794260, 6006167159408244131, 4488229785575775110, 17606242700173350103, 4598554883797587406, 6705654720054284887, 6015724114312908105, 5712081412015938434, 9004144351324752222, 15803792233717864019, 3829630195724805431, 4320172762352472957, 6433340784016323734, 5000138277161350866, 7282115422026294239, 2709448676457377605, 13012679382708360429, 5289822248022728275, 10884519551965865275, 15157233781503841140, 2715781880614000973, 6435091726231311581, 10727536144720333650, 5623540826836907301, 9]

noncomputable def lowT65 : BT := BT.fork lowT63 [5, lowDict 170, lowDict 360, lowDict 595, lowDict 632, lowDict 665, lowDict 753] lowT64

noncomputable def lowT66 : BT :=
  packedTree lowDict lowRaw 10 6 51 [3914706243224582437, 16306770524876001882, 1789220237455205780, 12199518258878110030, 6435137905716466915, 11305509825060360018, 18326225051316450597, 16517318215438651993, 5934484628597825971, 2717822582784915791, 6609687575649096949, 10725408589870616402, 5643674828450096437, 8729547113769823753, 10545519147999449954, 2708030336522335999, 6434982943287110521, 10726428936511081362, 10505460415091112229, 15865699201173918295, 14611038646207849876, 3869679558272038849, 5128213878870864561, 14183615828647580898, 11519379130323389898, 10021454228313256245, 10832132616084251959, 11905198627847263716, 2812909292959133]

noncomputable def lowT67 : BT :=
  packedTree lowDict lowRaw 10 6 52 [5733745910162450741, 4117861140976461673, 7852393121787047567, 3739279065327012941, 14864531861607176526, 16471580919453818851, 5290877455989070413, 10841172525809919198, 7802855319385297892, 9193246679424646729, 15658895344137397398, 10734652628504824168, 5733745598849652403, 17952951087732976841, 1322772222159810196, 9193224305493109071, 5498165040545776854, 17964336391459280098, 14183752314808716647, 10728485023301324346, 5697996902781743413, 18326155072408381065, 16518162639026590297, 7703968273332076444, 6036185317229542477, 3863566471190280702, 17964598716786513137, 6505026989461972583, 10732418453135249171, 12639344997261065855, 5697998810116321589, 12167161]

noncomputable def lowT68 : BT := BT.fork lowT66 [5, lowDict 170, lowDict 496, lowDict 595, lowDict 639, lowDict 665, lowDict 753] lowT67

noncomputable def lowT69 : BT := BT.fork lowT65 [5, lowDict 170, lowDict 379, lowDict 536, lowDict 595, lowDict 665, lowDict 753] lowT68

noncomputable def lowT70 : BT :=
  packedTree lowDict lowRaw 10 6 51 [13466208124514663957, 17381014837505495899, 7492106399675744148, 6036185244031329724, 1053812884987967998, 4344127259713717463, 6654771677072040805, 10732418507896082195, 13289270718486002383, 16227924377942621717, 7992005954009223060, 16106362034954354565, 9604805287650231626, 18024912087960603407, 16237491811983347244, 4506247194724160215, 16759446917039354507, 9900375223744015539, 13408675409264102206, 2679991513961600302, 6073331595849904186, 5245724386410048418, 10746488636027551253, 5923125911192914664, 1743942149978517129, 3691722802644052117, 303012153682]

noncomputable def lowT71 : BT :=
  packedTree lowDict lowRaw 10 6 52 [10146294216535964197, 13413274730170508596, 2545867286222578739, 4626245912678773563, 17526780875307411605, 16759639727026244960, 9899443301203349710, 9381899289239227630, 13413290764704359257, 9463343593140069175, 2608626751401771835, 2708038054337272142, 6142025783824365306, 9875827791572997026, 9900381550708577875, 6207149108324011614, 7293738981971530488, 5276945688906653321, 16035459241853046997, 16759609715157469454, 9895028796377304309, 10818841182651076590, 7080858878615556584, 6882997282364563333, 5060398125983631697, 7179113431418049827, 11625035153678246228, 4506226311519425639, 18642]

noncomputable def lowT72 : BT := BT.fork lowT70 [5, lowDict 206, lowDict 254, lowDict 291, lowDict 563, lowDict 665, lowDict 753] lowT71

noncomputable def lowT73 : BT :=
  packedTree lowDict lowRaw 10 6 51 [5558542100331035173, 5926602274029675097, 5929263947718999689, 11857874832549210261, 5258556801661372764, 10349931380693571065, 18024967918240489156, 11698932516623098952, 2711116666735531151, 6504644718668826874, 12363012687015481250, 4405620595220871717, 5926325256423711323, 2687520970028750268, 6642004507300677874, 13876222161898999714, 6423233228920388133, 5971638350834016860, 18341281939972083589, 5672887687868406290, 13808698351436732031, 18024939059281485140, 3452173194886506059, 14666355525028043581, 5705538797984632851, 9419882010286]

noncomputable def lowT74 : BT :=
  packedTree lowDict lowRaw 10 6 52 [2973194433926003237, 6052703141718254167, 1545460137418022789, 5780974098252648382, 261868095611114856, 4189913993894780069, 11699011806014331984, 1544898424416498947, 17894718122546778814, 2976290656649499977, 10736169592699462231, 5685959496362763623, 18341292066335774505, 6382190397203246996, 7734279840161165218, 2976853612029016613, 1561778673122517591, 11698259851730113417, 2703873397663344035, 6358353597077674298, 9878380290748294050, 7019115750708886053, 6237073585901511256, 11698467425110603142, 2704718814731453859, 6382009589749276026, 9646993191633889]

noncomputable def lowT75 : BT := BT.fork lowT73 [5, lowDict 254, lowDict 316, lowDict 458, lowDict 505, lowDict 665, lowDict 753] lowT74

noncomputable def lowT76 : BT := BT.fork lowT72 [5, lowDict 254, lowDict 291, lowDict 338, lowDict 505, lowDict 665, lowDict 753] lowT75

noncomputable def lowT77 : BT := BT.fork lowT69 [5, lowDict 170, lowDict 595, lowDict 639, lowDict 665, lowDict 753] lowT76

noncomputable def lowT78 : BT :=
  packedTree lowDict lowRaw 10 6 51 [6207224407690477077, 11743230195397930488, 13300717361492523093, 9903581133899761060, 6205533908562829133, 7086565706956137464, 18412229439583832019, 9610909776571499872, 6987204396853846255, 1550925015098987971, 8689438771321865406, 9900627849962600984, 13697002542440227303, 2015456355576325510, 17894523121837209686, 6205951860343854625, 2628015459510133752, 7535052521633569846, 9884879574981380456, 10512065799126554259, 2471219876145229912, 7131545399171360184, 39909462]

noncomputable def lowT79 : BT :=
  packedTree lowDict lowRaw 10 6 52 [10539224217267780133, 16252797736200135257, 7275659912807851412, 4069954820806138006, 9887131353309088101, 10620148771395769939, 17736745307641307960, 11699083153742651532, 2698388788851586743, 6382028281446950202, 12959757229678295970, 10501242689224784421, 6547817565384319576, 2625521778157158025, 16657586148047906966, 8266961319634045281, 3144172872921552395, 13413274797816242423, 7293739896665413746, 2626366203372547721, 5140756000954312854, 9509954931760466274, 3432404521675429508, 13413302853884799192, 11699012695072624516, 2712118665426040931, 6484649000208729658, 661153698]

noncomputable def lowT80 : BT := BT.fork lowT78 [5, lowDict 254, lowDict 379, lowDict 505, lowDict 612, lowDict 665, lowDict 753] lowT79

noncomputable def lowT81 : BT :=
  packedTree lowDict lowRaw 10 6 51 [1019195150637283877, 2445042719032320602, 1866907863603619235, 5659168723691526694, 16759811245156437218, 9900944512532470308, 10844537310563508814, 7726087486256063720, 9694308421827972745, 5659169692718491862, 16759738683831460258, 9902510217090444836, 10863959083958002254, 7852188275848389864, 6019397582668889865, 17911558272861690366, 16759847535482615916, 9899818610478121523, 15447501693522241166, 16306563849980355784, 14004309332772425108, 6019366209955640463, 1083508472950022358, 15048255116897785044, 9877903669821215055, 965239891951670867, 10473931094532625836, 15443805562920068408, 1575430173041453264, 152457]

noncomputable def lowT82 : BT :=
  packedTree lowDict lowRaw 10 6 52 [5624978988046119973, 4334033915991507801, 7293739475624382569, 8921866516091538957, 2708029927426701457, 4063919018511395132, 17336135663991197029, 10728216097604538832, 10516134748466969637, 13557405952978281784, 14004284001323733895, 2708037349130188899, 6409225835434051900, 9400197235796881219, 677274216505626148, 5630772992915333517, 3762105913013650265, 16485588353471632265, 4780938398258181524, 6020928203661850747, 5552206655525277910, 1823435378499228898, 15048374174031351145, 10728221982338928164, 966472155951847086, 5630855055949488717, 15483820693552721513, 16306704587468711120, 8005515732657300116, 6019399781693148425, 3873910660643642426, 4076676150558165300, 882234425762759909]

noncomputable def lowT83 : BT := BT.fork lowT81 [5, lowDict 360, lowDict 505, lowDict 548, lowDict 595, lowDict 665, lowDict 753] lowT82

noncomputable def lowT84 : BT := BT.fork lowT80 [5, lowDict 254, lowDict 505, lowDict 537, lowDict 649, lowDict 665, lowDict 753] lowT83

noncomputable def lowT85 : BT :=
  packedTree lowDict lowRaw 10 5 25 [3914623375615491862, 8657495343319712602, 8172148918869971819, 2657359434419580429, 6019373902242249038, 5480151604107985110, 17964336511717446882, 10728220882143004076, 6342753105259289295, 359258840129602556, 4366247519614139480, 2878187378715947019, 13886226595916395104, 13]

noncomputable def lowT86 : BT :=
  packedTree lowDict lowRaw 10 5 26 [11532430678587276070, 13886719198600618597, 826578031100110362, 13171213479722508880, 8960338081431827328, 3454654127239108619, 53701920114455136, 859229523535603297, 13171243235255937852, 17625627702841483200, 9918386727715163147, 11107005734154993855, 17392967668835552248, 55]

noncomputable def lowT87 : BT := BT.fork lowT85 [6, lowDict 11, lowDict 87, lowDict 170, lowDict 379, lowDict 505, lowDict 665] lowT86

noncomputable def lowT88 : BT :=
  packedTree lowDict lowRaw 10 5 26 [8076903120456067878, 12853338969525973344, 5748142335429767227, 14231831968092243329, 13480970237248110959, 2016583726521591301, 4644023091878227096, 517111428579821961, 8264776362401241175, 3392956001883360480, 7496007547111806471, 11561780824514538649, 28]

noncomputable def lowT89 : BT :=
  packedTree lowDict lowRaw 10 5 26 [10384448182511238438, 13964195339221250664, 2084210597938538143, 14936651266654366524, 18183986117716907201, 9219264880370554909, 17393042160710316384, 6959171246317723803, 9917560333325600721, 10968246129771004525, 9471258936416676564, 12665673216346451845, 2]

noncomputable def lowT90 : BT := BT.fork lowT88 [6, lowDict 28, lowDict 170, lowDict 254, lowDict 505, lowDict 639, lowDict 665, lowDict 753] lowT89

noncomputable def lowT91 : BT := BT.fork lowT87 [6, lowDict 14, lowDict 170, lowDict 254, lowDict 505, lowDict 665, lowDict 719, lowDict 753] lowT90

noncomputable def lowT92 : BT :=
  packedTree lowDict lowRaw 10 5 26 [1168627587573742374, 9471280239452598625, 1588643763763478217, 1006033404024982975, 16092031810847414420, 17520732097286342000, 12854179574289321485, 1617499796752101599, 15877836370394615295, 16083033751284389943, 17520854967706557600, 16314848441712430861, 41873239426875615]

noncomputable def lowT93 : BT :=
  packedTree lowDict lowRaw 10 5 26 [18380895675606956822, 2598003203370849806, 7433258171838954586, 18442628635801220081, 17393182898206011744, 6995200045351002383, 1928752893041644450, 5784021154630023462, 9533779109437747810, 4966514703220811315, 5713269817930312188, 74005779652]

noncomputable def lowT94 : BT := BT.fork lowT92 [6, lowDict 55, lowDict 254, lowDict 379, lowDict 548, lowDict 665, lowDict 753] lowT93

noncomputable def lowT95 : BT :=
  packedTree lowDict lowRaw 10 5 26 [8873799628187090710, 10549840753018365969, 1623833876007039251, 1458909068693737851, 4545841210917568278, 1591177038683641363, 17913294111669360127, 686431018061811799, 11054109453801817471, 12101558893494687716, 10670711034672938697, 17392816435479700633, 44]

noncomputable def lowT96 : BT :=
  packedTree lowDict lowRaw 10 5 26 [11107026762307435286, 15159503173689300964, 2766623586048618847, 7637075707474941433, 6900184660964372465, 9646646104821178945, 1592654782815133385, 18183401249471600831, 11236869938287777887, 9890379643516334433, 13747667427016486789, 226615278066182]

noncomputable def lowT97 : BT := BT.fork lowT95 [6, lowDict 87, lowDict 170, lowDict 379, lowDict 505, lowDict 595, lowDict 665, lowDict 753] lowT96

noncomputable def lowT98 : BT := BT.fork lowT94 [6, lowDict 68, lowDict 170, lowDict 505, lowDict 595, lowDict 665, lowDict 753] lowT97

noncomputable def lowT99 : BT := BT.fork lowT91 [6, lowDict 47, lowDict 55, lowDict 170, lowDict 254, lowDict 505, lowDict 665, lowDict 753] lowT98

noncomputable def lowT100 : BT := BT.fork lowT84 [5, lowDict 379, lowDict 548, lowDict 595, lowDict 665, lowDict 753, lowDict 790] lowT99

noncomputable def lowT101 : BT := BT.fork lowT77 [5, lowDict 254, lowDict 379, lowDict 417, lowDict 505, lowDict 665, lowDict 753] lowT100

noncomputable def lowT102 : BT :=
  packedTree lowDict lowRaw 10 5 25 [11559588618093394982, 9709419591283749477, 9158908933291578994, 3580311552373024922, 1945016770213349797, 4353829213512072742, 9741221844130701931, 14954632264590745541, 2017355464346838278, 18380911085950320406, 8572769901716645404, 7917888080]

noncomputable def lowT103 : BT :=
  packedTree lowDict lowRaw 10 5 26 [2627811462182993446, 5151987736913097320, 10672966131599218210, 7322984852158413912, 8252704246834782130, 18192269364313324326, 14375289439651881577, 9001737766265628308, 7055998644145710496, 2668347086046622690, 6470018428452159254, 12854857174099721724, 44974280977215991]

noncomputable def lowT104 : BT := BT.fork lowT102 [6, lowDict 118, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 753] lowT103

noncomputable def lowT105 : BT :=
  packedTree lowDict lowRaw 10 5 26 [5802035563743755046, 11691898659310137698, 1594414003051290441, 17048539258834788607, 14525940669239183492, 4262130652191885390, 12855288212722712353, 5713247615935050271, 17913404111184106696, 2004772673466962052, 4545861592843658546, 9924975440814810658, 14165468144540]

noncomputable def lowT106 : BT :=
  packedTree lowDict lowRaw 10 5 26 [11120269825814035990, 12853880204240128492, 2769371405191905831, 7637130717416071803, 9874317596397021090, 13297432714193042982, 9871826249976898154, 2748613384794099653, 18183442909038060603, 6030994591370221714, 4262220031410670818, 12856748431004779045, 44975861525181011]

noncomputable def lowT107 : BT := BT.fork lowT105 [6, lowDict 137, lowDict 170, lowDict 254, lowDict 360, lowDict 505, lowDict 665, lowDict 753] lowT106

noncomputable def lowT108 : BT := BT.fork lowT104 [6, lowDict 125, lowDict 170, lowDict 379, lowDict 505, lowDict 595, lowDict 665, lowDict 753] lowT107

noncomputable def lowT109 : BT :=
  packedTree lowDict lowRaw 10 5 25 [17912214955720260134, 9894278148836811363, 10729995794107934259, 5731269584563102520, 17913439312752818633, 9913797529657752724, 11051030009498700111, 11394762239071524088, 8873566975621156745, 167726543833200793, 2683624737838434719, 6044508620068526675, 4478447514240524770, 163621]

noncomputable def lowT110 : BT :=
  packedTree lowDict lowRaw 10 5 26 [10994685660415467046, 12308992963479115000, 12548504272457256841, 17461549131659278490, 2683625046002338220, 6044512141941709567, 4478484073002152034, 10729993912159243813, 5659226627769527100, 18183986243327914121, 9214762090213972124, 12709848514545316194, 54828244843241413]

noncomputable def lowT111 : BT := BT.fork lowT109 [6, lowDict 148, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 665, lowDict 753] lowT110

noncomputable def lowT112 : BT :=
  packedTree lowDict lowRaw 10 5 26 [6442446250241441558, 16243420224330180344, 16333344610182062727, 3079097400110844300, 12389797474236930767, 10033955819926303330, 14858073526283972425, 18183501183120309336, 11009326747315099843, 10327646415659518188, 1599480551000813257, 396042074206911]

noncomputable def lowT113 : BT :=
  packedTree lowDict lowRaw 10 5 26 [10146307155778845478, 10155275823422878308, 16011346872966518323, 5997583471219764376, 3727615284785105295, 4301611905936300370, 13769347722522498515, 14910462148457735731, 17206458412703049700, 17048921969361582220, 14529249271525985486, 11137740232364281070, 12336269441766313708, 2878140105]

noncomputable def lowT114 : BT := BT.fork lowT112 [6, lowDict 170, lowDict 202, lowDict 254, lowDict 505, lowDict 665, lowDict 753] lowT113

noncomputable def lowT115 : BT := BT.fork lowT111 [6, lowDict 161, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 753] lowT114

noncomputable def lowT116 : BT := BT.fork lowT108 [6, lowDict 148, lowDict 170, lowDict 379, lowDict 505, lowDict 595, lowDict 665, lowDict 753] lowT115

noncomputable def lowT117 : BT :=
  packedTree lowDict lowRaw 10 5 25 [634704745070837030, 12462370231219368300, 16227519657170235081, 1385897487219223706, 3727615737904155055, 4265590650879908619, 13485683343299814195, 15851642490023667767, 11776827715927073944, 14523492820735477148, 6470045091614772718, 12856436489409060604, 2618235]

noncomputable def lowT118 : BT :=
  packedTree lowDict lowRaw 10 5 26 [15341499599034119974, 10232114203545809507, 1601380508725276489, 4170093807214672319, 11507376842063256325, 5655335370959984259, 17148681249887299256, 14096181532346018968, 4177975352775068061, 5541666804100520575, 12854319733956931945, 6830147951385179063, 23055]

noncomputable def lowT119 : BT := BT.fork lowT117 [6, lowDict 170, lowDict 222, lowDict 379, lowDict 505, lowDict 595, lowDict 665, lowDict 753] lowT118

noncomputable def lowT120 : BT :=
  packedTree lowDict lowRaw 10 5 26 [11023119028578138918, 12102253784945456628, 14933227344491405001, 17048649052607544410, 17001479932781895934, 10371448755603624547, 5711755262876915314, 17048660047724674137, 3166422032655793406, 12782499909314015588, 7253031137842390083, 298929]

noncomputable def lowT121 : BT :=
  packedTree lowDict lowRaw 10 5 26 [11043103748889246502, 17394238704318233788, 7274141763377390763, 3742884073448993777, 17394370645710336357, 3299333701069071679, 17048772576440384533, 14242622000507600207, 9157605939330258191, 5943795763362342484, 17675417310681197605, 492129143207]

noncomputable def lowT122 : BT := BT.fork lowT120 [6, lowDict 170, lowDict 254, lowDict 298, lowDict 379, lowDict 505, lowDict 665, lowDict 753] lowT121

noncomputable def lowT123 : BT := BT.fork lowT119 [6, lowDict 170, lowDict 245, lowDict 254, lowDict 458, lowDict 505, lowDict 665, lowDict 753] lowT122

noncomputable def lowT124 : BT :=
  packedTree lowDict lowRaw 10 5 25 [13485562062676967190, 5975319400198853462, 9616225778038565693, 8256750449234724246, 11054181471816744726, 12102711181815143916, 2763449949455027913, 17030754500895136059, 11630806181319825764, 1625458196600828517, 7560586968824489592, 33834203768769]

noncomputable def lowT125 : BT :=
  packedTree lowDict lowRaw 10 5 26 [7307350545626970918, 1625458236866146922, 7560587170687952521, 10288940734110394701, 17049167325810827222, 14531679638900110696, 4262193307183158926, 7560586584728985946, 10288948774289173561, 18184140402605866966, 14965862167997094256, 12679255496911221093, 54490966431064005]

noncomputable def lowT126 : BT := BT.fork lowT124 [6, lowDict 170, lowDict 254, lowDict 360, lowDict 505, lowDict 505, lowDict 665, lowDict 753] lowT125

noncomputable def lowT127 : BT :=
  packedTree lowDict lowRaw 10 5 26 [4257697421312212758, 8497266714197304926, 17048794188150799449, 3742885344759798136, 17394682907030974822, 7425293833118770815, 14695640119560826865, 17394872023042748774, 7437678735449483003, 6336959812456623089, 7]

noncomputable def lowT128 : BT :=
  packedTree lowDict lowRaw 10 5 26 [4545955835011661590, 1618550481808725624, 8682683314451412991, 13973786302328020774, 17395069935149904231, 7481448096274147259, 14244331205291396081, 4545984559607029519, 1620652748137502333, 18184140552862596543, 13580533275129]

noncomputable def lowT129 : BT := BT.fork lowT127 [6, lowDict 170, lowDict 254, lowDict 379, lowDict 472, lowDict 505, lowDict 665, lowDict 753] lowT128

noncomputable def lowT130 : BT := BT.fork lowT126 [6, lowDict 170, lowDict 254, lowDict 373, lowDict 505, lowDict 665, lowDict 753] lowT129

noncomputable def lowT131 : BT := BT.fork lowT123 [6, lowDict 170, lowDict 254, lowDict 338, lowDict 505, lowDict 665, lowDict 719, lowDict 753] lowT130

noncomputable def lowT132 : BT := BT.fork lowT116 [6, lowDict 170, lowDict 206, lowDict 254, lowDict 505, lowDict 665, lowDict 701, lowDict 753] lowT131

noncomputable def lowT133 : BT :=
  packedTree lowDict lowRaw 10 5 25 [13769336667960229654, 1621154125494294144, 9331201702668697727, 18381024060776988438, 1623054081691948674, 10159864088865706879, 4545977825245085462, 1628683581398128275, 11222713621326238975, 10125078]

noncomputable def lowT134 : BT :=
  packedTree lowDict lowRaw 10 5 26 [4546001464746934038, 1629316900301248158, 11528958462559428031, 6563614235516272406, 10645553575286706684, 7679747228490099738, 6625193521503172593, 17395865981614551402, 7684250829677750907, 12678031747106642929, 10]

noncomputable def lowT135 : BT := BT.fork lowT133 [6, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 625, lowDict 665, lowDict 753] lowT134

noncomputable def lowT136 : BT :=
  packedTree lowDict lowRaw 10 5 26 [18381071614657953558, 1633539025199371949, 12591808024010992895, 9157700677314625302, 1635720456348571311, 13258340810737758719, 13769394117445910294, 484206326759495351, 14244445566253647295, 202396512047]

noncomputable def lowT137 : BT :=
  packedTree lowDict lowRaw 10 5 26 [18381089481722838806, 1638464837585409725, 13726715198827838847, 13769404013051199254, 1639801843783505599, 14068988791982834047, 18381092780257754902, 1640294425043080898, 14195089586917918079, 217424511500054]

noncomputable def lowT138 : BT := BT.fork lowT136 [6, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 753, lowDict 755] lowT137

noncomputable def lowT139 : BT := BT.fork lowT135 [6, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 685, lowDict 753] lowT138

noncomputable def lowT140 : BT :=
  packedTree lowDict lowRaw 10 5 25 [18381092642818109206, 1641068481275172550, 8960780904438351551, 3887007091738319621, 7853092136964452972, 16254888700627850936, 13590185667554696282, 14530081978711825121, 13481121650613151037, 1612635108949038695, 504022920752315]

noncomputable def lowT141 : BT :=
  packedTree lowDict lowRaw 10 5 26 [3011479448419744550, 12855225731591680359, 1617526666066437843, 8267243803364454587, 3148693068437035504, 13485601497329278503, 12855496321068049522, 2785015325352851243, 7637483660644283067, 12636166835643296690, 11081929707316493094, 12517521734607686380, 17398174085587709641, 2]

noncomputable def lowT142 : BT := BT.fork lowT140 [6, lowDict 170, lowDict 254, lowDict 436, lowDict 458, lowDict 505, lowDict 665, lowDict 753] lowT141

noncomputable def lowT143 : BT :=
  packedTree lowDict lowRaw 10 5 26 [11086996255958383398, 12733694516733266668, 896985050931572425, 7807494546565491803, 12960848221260198834, 13397343139828120358, 16054991466350490217, 18008938942631192243, 1065572966989982525, 17049079520573169631, 5742766857101377060, 16307193003725137913, 6047378272495019699, 2878]

noncomputable def lowT144 : BT :=
  packedTree lowDict lowRaw 10 5 26 [3927117550044838694, 12103933838722052458, 18359389243998400197, 11527850132222943207, 18424905876552587950, 18097335118221388041, 12856359115573350303, 1639283870877673983, 17049201710245257211, 14533320505385797247, 18097331901693011966, 12856741745619834527, 50077389319633479]

noncomputable def lowT145 : BT := BT.fork lowT143 [6, lowDict 170, lowDict 254, lowDict 505, lowDict 622, lowDict 665, lowDict 753] lowT144

noncomputable def lowT146 : BT := BT.fork lowT142 [6, lowDict 170, lowDict 254, lowDict 458, lowDict 505, lowDict 665, lowDict 753, lowDict 774] lowT145

noncomputable def lowT147 : BT := BT.fork lowT139 [6, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 753, lowDict 792] lowT146

noncomputable def lowT148 : BT :=
  packedTree lowDict lowRaw 10 5 25 [4523000075675499302, 12244941786819834475, 14964259961770188489, 7696565362371718298, 1419033141463167921, 17077308585043538539, 14982520534921324211, 18359397681361742790, 12969002106397046892, 4589849712398211846, 18097369499434594683, 12784517446721277619, 2927]

noncomputable def lowT149 : BT :=
  packedTree lowDict lowRaw 10 5 26 [4707093504216464678, 7852810623553319527, 2777862349145183928, 17625174641759966205, 5306706473133886813, 11120327258124113199, 11904601314128914660, 4358144300326784841, 7587944099090592858, 10619223255341829074, 11097701100579142950, 11905198898698648052, 6019409612873379657, 2]

noncomputable def lowT150 : BT := BT.fork lowT148 [6, lowDict 170, lowDict 254, lowDict 505, lowDict 665, lowDict 750, lowDict 753] lowT149

noncomputable def lowT151 : BT :=
  packedTree lowDict lowRaw 10 5 26 [4779432575700892966, 16487477734806639210, 2779702930863625876, 7611738630238737661, 11990059168592121810, 13426343858826181926, 16519002970316067434, 6049630707871721139, 4559242721030728730, 10735779692347869605, 5715749823319415566, 18241431040390965241, 5938363117478811284, 3021135]

noncomputable def lowT152 : BT :=
  packedTree lowDict lowRaw 10 5 26 [10434550727580679718, 12464080933866168680, 9193237887563677257, 3691793241047230618, 4016690287748286866, 8926812382557673775, 18313475630110974531, 16242391828770930745, 4898757941234066623, 8256504983206135202, 11071066959646834198, 12314318997740408808, 2617926356127014793, 2]

noncomputable def lowT153 : BT := BT.fork lowT151 [6, lowDict 170, lowDict 505, lowDict 595, lowDict 639, lowDict 665, lowDict 753] lowT152

noncomputable def lowT154 : BT := BT.fork lowT150 [6, lowDict 170, lowDict 379, lowDict 505, lowDict 572, lowDict 665, lowDict 753] lowT153

noncomputable def lowT155 : BT :=
  packedTree lowDict lowRaw 10 5 26 [10512237821157375526, 1625669320555094632, 7559461455418762889, 5730164527461460113, 8880577885594683802, 14114958797310564900, 2278691258363126167, 1871344960003778185, 7511970542721235098, 9629338753267426273, 4478446522103079407, 16314749404799729545, 46269989932079251]

noncomputable def lowT156 : BT :=
  packedTree lowDict lowRaw 10 4 13 [9666124044604882470, 11695718128470450795, 2663979026996930219, 16758987589882804378, 9889384444845853104, 10656198613756582655, 215376764449128]

noncomputable def lowT157 : BT :=
  packedTree lowDict lowRaw 10 4 13 [3901498926733800486, 16306841155850183274, 2661797252329776788, 14683402712484309326, 14249591280970483137, 252137547575443919]

noncomputable def lowT158 : BT := BT.fork lowT156 [6, lowDict 254, lowDict 379, lowDict 548, lowDict 595, lowDict 665, lowDict 753] lowT157

noncomputable def lowT159 : BT := BT.fork lowT155 [6, lowDict 254, lowDict 379, lowDict 505, lowDict 548, lowDict 665, lowDict 686, lowDict 753] lowT158

noncomputable def lowT160 : BT :=
  packedTree lowDict lowRaw 10 4 13 [4257896149460844311, 1663516111921944337, 2683889307652397822, 9157822997990555415, 10482843360630562]

noncomputable def lowT161 : BT :=
  packedTree lowDict lowRaw 10 4 13 [13481307777327693591, 1673015892964742963, 6501816039932116927, 4546195528560901911, 26739123985258330]

noncomputable def lowT162 : BT := BT.fork lowT160 [7, lowDict 170, lowDict 206, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 753] lowT161

noncomputable def lowT163 : BT :=
  packedTree lowDict lowRaw 10 4 13 [4546241433176112919, 1692296930027050875, 12645852156916110591, 13769655251473170199, 50664498175874987]

noncomputable def lowT164 : BT :=
  packedTree lowDict lowRaw 10 4 13 [9158001393762942743, 17277479427294300092, 14259873364762936816, 3242246333369018366, 36840767426]

noncomputable def lowT165 : BT := BT.fork lowT163 [7, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 753] lowT164

noncomputable def lowT166 : BT := BT.fork lowT162 [7, lowDict 170, lowDict 254, lowDict 379, lowDict 482, lowDict 505, lowDict 665, lowDict 753] lowT165

noncomputable def lowT167 : BT := BT.fork lowT159 [7, lowDict 68, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 753] lowT166

noncomputable def lowT168 : BT := BT.fork lowT154 [6, lowDict 254, lowDict 349, lowDict 379, lowDict 505, lowDict 548, lowDict 665, lowDict 753] lowT167

noncomputable def lowT169 : BT := BT.fork lowT147 [6, lowDict 170, lowDict 254, lowDict 505, lowDict 665, lowDict 665, lowDict 719, lowDict 753] lowT168

noncomputable def lowT170 : BT := BT.fork lowT132 [6, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 509, lowDict 665, lowDict 753] lowT169

noncomputable def lowT171 : BT := BT.fork lowT101 [6, lowDict 107, lowDict 170, lowDict 254, lowDict 379, lowDict 505, lowDict 665, lowDict 753] lowT170

noncomputable def lowT172 : BT := BT.fork lowT62 [5, lowDict 170, lowDict 254, lowDict 583, lowDict 665, lowDict 753] lowT171

noncomputable def lowTree : BT := lowT172

noncomputable def lowEntry (x : List ℕ) : Bool :=
  stepOK lowMask lowTarget lowDist lowNeg [] lowTree x []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT0OK : nodesOK lowEntry lowT0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT1OK : nodesOK lowEntry lowT1 = true := by
  decide +kernel

theorem lowT2OK : nodesOK lowEntry lowT2 = true := nodesFork lowT0OK lowT1OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT3OK : nodesOK lowEntry lowT3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT4OK : nodesOK lowEntry lowT4 = true := by
  decide +kernel

theorem lowT5OK : nodesOK lowEntry lowT5 = true := nodesFork lowT3OK lowT4OK

theorem lowT6OK : nodesOK lowEntry lowT6 = true := nodesFork lowT2OK lowT5OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT7OK : nodesOK lowEntry lowT7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT8OK : nodesOK lowEntry lowT8 = true := by
  decide +kernel

theorem lowT9OK : nodesOK lowEntry lowT9 = true := nodesFork lowT7OK lowT8OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT10OK : nodesOK lowEntry lowT10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT11OK : nodesOK lowEntry lowT11 = true := by
  decide +kernel

theorem lowT12OK : nodesOK lowEntry lowT12 = true := nodesFork lowT10OK lowT11OK

theorem lowT13OK : nodesOK lowEntry lowT13 = true := nodesFork lowT9OK lowT12OK

theorem lowT14OK : nodesOK lowEntry lowT14 = true := nodesFork lowT6OK lowT13OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT15OK : nodesOK lowEntry lowT15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT16OK : nodesOK lowEntry lowT16 = true := by
  decide +kernel

theorem lowT17OK : nodesOK lowEntry lowT17 = true := nodesFork lowT15OK lowT16OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT18OK : nodesOK lowEntry lowT18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT19OK : nodesOK lowEntry lowT19 = true := by
  decide +kernel

theorem lowT20OK : nodesOK lowEntry lowT20 = true := nodesFork lowT18OK lowT19OK

theorem lowT21OK : nodesOK lowEntry lowT21 = true := nodesFork lowT17OK lowT20OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT22OK : nodesOK lowEntry lowT22 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT23OK : nodesOK lowEntry lowT23 = true := by
  decide +kernel

theorem lowT24OK : nodesOK lowEntry lowT24 = true := nodesFork lowT22OK lowT23OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT25OK : nodesOK lowEntry lowT25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT26OK : nodesOK lowEntry lowT26 = true := by
  decide +kernel

theorem lowT27OK : nodesOK lowEntry lowT27 = true := nodesFork lowT25OK lowT26OK

theorem lowT28OK : nodesOK lowEntry lowT28 = true := nodesFork lowT24OK lowT27OK

theorem lowT29OK : nodesOK lowEntry lowT29 = true := nodesFork lowT21OK lowT28OK

theorem lowT30OK : nodesOK lowEntry lowT30 = true := nodesFork lowT14OK lowT29OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT31OK : nodesOK lowEntry lowT31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT32OK : nodesOK lowEntry lowT32 = true := by
  decide +kernel

theorem lowT33OK : nodesOK lowEntry lowT33 = true := nodesFork lowT31OK lowT32OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT34OK : nodesOK lowEntry lowT34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT35OK : nodesOK lowEntry lowT35 = true := by
  decide +kernel

theorem lowT36OK : nodesOK lowEntry lowT36 = true := nodesFork lowT34OK lowT35OK

theorem lowT37OK : nodesOK lowEntry lowT37 = true := nodesFork lowT33OK lowT36OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT38OK : nodesOK lowEntry lowT38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT39OK : nodesOK lowEntry lowT39 = true := by
  decide +kernel

theorem lowT40OK : nodesOK lowEntry lowT40 = true := nodesFork lowT38OK lowT39OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT41OK : nodesOK lowEntry lowT41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT42OK : nodesOK lowEntry lowT42 = true := by
  decide +kernel

theorem lowT43OK : nodesOK lowEntry lowT43 = true := nodesFork lowT41OK lowT42OK

theorem lowT44OK : nodesOK lowEntry lowT44 = true := nodesFork lowT40OK lowT43OK

theorem lowT45OK : nodesOK lowEntry lowT45 = true := nodesFork lowT37OK lowT44OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT46OK : nodesOK lowEntry lowT46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT47OK : nodesOK lowEntry lowT47 = true := by
  decide +kernel

theorem lowT48OK : nodesOK lowEntry lowT48 = true := nodesFork lowT46OK lowT47OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT49OK : nodesOK lowEntry lowT49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT50OK : nodesOK lowEntry lowT50 = true := by
  decide +kernel

theorem lowT51OK : nodesOK lowEntry lowT51 = true := nodesFork lowT49OK lowT50OK

theorem lowT52OK : nodesOK lowEntry lowT52 = true := nodesFork lowT48OK lowT51OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT53OK : nodesOK lowEntry lowT53 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT54OK : nodesOK lowEntry lowT54 = true := by
  decide +kernel

theorem lowT55OK : nodesOK lowEntry lowT55 = true := nodesFork lowT53OK lowT54OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT56OK : nodesOK lowEntry lowT56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT57OK : nodesOK lowEntry lowT57 = true := by
  decide +kernel

theorem lowT58OK : nodesOK lowEntry lowT58 = true := nodesFork lowT56OK lowT57OK

theorem lowT59OK : nodesOK lowEntry lowT59 = true := nodesFork lowT55OK lowT58OK

theorem lowT60OK : nodesOK lowEntry lowT60 = true := nodesFork lowT52OK lowT59OK

theorem lowT61OK : nodesOK lowEntry lowT61 = true := nodesFork lowT45OK lowT60OK

theorem lowT62OK : nodesOK lowEntry lowT62 = true := nodesFork lowT30OK lowT61OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT63OK : nodesOK lowEntry lowT63 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT64OK : nodesOK lowEntry lowT64 = true := by
  decide +kernel

theorem lowT65OK : nodesOK lowEntry lowT65 = true := nodesFork lowT63OK lowT64OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT66OK : nodesOK lowEntry lowT66 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT67OK : nodesOK lowEntry lowT67 = true := by
  decide +kernel

theorem lowT68OK : nodesOK lowEntry lowT68 = true := nodesFork lowT66OK lowT67OK

theorem lowT69OK : nodesOK lowEntry lowT69 = true := nodesFork lowT65OK lowT68OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT70OK : nodesOK lowEntry lowT70 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT71OK : nodesOK lowEntry lowT71 = true := by
  decide +kernel

theorem lowT72OK : nodesOK lowEntry lowT72 = true := nodesFork lowT70OK lowT71OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT73OK : nodesOK lowEntry lowT73 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT74OK : nodesOK lowEntry lowT74 = true := by
  decide +kernel

theorem lowT75OK : nodesOK lowEntry lowT75 = true := nodesFork lowT73OK lowT74OK

theorem lowT76OK : nodesOK lowEntry lowT76 = true := nodesFork lowT72OK lowT75OK

theorem lowT77OK : nodesOK lowEntry lowT77 = true := nodesFork lowT69OK lowT76OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT78OK : nodesOK lowEntry lowT78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT79OK : nodesOK lowEntry lowT79 = true := by
  decide +kernel

theorem lowT80OK : nodesOK lowEntry lowT80 = true := nodesFork lowT78OK lowT79OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT81OK : nodesOK lowEntry lowT81 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT82OK : nodesOK lowEntry lowT82 = true := by
  decide +kernel

theorem lowT83OK : nodesOK lowEntry lowT83 = true := nodesFork lowT81OK lowT82OK

theorem lowT84OK : nodesOK lowEntry lowT84 = true := nodesFork lowT80OK lowT83OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT85OK : nodesOK lowEntry lowT85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT86OK : nodesOK lowEntry lowT86 = true := by
  decide +kernel

theorem lowT87OK : nodesOK lowEntry lowT87 = true := nodesFork lowT85OK lowT86OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT88OK : nodesOK lowEntry lowT88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT89OK : nodesOK lowEntry lowT89 = true := by
  decide +kernel

theorem lowT90OK : nodesOK lowEntry lowT90 = true := nodesFork lowT88OK lowT89OK

theorem lowT91OK : nodesOK lowEntry lowT91 = true := nodesFork lowT87OK lowT90OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT92OK : nodesOK lowEntry lowT92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT93OK : nodesOK lowEntry lowT93 = true := by
  decide +kernel

theorem lowT94OK : nodesOK lowEntry lowT94 = true := nodesFork lowT92OK lowT93OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT95OK : nodesOK lowEntry lowT95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT96OK : nodesOK lowEntry lowT96 = true := by
  decide +kernel

theorem lowT97OK : nodesOK lowEntry lowT97 = true := nodesFork lowT95OK lowT96OK

theorem lowT98OK : nodesOK lowEntry lowT98 = true := nodesFork lowT94OK lowT97OK

theorem lowT99OK : nodesOK lowEntry lowT99 = true := nodesFork lowT91OK lowT98OK

theorem lowT100OK : nodesOK lowEntry lowT100 = true := nodesFork lowT84OK lowT99OK

theorem lowT101OK : nodesOK lowEntry lowT101 = true := nodesFork lowT77OK lowT100OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT102OK : nodesOK lowEntry lowT102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT103OK : nodesOK lowEntry lowT103 = true := by
  decide +kernel

theorem lowT104OK : nodesOK lowEntry lowT104 = true := nodesFork lowT102OK lowT103OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT105OK : nodesOK lowEntry lowT105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT106OK : nodesOK lowEntry lowT106 = true := by
  decide +kernel

theorem lowT107OK : nodesOK lowEntry lowT107 = true := nodesFork lowT105OK lowT106OK

theorem lowT108OK : nodesOK lowEntry lowT108 = true := nodesFork lowT104OK lowT107OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT109OK : nodesOK lowEntry lowT109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT110OK : nodesOK lowEntry lowT110 = true := by
  decide +kernel

theorem lowT111OK : nodesOK lowEntry lowT111 = true := nodesFork lowT109OK lowT110OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT112OK : nodesOK lowEntry lowT112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT113OK : nodesOK lowEntry lowT113 = true := by
  decide +kernel

theorem lowT114OK : nodesOK lowEntry lowT114 = true := nodesFork lowT112OK lowT113OK

theorem lowT115OK : nodesOK lowEntry lowT115 = true := nodesFork lowT111OK lowT114OK

theorem lowT116OK : nodesOK lowEntry lowT116 = true := nodesFork lowT108OK lowT115OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT117OK : nodesOK lowEntry lowT117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT118OK : nodesOK lowEntry lowT118 = true := by
  decide +kernel

theorem lowT119OK : nodesOK lowEntry lowT119 = true := nodesFork lowT117OK lowT118OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT120OK : nodesOK lowEntry lowT120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT121OK : nodesOK lowEntry lowT121 = true := by
  decide +kernel

theorem lowT122OK : nodesOK lowEntry lowT122 = true := nodesFork lowT120OK lowT121OK

theorem lowT123OK : nodesOK lowEntry lowT123 = true := nodesFork lowT119OK lowT122OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT124OK : nodesOK lowEntry lowT124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT125OK : nodesOK lowEntry lowT125 = true := by
  decide +kernel

theorem lowT126OK : nodesOK lowEntry lowT126 = true := nodesFork lowT124OK lowT125OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT127OK : nodesOK lowEntry lowT127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT128OK : nodesOK lowEntry lowT128 = true := by
  decide +kernel

theorem lowT129OK : nodesOK lowEntry lowT129 = true := nodesFork lowT127OK lowT128OK

theorem lowT130OK : nodesOK lowEntry lowT130 = true := nodesFork lowT126OK lowT129OK

theorem lowT131OK : nodesOK lowEntry lowT131 = true := nodesFork lowT123OK lowT130OK

theorem lowT132OK : nodesOK lowEntry lowT132 = true := nodesFork lowT116OK lowT131OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT133OK : nodesOK lowEntry lowT133 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT134OK : nodesOK lowEntry lowT134 = true := by
  decide +kernel

theorem lowT135OK : nodesOK lowEntry lowT135 = true := nodesFork lowT133OK lowT134OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT136OK : nodesOK lowEntry lowT136 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT137OK : nodesOK lowEntry lowT137 = true := by
  decide +kernel

theorem lowT138OK : nodesOK lowEntry lowT138 = true := nodesFork lowT136OK lowT137OK

theorem lowT139OK : nodesOK lowEntry lowT139 = true := nodesFork lowT135OK lowT138OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT140OK : nodesOK lowEntry lowT140 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT141OK : nodesOK lowEntry lowT141 = true := by
  decide +kernel

theorem lowT142OK : nodesOK lowEntry lowT142 = true := nodesFork lowT140OK lowT141OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT143OK : nodesOK lowEntry lowT143 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT144OK : nodesOK lowEntry lowT144 = true := by
  decide +kernel

theorem lowT145OK : nodesOK lowEntry lowT145 = true := nodesFork lowT143OK lowT144OK

theorem lowT146OK : nodesOK lowEntry lowT146 = true := nodesFork lowT142OK lowT145OK

theorem lowT147OK : nodesOK lowEntry lowT147 = true := nodesFork lowT139OK lowT146OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT148OK : nodesOK lowEntry lowT148 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT149OK : nodesOK lowEntry lowT149 = true := by
  decide +kernel

theorem lowT150OK : nodesOK lowEntry lowT150 = true := nodesFork lowT148OK lowT149OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT151OK : nodesOK lowEntry lowT151 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT152OK : nodesOK lowEntry lowT152 = true := by
  decide +kernel

theorem lowT153OK : nodesOK lowEntry lowT153 = true := nodesFork lowT151OK lowT152OK

theorem lowT154OK : nodesOK lowEntry lowT154 = true := nodesFork lowT150OK lowT153OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT155OK : nodesOK lowEntry lowT155 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT156OK : nodesOK lowEntry lowT156 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT157OK : nodesOK lowEntry lowT157 = true := by
  decide +kernel

theorem lowT158OK : nodesOK lowEntry lowT158 = true := nodesFork lowT156OK lowT157OK

theorem lowT159OK : nodesOK lowEntry lowT159 = true := nodesFork lowT155OK lowT158OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT160OK : nodesOK lowEntry lowT160 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT161OK : nodesOK lowEntry lowT161 = true := by
  decide +kernel

theorem lowT162OK : nodesOK lowEntry lowT162 = true := nodesFork lowT160OK lowT161OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT163OK : nodesOK lowEntry lowT163 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowT164OK : nodesOK lowEntry lowT164 = true := by
  decide +kernel

theorem lowT165OK : nodesOK lowEntry lowT165 = true := nodesFork lowT163OK lowT164OK

theorem lowT166OK : nodesOK lowEntry lowT166 = true := nodesFork lowT162OK lowT165OK

theorem lowT167OK : nodesOK lowEntry lowT167 = true := nodesFork lowT159OK lowT166OK

theorem lowT168OK : nodesOK lowEntry lowT168 = true := nodesFork lowT154OK lowT167OK

theorem lowT169OK : nodesOK lowEntry lowT169 = true := nodesFork lowT147OK lowT168OK

theorem lowT170OK : nodesOK lowEntry lowT170 = true := nodesFork lowT132OK lowT169OK

theorem lowT171OK : nodesOK lowEntry lowT171 = true := nodesFork lowT101OK lowT170OK

theorem lowT172OK : nodesOK lowEntry lowT172 = true := nodesFork lowT62OK lowT171OK

theorem lowTreeOK : nodesOK lowEntry lowTree = true := lowT172OK

theorem lowClosed : ∀ x, lowTree.mem x = true → lowEntry x = true := by
  intro x hx
  exact nodesGood lowTree lowTreeOK hx

def cofactorD (x : Fin 6 → Bool) : Bool :=
  (18441958762828591104 : ℕ).testBit (tableIndex x)

def cofactorE (x : Fin 6 → Bool) : Bool :=
  (18441958762878861312 : ℕ).testBit (tableIndex x)

set_option maxRecDepth 8192 in
theorem cofactorD_eq : ∀ x : Fin 6 → Bool,
    cofactorD x = target (@Fin.insertNth 6 (fun _ => Bool) (3 : Fin 7) false x) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem cofactorE_eq : ∀ x : Fin 6 → Bool,
    cofactorE x = target (@Fin.insertNth 6 (fun _ => Bool) (4 : Fin 7) false x) := by
  decide +kernel

theorem low_certificate : ∀ x, lowTree.mem x = true →
    ∃ h, stepOK lowMask lowTarget lowDist lowNeg [] lowTree x h = true := by
  intro x hx
  exact ⟨[], lowClosed x hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lowD : ∀ s, HasCircuitSize 6 cofactorD s → 9 ≤ s :=
  lb_cert cofactorD lowRows lowMask lowTarget lowInputs lowDist lowNeg [] lowTree 8 9 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨pt 6 18, pt 6 0, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) low_certificate (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lowE : ∀ s, HasCircuitSize 6 cofactorE s → 9 ≤ s :=
  lb_cert cofactorE lowRows lowMask lowTarget lowInputs lowDist lowNeg [] lowTree 8 9 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨pt 6 18, pt 6 0, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) low_certificate (by decide +kernel)

def topRows : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

def topMask : ℕ := (limbWord 18446744073709551615 18446744073709551615)

def topTarget : ℕ := (limbWord 18445899429483380736 18446744000695107528)

def topInputs : List ℕ := [(limbWord 12297829382473034408 (limbWord 12297829382473034410 2)), (limbWord 3689348814741910320 (limbWord 3689348814741910323 3)), (limbWord 14106333703424951232 (limbWord 14106333703424951235 3)), 1, 2, (limbWord 18446744056529682432 (limbWord 18446744056529682435 3)), (limbWord 0 (limbWord 18446744073709551612 3))]

def topRaw : List ℕ := [1, 2, (limbWord 12297829382473034408 (limbWord 12297829382473034410 2)), (limbWord 3689348814741910320 (limbWord 3689348814741910323 3)), (limbWord 14106333703424951232 (limbWord 14106333703424951235 3)), (limbWord 18446744056529682432 (limbWord 18446744056529682435 3)), (limbWord 0 (limbWord 18446744073709551612 3))]

def topDist : List (ℕ × ℕ) :=
  [(2, (limbWord 13836113860463689728 91268055098)),
  (4, (limbWord 8071347940968300544 68987912244)),
  (32, (limbWord 844442362511308 38)),
  (64, 844571211726792),
  (1, (limbWord 9224075906975793152 109521666092)),
  (8, (limbWord 3964015615601078272 73299656759)),
  (16, (limbWord 14636905203036400 73015558199)),
  (30, (limbWord 845451679235891 4294967411)),
  (3, (limbWord 16141851272036614144 82141249585)),
  (63, (limbWord 844498197282705 1)),
  (62, (limbWord 844936283946787 3)),
  (60, (limbWord 845675018321039 7)),
  (31, (limbWord 844824614403993 4294967317)),
  (28, (limbWord 848011483675855 4294967591)),
  (65, 844680733392868),
  (5, (limbWord 13259468333477494784 75296145462)),
  (33, (limbWord 9224216635983691750 63)),
  (29, (limbWord 846121695444583 4294967487)),
  (6, (limbWord 15853528529732091904 74155294775)),
  (34, (limbWord 4612530713119375347 51)),
  (66, 844662479781874),
  (36, (limbWord 1153766137827151868 54)),
  (68, 844640199639036),
  (96, 252706798),
  (61, (limbWord 845228341722695 7)),
  (27, (limbWord 851928496994718 73014444567)),
  (59, (limbWord 846705810471199 23))]

def topNeg : List (ℕ × ℕ) := [(15, topTarget), (27, topTarget), (37, topTarget), (66, topTarget), (69, topTarget), (49, topTarget), (100, topTarget)]

def topPrim (b : Bool) : ℕ := if b then (limbWord 18446462603027742720 18446462603027742720) else (limbWord 18374966859414961920 18374966859414961920)

def topDeriv (b : Bool) : ℕ := if b then (limbWord 13511009082863856 4785147622129719) else (limbWord 217073501180264448 18764712130359)

def topLimb (i : ℕ) : ℕ :=
  if i < 80 then
    if i < 32 then
      if i < 16 then
        ([0, 8738, 13107, 43690, 65535, 786444, 2228258, 2752554, 3342387, 4128831, 4456516, 7798903, 11141290, 13369548, 16711935, 16843009] : List ℕ).getD (i &&& 15) 0
      else
        ([33686018, 50529027, 67372036, 84215045, 117901063, 134744072, 168430090, 202116108, 235802126, 252645135, 269488144, 286331153, 320017171, 353703189, 522133279, 538976288] : List ℕ).getD (i &&& 15) 0
    else
      if i < 48 then
        ([572662306, 707406378, 808464432, 842150450, 855651072, 858980352, 858993459, 926365495, 1056980736, 1061109567, 1077952576, 1145324612, 1280068684, 1347440720, 1414812756, 1431655765] : List ℕ).getD (i &&& 15) 0
      else
        if i < 64 then
          ([1465341783, 1600085855, 1886417008, 1996519168, 2004318071, 2139062143, 2155905152, 2290649224, 2324335242, 2358021260, 2408550287, 2694881440, 2728567458, 2829625512, 2852170240, 2860558976] : List ℕ).getD (i &&& 15) 0
        else
          ([2861083272, 2863267840, 2863302792, 2863311530, 2880154539, 2930683566, 2947526575, 2964369584, 3014898611, 3132799674, 3149642683, 3217014719, 3233857728, 3301229764, 3368601800, 3422604288] : List ℕ).getD (i &&& 15) 0
  else
    if i < 128 then
      if i < 96 then
        ([3431517320, 3435187392, 3435921408, 3435973836, 3452816845, 3469659854, 3486502863, 3503345872, 3587560917, 3705461980, 3722304989, 3755991007, 3772834016, 3941264106, 3974950124, 4004179626] : List ℕ).getD (i &&& 15) 0
      else
        if i < 112 then
          ([4006407884, 4008373994, 4008618666, 4008636142, 4025479151, 4026593280, 4034982016, 4039176384, 4042260480, 4042309824, 4042322160, 4059165169, 4076008178, 4092851187, 4109694196, 4126537205] : List ℕ).getD (i &&& 15) 0
        else
          ([4160223223, 4177066232, 4205509290, 4209703658, 4210731690, 4210748138, 4210752250, 4227595259, 4241292492, 4244425932, 4244438268, 4261281277, 4278124286, 4278255360, 4278779656, 4279041804] : List ℕ).getD (i &&& 15) 0
    else
      if i < 144 then
        ([4279238415, 4281597747, 4282449728, 4282711876, 4283826005, 4286644096, 4287168392, 4288741280, 4289396650, 4290838464, 4291362760, 4291624704, 4291624908, 4293591018, 4293853166, 4293984000] : List ℕ).getD (i &&& 15) 0
      else
        if i < 160 then
          ([4293984192, 4293984240, 4294508536, 4294770684, 4294901760, 4294902531, 4294903045, 4294903816, 4294904330, 4294904844, 4294905615, 4294919236, 4294934656, 4294936712, 4294942880, 4294945450] : List ℕ).getD (i &&& 15) 0
        else
          ([4294946735, 4294951104, 4294953160, 4294954188, 4294961898, 4294962926, 4294963440, 4294966524, 4294967040, 4294967176, 4294967232, 4294967244, 4294967295] : List ℕ).getD (i &&& 15) 0

def topSlots (i : ℕ) : ℕ :=
  if i < 656 then
    if i < 320 then
      if i < 160 then
        if i < 80 then
          if i < 32 then
            if i < 16 then
              ([0, 0, 0, 25, 38, 47, 67, 83, 106, 172, 4369, 4883, 5654, 5911, 6400, 6425] : List ℕ).getD (i &&& 15) 0
            else
              ([6572, 6939, 8224, 8738, 9728, 9766, 9900, 10537, 11051, 11565, 12032, 12079, 12204, 12593, 13364, 14135] : List ℕ).getD (i &&& 15) 0
          else
            if i < 48 then
              ([15163, 17152, 17219, 19532, 21248, 21331, 25443, 27136, 27242, 30326, 31354, 44032, 44099, 44115, 44138, 44204] : List ℕ).getD (i &&& 15) 0
            else
              if i < 64 then
                ([851981, 1114129, 1245203, 1441814, 1507351, 1638400, 1638425, 1638572, 1644825, 1682604, 1769499, 2097184, 2228258, 2490368, 2490406, 2490540] : List ℕ).getD (i &&& 15) 0
              else
                ([2500134, 2534572, 2687017, 2818091, 2949165, 2976362, 3080192, 3080239, 3080364, 3092271, 3124396, 3211313, 3407924, 3604535, 3866683, 4390912] : List ℕ).getD (i &&& 15) 0
        else
          if i < 112 then
            if i < 96 then
              ([4390979, 4408131, 4980812, 5439488, 5439571, 5460819, 6488163, 6946816, 6946922, 6955626, 6974058, 7733366, 7995514, 11272192, 11272259, 11272275] : List ℕ).getD (i &&& 15) 0
            else
              ([11272298, 11272364, 11278764, 11282092, 11284396, 11316396, 16974083, 33817092, 84215045, 101058054, 101451276, 117901063, 135137294, 151587081, 168430090, 185273099] : List ℕ).getD (i &&& 15) 0
          else
            if i < 128 then
              ([252645135, 269488144, 285217024, 286326784, 286331153, 286333209, 286336550, 286370988, 286855449, 287707430, 296489388, 303174162, 318771968, 320012288, 320017171, 320018713] : List ℕ).getD (i &&& 15) 0
            else
              if i < 144 then
                ([320024367, 320056492, 320410393, 321852207, 330044332, 336860180, 353703189, 369104384, 370540544, 370546198, 370557763, 373495363, 385881856, 387383296, 387389207, 387404627] : List ℕ).getD (i &&& 15) 0
              else
                ([391321427, 404232216, 419430400, 419436800, 419474432, 420878614, 420944151, 421068800, 421074454, 421074711, 421075200, 421075225, 421075372, 421079337, 421081393, 421113004] : List ℕ).getD (i &&& 15) 0
      else
        if i < 240 then
          if i < 192 then
            if i < 176 then
              ([422123817, 422648113, 430702592, 430709164, 430746796, 437918234, 452991744, 454754304, 454761243, 454764070, 454766383, 454798508, 455482150, 456071983, 464264108, 471604252] : List ℕ).getD (i &&& 15) 0
            else
              ([488447261, 505290270, 522133279, 536879104, 538968064, 538976288, 538985283, 539041825, 541261824, 541270083, 541279043, 555810816, 555819297, 555828035, 558047555, 570434048] : List ℕ).getD (i &&& 15) 0
          else
            if i < 208 then
              ([572653568, 572662306, 572680810, 577380970, 577399402, 589505315, 612181117, 630465940, 637534208, 637543936, 637578240, 639641120, 639772194, 640024576, 640032800, 640033314] : List ℕ).getD (i &&& 15) 0
            else
              if i < 224 then
                ([640034304, 640034342, 640034476, 640035113, 640037940, 640068780, 640230953, 640951860, 648806400, 648816300, 648850604, 656877351, 673720360, 687876352, 687909888, 690552832] : List ℕ).getD (i &&& 15) 0
              else
                ([690563369, 690597036, 699138048, 699148716, 707406378, 721431296, 724238336, 724249387, 724259667, 726870867, 726881107, 741092396, 754986240, 757923840, 757935405, 757951082] : List ℕ).getD (i &&& 15) 0
        else
          if i < 272 then
            if i < 256 then
              ([761933162, 761948778, 774778414, 788529152, 788541184, 788573184, 791359275, 791490349, 791609344, 791620395, 791620909, 791621376, 791621423, 791621548, 791621937, 791622708] : List ℕ).getD (i &&& 15) 0
            else
              ([791653548, 791752497, 791949108, 799801344, 799813548, 799845548, 808464432, 822096128, 825294848, 825307441, 825339052, 833368492, 842150450, 842164842, 845820522, 858993459] : List ℕ).getD (i &&& 15) 0
          else
            if i < 288 then
              ([872428544, 872459264, 875823104, 875836468, 875867308, 883687424, 883700908, 892679477, 905983488, 909508608, 909522486, 922746880, 922760960, 926299958, 926351360, 926365238] : List ℕ).getD (i &&& 15) 0
            else
              if i < 304 then
                ([926365440, 926365495, 926368579, 926372691, 926395564, 927151939, 928200531, 934033324, 943208504, 960051513, 976894522, 989855744, 989870848, 993409846, 993722368, 993736246] : List ℕ).getD (i &&& 15) 0
              else
                ([993737472, 993737531, 993739587, 993749610, 993766572, 994261827, 996817770, 996829802, 1001143212, 1010580540, 1011039299, 1023425792, 1027030327, 1027292475, 1027407872, 1027422007] : List ℕ).getD (i &&& 15) 0
    else
      if i < 480 then
        if i < 400 then
          if i < 352 then
            if i < 336 then
              ([1027423035, 1027423549, 1061109567, 1077821502, 1077952576, 1111573057, 1124073472, 1124087552, 1124088576, 1124090624, 1124090691, 1124117504, 1124117676, 1125466901, 1125515264, 1125520918] : List ℕ).getD (i &&& 15) 0
            else
              ([1125532416, 1125532438, 1125532483, 1126187808, 1126253345, 1127629622, 1127677952, 1127692087, 1127693110, 1127693623, 1127695104, 1127695158, 1127695159, 1127695171, 1127722067, 1127722156] : List ℕ).getD (i &&& 15) 0
          else
            if i < 368 then
              ([1127760696, 1127940096, 1127955259, 1127957248, 1127957307, 1128071168, 1128085303, 1128086331, 1128086845, 1128088320, 1128088375, 1128088379, 1128088381, 1128284992, 1128464384, 1128464406] : List ℕ).getD (i &&& 15) 0
            else
              if i < 384 then
                ([1128464416, 1128464439, 1128464443, 1128464451, 1128464556, 1128468496, 1128469781, 1128470016, 1128470038, 1128470083, 1128470809, 1128472351, 1128472576, 1128472608, 1128472643, 1128472865] : List ℕ).getD (i &&& 15) 0
              else
                ([1128474150, 1128476463, 1128478208, 1128478262, 1128478464, 1128478518, 1128478519, 1128478531, 1128478776, 1128479488, 1128479542, 1128479547, 1128479555, 1128479804, 1128480000, 1128480055] : List ℕ).getD (i &&& 15) 0
        else
          if i < 432 then
            if i < 416 then
              ([1128480059, 1128480061, 1128480575, 1128480830, 1128480832, 1128481345, 1128481536, 1128481558, 1128481568, 1128481590, 1128481591, 1128481595, 1128481597, 1128481603, 1128481606, 1128481610] : List ℕ).getD (i &&& 15) 0
            else
              ([1128481635, 1128481654, 1128481708, 1128481860, 1128482117, 1128482371, 1128482374, 1128482476, 1128483145, 1128483395, 1128483402, 1128483500, 1128483659, 1128485715, 1128488285, 1128489795] : List ℕ).getD (i &&& 15) 0
          else
            if i < 448 then
              ([1128489827, 1128491626, 1128494659, 1128494710, 1128496252, 1128508416, 1128508483, 1128508515, 1128508534, 1128508588, 1128547140, 1128678214, 1128874825, 1128923136, 1128923174, 1128940355] : List ℕ).getD (i &&& 15) 0
            else
              if i < 464 then
                ([1128940362, 1128940460, 1128942154, 1128967340, 1130185565, 1130578787, 1131806720, 1131806826, 1131823939, 1131823990, 1131833962, 1131837046, 1135345664, 1135345836, 1135362883, 1135362988] : List ℕ).getD (i &&& 15) 0
              else
                ([1135389868, 1145324612, 1162036547, 1162167621, 1174423040, 1174449152, 1176061465, 1178814019, 1178992640, 1178999065, 1179009859, 1179010630, 1179036844, 1185677312, 1185695404, 1195853639] : List ℕ).getD (i &&& 15) 0
      else
        if i < 560 then
          if i < 512 then
            if i < 496 then
              ([1198147434, 1212696648, 1229539657, 1241532928, 1244023334, 1245923907, 1246363648, 1246373414, 1246380867, 1246382666, 1246407852, 1252786176, 1252805292, 1263225675, 1275068416, 1275087872] : List ℕ).getD (i &&& 15) 0
            else
              ([1278626870, 1280049152, 1280063030, 1280068608, 1280068684, 1280070483, 1280076394, 1280093356, 1280527443, 1282034794, 1282042474, 1286360236, 1296911693, 1308642816, 1312247351, 1313623628] : List ℕ).getD (i &&& 15) 0
          else
            if i < 528 then
              ([1313734656, 1313748791, 1313754188, 1313754702, 1347440720, 1364283729, 1392508928, 1392523008, 1392528384, 1392530176, 1392530259, 1392552960, 1392553132, 1394037527, 1395348267, 1396069174] : List ℕ).getD (i &&& 15) 0
            else
              if i < 544 then
                ([1396113408, 1396127543, 1396134656, 1396134711, 1397489664, 1397509196, 1397510912, 1397510988, 1397641984, 1397642039, 1397642060, 1397642062, 1397707599, 1397904210, 1397948416, 1397948499] : List ℕ).getD (i &&& 15) 0
              else
                ([1397954327, 1397959467, 1397962294, 1397962496, 1397962551, 1397967872, 1397967948, 1397968462, 1397969664, 1397969687, 1397969707, 1397969718, 1397969719, 1397969740, 1397969742, 1397969743] : List ℕ).getD (i &&& 15) 0
        else
          if i < 608 then
            if i < 576 then
              ([1397969746, 1397969747, 1397969750, 1397969754, 1397969763, 1397969786, 1397969836, 1397970518, 1397971546, 1397973859, 1397979770, 1397992531, 1397992620, 1398035284, 1398166358, 1398428506] : List ℕ).getD (i &&& 15) 0
            else
              if i < 592 then
                ([1399018339, 1400525690, 1403781120, 1403781292, 1403802451, 1403802540, 1403825324, 1414812756, 1431655765, 1442862592, 1444501017, 1448302163, 1448476672, 1448483097, 1448498003, 1448498774] : List ℕ).getD (i &&& 15) 0
              else
                ([1448520876, 1454134956, 1465341783, 1465346666, 1482184792, 1499027801, 1509972480, 1513052719, 1515412051, 1515847680, 1515859759, 1515869011, 1515870810, 1515891884, 1521244844, 1532713819] : List ℕ).getD (i &&& 15) 0
          else
            if i < 624 then
              ([1543527424, 1547394107, 1548508236, 1549533184, 1549548347, 1549552716, 1549556828, 1549560426, 1560304896, 1564672000, 1564689219, 1564691456, 1564695875, 1565285708, 1565416782, 1566375936] : List ℕ).getD (i &&& 15) 0
            else
              if i < 640 then
                ([1566393155, 1566395468, 1566395982, 1566399580, 1566399744, 1566399811, 1566399820, 1566399837, 1566401379, 1566403178, 1566406262, 1566420140, 1568038262, 1577082368, 1580949051, 1582519123] : List ℕ).getD (i &&& 15) 0
              else
                ([1582521939, 1583218688, 1583233851, 1583240019, 1583242846, 1600085855, 1616928864, 1633771873, 1660944384, 1660961536, 1660965632, 1660969728, 1660988416, 1664574263, 1665335296, 1665352515] : List ℕ).getD (i &&& 15) 0
  else
    if i < 992 then
      if i < 816 then
        if i < 736 then
          if i < 688 then
            if i < 672 then
              ([1665356544, 1665356599, 1665358907, 1665359171, 1665359419, 1665360640, 1665360707, 1665360739, 1665379395, 1665379500, 1666383872, 1666401024, 1666405203, 1666409299, 1666999132, 1667039232] : List ℕ).getD (i &&& 15) 0
            else
              ([1667056451, 1667060556, 1667063133, 1667064643, 1667064669, 1667130206, 1667195743, 1667392354, 1667432448, 1667449667, 1667453779, 1667456092, 1667456349, 1667456606, 1667457792, 1667457859] : List ℕ).getD (i &&& 15) 0
          else
            if i < 704 then
              ([1667457875, 1667457891, 1667476652, 1672242092, 1684300900, 1717986918, 1734698853, 1734829927, 1768450408, 1768515688, 1768515945, 1778384896, 1778400000, 1778404352, 1778412032, 1778412138] : List ℕ).getD (i &&& 15) 0
            else
              if i < 720 then
                ([1778428928, 1778429100, 1780640290, 1781361197, 1781361258, 1781951030, 1782251520, 1782266683, 1782278656, 1782278715, 1783365632, 1783385164, 1783392768, 1783392844, 1783392874, 1784441436] : List ℕ).getD (i &&& 15) 0
              else
                ([1785331712, 1785331818, 1785340450, 1785340522, 1785343277, 1785345590, 1785346816, 1785346875, 1785351168, 1785351244, 1785355356, 1785358696, 1785358848, 1785358907, 1785358924, 1785358954] : List ℕ).getD (i &&& 15) 0
        else
          if i < 768 then
            if i < 752 then
              ([1785359020, 1785359725, 1785360239, 1785362038, 1785363050, 1785363066, 1785375850, 1785375916, 1785555562, 1785555565, 1785686639, 1786145386, 1786145398, 1786407546, 1789657088, 1789657260] : List ℕ).getD (i &&& 15) 0
            else
              ([1789684330, 1789684396, 1789701292, 1802201706, 1802201963, 1819044458, 1819044972, 1828744448, 1831234854, 1835690602, 1835691370, 1835859968, 1835869734, 1835887210, 1835887981, 1835904172] : List ℕ).getD (i &&& 15) 0
          else
            if i < 784 then
              ([1839988736, 1840016812, 1852468842, 1852730990, 1862299392, 1865379631, 1869245034, 1869246314, 1869545472, 1869557551, 1869572714, 1869573999, 1869589676, 1873571756, 1886417008, 1895854336] : List ℕ).getD (i &&& 15) 0
            else
              if i < 800 then
                ([1899458871, 1902799466, 1902801258, 1903230976, 1903245111, 1903258218, 1903260010, 1903260017, 1920103026, 1936880498, 1936946035, 1970566516, 1979711488, 1979728640, 1979738624, 1979741696] : List ℕ).getD (i &&& 15) 0
              else
                ([1984102400, 1984119619, 1984129536, 1984132675, 1984853582, 1985836637, 1986658304, 1986675456, 1986685546, 1986687338, 1986688618, 1987144298, 1987147377, 1987444736, 1987461955, 1987464782] : List ℕ).getD (i &&& 15) 0
      else
        if i < 896 then
          if i < 848 then
            if i < 832 then
              ([1987468637, 1987471978, 1987473770, 1987473777, 1987474944, 1987475011, 1987475050, 1987475062, 1987488940, 1991014060, 2004314730, 2004318071, 2021161080, 2038004089, 2046820352, 2046841600] : List ℕ).getD (i &&& 15) 0
            else
              ([2046847488, 2046851584, 2050849341, 2052259840, 2052281171, 2052286976, 2052291155, 2053012062, 2053767168, 2053788416, 2053794410, 2053796202, 2053798506, 2054253162, 2054257258, 2054257265] : List ℕ).getD (i &&& 15) 0
          else
            if i < 864 then
              ([2054815744, 2054831421, 2054837075, 2054839902, 2054842986, 2054844785, 2054846976, 2054847059, 2054847082, 2054847098, 2054859948, 2058123948, 2071690107, 2080406528, 2084797507, 2085846099] : List ℕ).getD (i &&& 15) 0
            else
              if i < 880 then
                ([2086894691, 2087348842, 2087352938, 2087353450, 2088135274, 2088139370, 2088139894, 2088402042, 2088501248, 2088518467, 2088522579, 2088526691, 2088528490, 2088531574, 2088532602, 2088533116] : List ℕ).getD (i &&& 15) 0
              else
                ([2105376000, 2105376125, 2105376128, 2105376129, 2105376132, 2105376136, 2105376140, 2105376145, 2105376172, 2105376639, 2105377667, 2105378438, 2105379209, 2105379965, 2105379980, 2105965958] : List ℕ).getD (i &&& 15) 0
        else
          if i < 944 then
            if i < 912 then
              ([2106162569, 2122219134, 2138931069, 2189591170, 2206040957, 2239595901, 2240118141, 2240120197, 2248181248, 2256371069, 2256373373, 2256897669, 2256928768, 2256960893, 2256962949, 2256963072] : List ℕ).getD (i &&& 15) 0
            else
              if i < 928 then
                ([2256963197, 2256963206, 2256964748, 2273148285, 2281736192, 2286127171, 2289925501, 2289927805, 2290515325, 2290517638, 2290518150, 2290614272, 2290631491, 2290646397, 2290648710, 2290649224] : List ℕ).getD (i &&& 15) 0
              else
                ([2290649260, 2290650766, 2298513664, 2306702717, 2306705789, 2307230085, 2307457024, 2307489149, 2307491205, 2307492096, 2307492221, 2307492233, 2307493004, 2323483261, 2324073094, 2324269705] : List ℕ).getD (i &&& 15) 0
          else
            if i < 960 then
              ([2324331901, 2324334214, 2324334985, 2324335242, 2348846080, 2354285651, 2357002240, 2357034365, 2357036669, 2357037437, 2357038080, 2357038205, 2357038220, 2357562501, 2357624189, 2357626502] : List ℕ).getD (i &&& 15) 0
            else
              if i < 976 then
                ([2357628029, 2357628038, 2357820797, 2357823881, 2357824637, 2357824649, 2357890173, 2357890182, 2357890185, 2357890186, 2357955723, 2357985280, 2358006611, 2358021245, 2358021260, 2358021292] : List ℕ).getD (i &&& 15) 0
              else
                ([2370014531, 2374536584, 2374828032, 2374845251, 2374862984, 2374863241, 2374864269, 2382401024, 2386792003, 2390588797, 2390592637, 2391277568, 2391294787, 2391312520, 2391313533, 2391314056] : List ℕ).getD (i &&& 15) 0
    else
      if i < 1152 then
        if i < 1072 then
          if i < 1024 then
            if i < 1008 then
              ([2391575692, 2391641741, 2391707278, 2425327759, 2439680362, 2442226282, 2442236305, 2456457834, 2459069034, 2459079314, 2473235306, 2475780714, 2475791249, 2492754024, 2492765332, 2492765338] : List ℕ).getD (i &&& 15) 0
            else
              ([2492765589, 2492765846, 2492766360, 2492766617, 2492766868, 2492766874, 2492769172, 2543294359, 2559875220, 2576652692, 2610207636, 2626985108, 2627507348, 2643760276, 2643762580, 2644350100] : List ℕ).getD (i &&& 15) 0
          else
            if i < 1040 then
              ([2644352404, 2660537492, 2677314708, 2677317012, 2677904532, 2678035604, 2678038431, 2678038688, 2710869140, 2710872468, 2711709800, 2711721108, 2711724436, 2727649940, 2728563860, 2734727936] : List ℕ).getD (i &&& 15) 0
            else
              if i < 1056 then
                ([2744385536, 2744412520, 2744423572, 2744425876, 2744426900, 2744427412, 2745013396, 2745017236, 2745275540, 2745279380, 2745389907, 2745410467, 2761925791, 2762252191, 2772673859, 2777978004] : List ℕ).getD (i &&& 15) 0
              else
                ([2777981844, 2778660864, 2778678083, 2778701727, 2778702740, 2778703263, 2812701290, 2812716966, 2845092244, 2846463124, 2861869716, 2863305876, 2878647188, 2879946109, 2879952020, 2885681152] : List ℕ).getD (i &&& 15) 0
        else
          if i < 1104 then
            if i < 1088 then
              ([2885687552, 2885690880, 2885693184, 2885695232, 2885696256, 2885698304, 2885700608, 2885702400, 2885706496, 2885708288, 2885711360, 2885712384, 2885716992, 2885725184, 2885725209, 2885725222] : List ℕ).getD (i &&& 15) 0
            else
              ([2885725231, 2885725251, 2885725267, 2885725290, 2885725356, 2886839313, 2886970387, 2887166998, 2887232535, 2887319552, 2887325977, 2887363584, 2887363609, 2887363756, 2887494656, 2887494683] : List ℕ).getD (i &&& 15) 0
          else
            if i < 1120 then
              ([2887822368, 2887953442, 2888171520, 2888181286, 2888215552, 2888215590, 2888215724, 2888412201, 2888543275, 2888674304, 2888674349, 2888761344, 2888773423, 2888805376, 2888805423, 2888805548] : List ℕ).getD (i &&& 15) 0
            else
              if i < 1136 then
                ([2888936497, 2889133108, 2889264128, 2889264182, 2889285632, 2889299767, 2889329664, 2889329719, 2889547776, 2889562939, 2889591808, 2889591867, 2889722941, 2890072064, 2890089283, 2890093367] : List ℕ).getD (i &&& 15) 0
              else
                ([2890097475, 2890099259, 2890102339, 2890116096, 2890116151, 2890116155, 2890116163, 2890116268, 2890312774, 2890574922, 2890661888, 2890681420, 2890705920, 2890705996, 2890836992, 2890837070] : List ℕ).getD (i &&& 15) 0
      else
        if i < 1232 then
          if i < 1184 then
            if i < 1168 then
              ([2891120640, 2891137847, 2891141971, 2891146067, 2891147852, 2891151955, 2891164672, 2891164727, 2891164748, 2891164755, 2891164844, 2891361366, 2891623514, 2891754588, 2891820125, 2891885662] : List ℕ).getD (i &&& 15) 0
            else
              ([2892169216, 2892186435, 2892190547, 2892194659, 2892213248, 2892213315, 2892213331, 2892213347, 2892541032, 2892627968, 2892645179, 2892649292, 2892655210, 2892657002, 2892658282, 2892659306] : List ℕ).getD (i &&& 15) 0
          else
            if i < 1200 then
              ([2892672000, 2892672059, 2892672076, 2892672106, 2892672172, 2892851818, 2892868717, 2892999791, 2893113962, 2893130865, 2893414400, 2893431619, 2893441642, 2893444726, 2893458432, 2893458499] : List ℕ).getD (i &&& 15) 0
            else
              if i < 1216 then
                ([2893458538, 2893458550, 2893676544, 2893697875, 2893703786, 2893707898, 2893720576, 2893720659, 2893720682, 2893720698, 2893851772, 2893917184, 2893917309, 2894507008, 2894507142, 2894703616] : List ℕ).getD (i &&& 15) 0
              else
                ([2894703753, 2895424512, 2895424660, 2896953344, 2896953369, 2896953382, 2896953391, 2896953411, 2896953427, 2896953450, 2896953516, 2896957713, 2896958227, 2896958998, 2896959232, 2896959255] : List ℕ).getD (i &&& 15) 0
        else
          if i < 1280 then
            if i < 1248 then
              ([2896959744, 2896959769, 2896959916, 2896960283, 2896961568, 2896962082, 2896963072, 2896963110, 2896963244, 2896963881, 2896964352, 2896964395, 2896964864, 2896964909, 2896965376, 2896965423] : List ℕ).getD (i &&& 15) 0
            else
              if i < 1264 then
                ([2896965548, 2896965937, 2896966708, 2896967168, 2896967222, 2896967424, 2896967479, 2896968448, 2896968507, 2896969021, 2896970496, 2896970551, 2896970555, 2896970563, 2896970668, 2896971334] : List ℕ).getD (i &&& 15) 0
              else
                ([2896972362, 2896972800, 2896972876, 2896973312, 2896973390, 2896974592, 2896974647, 2896974668, 2896974675, 2896974764, 2896975446, 2896976474, 2896976988, 2896977245, 2896977502, 2896978688] : List ℕ).getD (i &&& 15) 0
          else
            if i < 1296 then
              ([2896978755, 2896978771, 2896978787, 2896980072, 2896980328, 2896980480, 2896980539, 2896980556, 2896980586, 2896980652, 2896981357, 2896981871, 2896982385, 2896983552, 2896983619, 2896983658] : List ℕ).getD (i &&& 15) 0
            else
              if i < 1312 then
                ([2896983670, 2896984576, 2896984659, 2896984682, 2896984698, 2896985212, 2896987648, 2896987782, 2896988416, 2896988553, 2896989184, 2896989309, 2896995220, 2896997376, 2896997401, 2896997414] : List ℕ).getD (i &&& 15) 0
              else
                ([2896997423, 2896997431, 2896997435, 2896997443, 2896997452, 2896997459, 2896997475, 2896997482, 2896997494, 2896997498, 2896997548] : List ℕ).getD (i &&& 15) 0

def topDict (i : ℕ) : ℕ :=
  if i = 2 then 2 else if i = 1 then 1 else 4 * (limbExpand topLimb 8 32 4 (topSlots i))

noncomputable def topT0 : BT :=
  packedTree topDict topRaw 11 6 40 [4842933586155030837, 14793853246727046478, 11886003382897173169, 3627560381038350471, 1813395760723104997, 7827623677912246899, 14728086163795682702, 1554401620905007273, 5001278221280024992, 2644120961429111131, 14355234139865203211, 11001891849806883986, 4199991796365019904, 8322736525903929446, 10802206414199015724, 14165512096496005137, 4036534958867629369, 16578691404519740103, 14720989701163240532, 16450226719981459344, 3153975065362450788, 6189060885024455569, 3107939135622974936, 248044]

noncomputable def topT1 : BT :=
  packedTree topDict topRaw 11 6 41 [15719126679007021621, 10800956597907447240, 8571382613033852248, 14440292517365637465, 16674056004869730603, 10994960958535020449, 6329514276756162451, 3141529206095922594, 11082050425425124049, 13071863065195791537, 11625953310725556023, 10460619910278634703, 12858283717142129267, 2109006022951770438, 1349257274422840115, 16580440331048504437, 5691575067160798282, 3244978009854290889, 382509261007778705, 4163742561758758063, 14354991433727523205, 13335925295990386970, 5398854254781228714, 3554844845074457828, 7571]

noncomputable def topT2 : BT := BT.fork topT0 [5, topDict 2, topDict 413, topDict 735, topDict 969, topDict 1085, topDict 1219] topT1

noncomputable def topT3 : BT :=
  packedTree topDict topRaw 11 6 41 [4174349424403116581, 12185259443030103527, 11305276528339173605, 2474607789726678391, 6846483964811025615, 14876393611468192905, 16016118837639521657, 1350542861750628409, 17878445143718029369, 8375720445762069578, 8225114775182453710, 10804061693906208231, 3228079392575430088, 2546709670246137351, 11418633140482465397, 15891336852156992245, 3853796207774915705, 16677433733585692466, 14453721624090029949, 6367231953698953117, 12956509142006003522, 17860839945748038174, 8277063478910314570, 17880838969244068863, 14844208978626349510, 17]

noncomputable def topT4 : BT :=
  packedTree topDict topRaw 11 6 41 [3679838560549960470, 6844291521967454091, 5404491846293416709, 2740646830724585712, 16538815854982993003, 6594068866038873176, 1673871812248893004, 18092678252200538307, 4434694407990319195, 4523205743871413294, 11341404580265797143, 10602178974909572619, 14233045742521168117, 9708802426115856286, 14111550250339208577, 8697846265595663536, 4012578677972976399, 1949994430515142220, 974858644714437414, 9752318913875302731, 7186435696892980315, 49]

noncomputable def topT5 : BT := BT.fork topT3 [5, topDict 561, topDict 735, topDict 920, topDict 1028, topDict 1085, topDict 1219] topT4

noncomputable def topT6 : BT := BT.fork topT2 [5, topDict 2, topDict 689, topDict 735, topDict 969, topDict 1085, topDict 1219] topT5

noncomputable def topT7 : BT :=
  packedTree topDict topRaw 11 6 40 [1215376864296786726, 9763506449089961363, 269470171303639753, 2118032986261777951, 10598907335379826447, 6595454255020916957, 9091742389285054050, 1232689717183033621, 9841405745210087607, 9549769971532180571, 12637886089146869331, 3797494137568989971, 14558506690592296010, 13136091135668807910, 3688774489944070470, 8116440038744859481, 10262138547695150634, 10707702600052306726, 11063818838311292312, 16596448056197682028, 5455632438909645416, 6427892488623203257, 183597345899815]

noncomputable def topT8 : BT :=
  packedTree topDict topRaw 11 6 41 [3680194802322635542, 15614350401306181003, 6106189591816095039, 10260707214915401260, 1544561849560423206, 10000156550692713875, 14222324418485091017, 14028656323094474340, 4709329575916440361, 11001549684228408721, 13361223854665327825, 6694121833711224626, 15650597131147383105, 15264016606138516850, 12878514385132572004, 16623464899639350066, 8924077691639747338, 4059776892987728581, 3543377197244854629, 12748325241111157043, 96089590980]

noncomputable def topT9 : BT := BT.fork topT7 [6, topDict 1, topDict 2, topDict 334, topDict 561, topDict 735, topDict 1085, topDict 1219] topT8

noncomputable def topT10 : BT :=
  packedTree topDict topRaw 11 6 41 [1651808190246370086, 4434663200609060109, 14239212903326952538, 7581909158825729890, 12784864113143281330, 11028496275648917464, 5790390637497081292, 3631115554453147476, 5855082789061708663, 15765293364426460364, 2757792571981976365, 4474022097975293803, 6601594597696924826, 3300797177754905034, 4262267982221751387, 11110686955964439735, 746363419305893100, 7986655761297420906, 6427477991597119633, 14676306956526724539, 9429882970205252964, 10612281904057391922, 14612903924524014517, 0]

noncomputable def topT11 : BT :=
  packedTree topDict topRaw 11 6 41 [5315054243616946966, 5436604953413793171, 16918980856132537036, 7986655429511262825, 11759797124874476113, 14248079923342072521, 2782852044504643177, 5626946901159229291, 6608349808427912345, 16594963956753394008, 9987908482786130286, 14814945687763471769, 3314303682255531476, 12782040291787799318, 13329271910547426207, 14234655427545263192, 17288290636110638910, 1598811701520085346, 16695234127780691835, 14177678137139053963, 3197693771792736979, 99318]

noncomputable def topT12 : BT := BT.fork topT10 [6, topDict 1, topDict 2, topDict 366, topDict 561, topDict 817, topDict 1085, topDict 1219] topT11

noncomputable def topT13 : BT := BT.fork topT9 [6, topDict 1, topDict 2, topDict 358, topDict 561, topDict 735, topDict 1085, topDict 1219] topT12

noncomputable def topT14 : BT := BT.fork topT6 [6, topDict 1, topDict 2, topDict 239, topDict 248, topDict 366, topDict 561, topDict 1085] topT13

noncomputable def topT15 : BT :=
  packedTree topDict topRaw 11 6 40 [1756231035873618726, 874599282636823955, 5515234056157653642, 16514856830083105750, 11968401104952350900, 12437388230742551769, 6239844029147849481, 3725156434608755535, 1988675166186322252, 7265384558854817030, 3680300355455162477, 880086929736054163, 4236101271149759783, 9179116847796269361, 5742482292706218776, 3429827760904522124, 1723850362572915974, 10076326046394659427, 6427525286166370697, 14785535190409324079, 15441826338324406114, 54832868450699]

noncomputable def topT16 : BT :=
  packedTree topDict topRaw 11 6 41 [12854168254570855190, 12081346313167064206, 17030581872124632773, 16594870777706341155, 12261105840719749526, 6600361877121583527, 7263396676996842918, 5715961746774235499, 10139487778508217747, 15765292162514046149, 1614969668285799474, 16118774225075489787, 11587044024201954700, 6514168321223385800, 15401796747086738020, 10996028205725636785, 14236097711936568409, 15491354655171428187, 1931566096746115683, 934239926294518154, 70769753]

noncomputable def topT17 : BT := BT.fork topT15 [6, topDict 1, topDict 2, topDict 399, topDict 561, topDict 735, topDict 1085, topDict 1219] topT16

noncomputable def topT18 : BT :=
  packedTree topDict topRaw 11 6 41 [2489616263972054822, 4290610293553011110, 8775730350795934858, 2782706294823537731, 10025730634910340151, 9956213337678240921, 17162316929448437964, 2489616244487533099, 6519722165831260750, 10216857137496479196, 15484722093030176069, 8570747791911582370, 6424929222480610710, 10936312364141927900, 16009382017112147537, 5708280449553969875, 17921198948278165387, 1616663963068715889, 16344642736811327021, 17963]

noncomputable def topT19 : BT :=
  packedTree topDict topRaw 11 6 41 [17394596917280042774, 4494335760195229534, 14237926749614472282, 16986550287656705179, 2765135153555501413, 10029848297370650927, 5294318941541024887, 3115533866376797356, 2944840432972678758, 8841452158083889331, 14733397878833855642, 16486776055159053868, 5716920314755232537, 8697360031291717515, 15210788121737350447, 6795153771676723690, 13008200657170541388, 6502693503457134456, 29785353264572]

noncomputable def topT20 : BT := BT.fork topT18 [6, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1126, topDict 1219] topT19

noncomputable def topT21 : BT := BT.fork topT17 [6, topDict 1, topDict 2, topDict 413, topDict 539, topDict 844, topDict 1085, topDict 1219] topT20

noncomputable def topT22 : BT :=
  packedTree topDict topRaw 11 6 40 [5172917236755486502, 11882450101206801028, 13572075142245039045, 16009519753885542715, 14552789364053161128, 10499985753528621690, 15877750510292737477, 5763980327608476773, 5716326715897083670, 15614440561265032075, 11284417757768369787, 7372576429960271161, 12799782290126596978, 13372060303257666520, 11440705698743472232, 7153348539877889588, 12802034086386174755, 13658039429351515096, 106]

noncomputable def topT23 : BT :=
  packedTree topDict topRaw 11 6 41 [1967900224133053222, 15650480353396391307, 17030597265294534317, 3917785937113867101, 12782167835138390806, 15614532100140141983, 7889615072172099295, 5874636584467887660, 1990138902427265830, 10238847318554859796, 15163862847873072837, 1401653684959157604, 12806819161086724915, 13658041078618981336, 14349551095707479151, 17738677541446381410, 2071482960986026435, 10254609945646495123, 13710768841]

noncomputable def topT24 : BT := BT.fork topT22 [6, topDict 1, topDict 2, topDict 427, topDict 561, topDict 735, topDict 1085, topDict 1219] topT23

noncomputable def topT25 : BT :=
  packedTree topDict topRaw 11 6 41 [2431491669067461414, 8472162207974332747, 18071131761968308854, 2760504104021340473, 5665878408861904363, 9273363715175468185, 7272898854724506964, 17812412050158188083, 14525668025585935376, 5965151407486288764, 8297410385168381173, 15653002187339586836, 16117427018070773964, 12784006969204887684, 3817669630684926815, 11186250221226618009, 7262542413492647468, 3680812727873709773, 11142592493778664843, 14538702291773298377, 7270477046967897444, 9975990276911763122, 1316930969]

noncomputable def topT26 : BT :=
  packedTree topDict topRaw 11 6 41 [2845541391822871334, 10639667691766176166, 3012724760041650889, 7272165891313964646, 12283416582282263986, 16093952954401212839, 17270347160396129833, 12855868862386884740, 15650704653775344574, 17030712164258572842, 15441941884950439159, 12926546830587912847, 17695532300769049560, 5535790867000222370, 5355337175928573558, 5186764266564081971, 11832525450840616089, 8524412858114664138, 7720948903291890320, 13658055647148454216, 744176624910871716]

noncomputable def topT27 : BT := BT.fork topT25 [6, topDict 1, topDict 2, topDict 561, topDict 627, topDict 817, topDict 1085, topDict 1219] topT26

noncomputable def topT28 : BT := BT.fork topT24 [6, topDict 1, topDict 2, topDict 463, topDict 561, topDict 817, topDict 1085, topDict 1219] topT27

noncomputable def topT29 : BT := BT.fork topT21 [6, topDict 1, topDict 2, topDict 413, topDict 561, topDict 868, topDict 1085, topDict 1219] topT28

noncomputable def topT30 : BT := BT.fork topT14 [6, topDict 1, topDict 2, topDict 387, topDict 561, topDict 817, topDict 1085, topDict 1219] topT29

noncomputable def topT31 : BT :=
  packedTree topDict topRaw 11 6 40 [13025866618130922262, 11354498684922141306, 13746556954294733477, 7450312596621305426, 10607284637952276649, 14165147605325227445, 5998449020573767244, 5315705154510256918, 10720732492989838739, 3058886653722736329, 15953106459766236774, 10035820228620425385, 9788770203074341117, 4082712705881825994, 11877766013454299753, 6082997866576845410, 7825453686353874117, 7377646561545053525, 12297877357705121458, 14328539856189966744, 7263397276144798922, 26782493]

noncomputable def topT32 : BT :=
  packedTree topDict topRaw 11 6 41 [9687001799212726566, 4148738181825337866, 5533891394091249319, 8310158127305765334, 6148317898905721140, 14755285941905076685, 1537289716715080292, 10034057619005129907, 5305425920176959998, 9413475300363540286, 8729821539536689462, 15708856900215897251, 15989073907014602148, 10549673725028155410, 11538605916043954919, 11942360062148402761, 17232126466485462654, 10610448689759125398, 18431955175908989884, 17459614403292981452, 11241598018318770542, 13531403739375487395, 11434732599809311013, 1652580065461369126, 71961604823561]

noncomputable def topT33 : BT := BT.fork topT31 [6, topDict 1, topDict 2, topDict 561, topDict 689, topDict 1085, topDict 1196, topDict 1219] topT32

noncomputable def topT34 : BT :=
  packedTree topDict topRaw 11 6 41 [10984038492775150886, 15711567143644748289, 15971129877239881124, 4756608130362618194, 13014066081820292251, 3053788625464877659, 10621744836651717480, 5486390846671752054, 5548448723495414533, 17668041667844344818, 14625763607436839219, 15012087597543903316, 8008758953626429094, 10034024719287192217, 5305428222279482494, 9414952771260859933, 7865117460061041909, 6486779531860399453, 13782597571600441332, 7488910422645216893, 9013530789322663889, 11515653016480143865, 17607381282604392261, 2037]

noncomputable def topT35 : BT :=
  packedTree topDict topRaw 11 6 41 [15161374692583308566, 16768025088573136883, 18419321427999248371, 9232174314492619210, 4611583564566224166, 16768038282708680331, 49138550102478867, 9331253507636947175, 13877742006501162278, 6814869585854241400, 4559226806056119045, 7501858271825565314, 3752336511763256274, 6488276486740530665, 3259586521395112436, 2779583360483464954, 9385879463827999453, 467964570232386714, 11731982482358729261, 16895]

noncomputable def topT36 : BT := BT.fork topT34 [6, topDict 1, topDict 413, topDict 561, topDict 735, topDict 1019, topDict 1085, topDict 1219] topT35

noncomputable def topT37 : BT := BT.fork topT33 [6, topDict 1, topDict 366, topDict 561, topDict 735, topDict 1056, topDict 1085, topDict 1219] topT36

noncomputable def topT38 : BT :=
  packedTree topDict topRaw 11 6 40 [3804878483961343270, 13155929263946635775, 3242478030272604868, 2774301635188629754, 663345968506047213, 14733125139820688538, 15730234959036835844, 3753021980159269716, 2712975837699584873, 11877071983776999120, 5802914184317255981, 11578423041385870995, 11046662114842397961, 1910297315887551849, 5653467249923041588, 15264403111052496905, 16389694819185434404, 7463141789000307518, 5305427891969655379, 9307216160192417534, 12069406002906691878, 18199962353030961674, 5549723916465351331, 535992050]

noncomputable def topT39 : BT :=
  packedTree topDict topRaw 11 6 41 [3683703503735322918, 13588276335375325697, 5549724156983519909, 5499698121909376754, 12082055345720893611, 16909830451057016393, 13773362247365109375, 10610577478648466097, 116943586029665660, 9213882839512642125, 8729806558743573510, 11097784271837861377, 4973518335492228580, 356432013517886056, 14498340095453144068, 16472481306153766923, 7511165786128947209, 17008954830370150290, 3695683025254631840, 9561236333706707629, 17953182857480975605, 11097207157082329610, 8506238749987875288, 7560502445596926567, 7512]

noncomputable def topT40 : BT := BT.fork topT38 [6, topDict 1, topDict 561, topDict 662, topDict 735, topDict 1033, topDict 1085, topDict 1219] topT39

noncomputable def topT41 : BT :=
  packedTree topDict topRaw 11 6 41 [10198336271397648934, 18235982063140903389, 5543582972493911578, 12326877238196201972, 7056619937770221875, 16760662284690575084, 17603499740081402227, 9993803805363056926, 8354374744610277788, 4487970185830974147, 7090684828165815527, 11270617557548222735, 2677338523021581961, 7874207724005369464, 14633439041087445140, 16760666720586486221, 7436100480179704467, 9892689212863068066, 10204181888043381660, 3215158495051394524, 8801853799360705425, 11081272768821374126, 17319644682223017448, 7995099747532120678, 7217]

noncomputable def topT42 : BT :=
  packedTree topDict topRaw 11 6 41 [1652615244464749094, 13624296050921085394, 5540073468816987227, 10173023036999560948, 15110576402904752947, 14248211869322102202, 17241132102372173426, 1385827607762291734, 16918747964550437821, 3305230484902966348, 4194672068963414963, 17057236419978652855, 15972255637097628878, 3680247562805459634, 15693692864148593099, 15990199555636518312, 4113583455669534114, 13050086838660478235, 7087457567168160347, 4230677045981166374, 13338320376814089499, 2475775946807268955, 4388505343145753831, 13338317828287871259, 8530166322070760539, 7990631394564874855, 6762581951052488153, 317]

noncomputable def topT43 : BT := BT.fork topT41 [6, topDict 2, topDict 366, topDict 561, topDict 735, topDict 903, topDict 1085, topDict 1219] topT42

noncomputable def topT44 : BT := BT.fork topT40 [6, topDict 2, topDict 105, topDict 561, topDict 735, topDict 913, topDict 1085, topDict 1219] topT43

noncomputable def topT45 : BT := BT.fork topT37 [6, topDict 1, topDict 413, topDict 561, topDict 735, topDict 1056, topDict 1085, topDict 1219] topT44

noncomputable def topT46 : BT :=
  packedTree topDict topRaw 11 6 40 [11042620465792808486, 13624296051894163933, 5541059455869212257, 10246109756746467060, 14261271056464204083, 14910510144497454764, 12908979654338592580, 13232252275939676986, 9915731858674213900, 8225362723510235806, 11479328893232608806, 8868497731978041824, 7849441167638226562, 2228240841604472428, 12768770660231650290, 14910590941419153503, 1458560009781767876, 1965934996127161148, 9960576148047431603, 17027235054044211028, 3727648834866364968, 17083338893994533809, 14181532948773641902, 4302168927944155790]

noncomputable def topT47 : BT :=
  packedTree topDict topRaw 11 6 41 [16241939553164885526, 13330116610368052143, 9627473214970132569, 17291669435393142399, 1616580634325016934, 16708749324910706686, 6467026224752330139, 2271393179098351096, 7430368024621618800, 12936585725811119074, 13766158669929389040, 14859610149437058274, 7632161691382890434, 12362799122692730338, 6469559499588863399, 5564580570461577208, 7382023803547390396, 14519067137190261044, 1]

noncomputable def topT48 : BT := BT.fork topT46 [6, topDict 2, topDict 413, topDict 561, topDict 735, topDict 880, topDict 1085, topDict 1219] topT47

noncomputable def topT49 : BT :=
  packedTree topDict topRaw 11 6 41 [4206294783948611110, 11789182185060597515, 17895556687468879749, 8399083136396388145, 4197287570233668849, 11337778431957475091, 15128105574395617157, 8956791590303203266, 13038331518125583275, 11136340539535699952, 3237031549980864248, 13530166452760587772, 8638299222159548346, 6474344574264247709, 8613589209768748024, 11511991110263389303, 13527612944338062139, 17145543468071750046, 8572771069429456046, 20311]

noncomputable def topT50 : BT :=
  packedTree topDict topRaw 11 6 41 [4341402756994231846, 11951352453576769291, 5687467112335374217, 7456263722965538467, 18308953411902377953, 11445864812730931679, 17895584175259991941, 7087409753783101321, 7937156927856915387, 11080738949483604361, 7263311223487633848, 3592831146373603943, 8157028711095966827, 14869083793355271367, 8544938838994496964, 7413601696539415355, 4421931530162332314, 7609827305917832269, 7937159543089345451, 11084965403461348774, 10003399753044765112, 1073147208295]

noncomputable def topT51 : BT := BT.fork topT49 [6, topDict 2, topDict 413, topDict 561, topDict 735, topDict 955, topDict 1085, topDict 1306] topT50

noncomputable def topT52 : BT := BT.fork topT48 [6, topDict 2, topDict 413, topDict 561, topDict 735, topDict 915, topDict 1085, topDict 1219] topT51

noncomputable def topT53 : BT :=
  packedTree topDict topRaw 11 6 40 [4304813211858990630, 13191956278353107445, 5559443665021647077, 16462199843935457756, 15703531423864418611, 13302089837218944033, 7582071618114537303, 16412203689769547618, 17253629494057208228, 14182998385038359918, 4302197515245627502, 15291799254223239955, 11351778554802883818, 2772296384885533543, 14639459408425078518, 16013414035957078169, 17027252140632074142, 3733044138423999292, 4163285550659159985, 1574177288135558351, 7090753667868081383, 11458167818608155903, 14885436029454663049, 121]

noncomputable def topT54 : BT :=
  packedTree topDict topRaw 11 6 41 [4379600934819657238, 6728204565468740371, 15963464573767142637, 2772474299610812020, 16662050630142121462, 17112292361426032793, 17027251325930465142, 12379963738099184581, 17271643007803558311, 14181617389978155438, 5145243657805347998, 6795758566154271507, 15963461610156346668, 2773319325836426361, 16950685626577839990, 17562652332219291801, 7466104904061511634, 17568239012682823522, 9919252733296741797, 8054379869298112318, 1949852814236514854, 18235982071865055679, 5543594483006251635, 14861487952413440500, 7859]

noncomputable def topT55 : BT := BT.fork topT53 [6, topDict 2, topDict 413, topDict 735, topDict 934, topDict 974, topDict 1085, topDict 1219] topT54

noncomputable def topT56 : BT :=
  packedTree topDict topRaw 11 6 41 [12069441179092384294, 13338320369323907523, 3208736786179651207, 4465209639752645557, 1398264774040173843, 2200462904714874089, 2771237418285901646, 15683644160843004154, 11384276574853392537, 17603696091832936264, 12939211983694944887, 16127730051036340049, 5102205935328589673, 12209052791441566055, 18235984965263727048, 5543601801630543523, 13497884609564808948, 5438701792183177523, 16760658563638283949, 7455332862695028013, 7104099026375864226, 9916375072976465626, 8226572186304205982, 12290117560566086182, 62488920496584]

noncomputable def topT57 : BT :=
  packedTree topDict topRaw 11 6 41 [13195341086614682150, 9012610046787885519, 5540366041989194412, 13931391258074983156, 11023165327982186803, 16760662447362461273, 7434543571714946611, 18124723836512137122, 16415958885201775004, 4958038526892864525, 4127307065427933471, 11281414155906809107, 16035528283587366118, 2770820187982897010, 14859942825867987194, 16464336951880575129, 17603759077394114500, 3778083437527931798, 11082507757837769425, 5541183510103405544, 9399925608140216564, 15166477002944270644, 16760681724517863237, 3999575]

noncomputable def topT58 : BT := BT.fork topT56 [6, topDict 2, topDict 561, topDict 682, topDict 735, topDict 913, topDict 1085, topDict 1219] topT57

noncomputable def topT59 : BT := BT.fork topT55 [6, topDict 2, topDict 521, topDict 735, topDict 974, topDict 991, topDict 1085, topDict 1219] topT58

noncomputable def topT60 : BT := BT.fork topT52 [6, topDict 2, topDict 413, topDict 561, topDict 913, topDict 1000, topDict 1085, topDict 1219] topT59

noncomputable def topT61 : BT := BT.fork topT45 [6, topDict 2, topDict 390, topDict 561, topDict 735, topDict 913, topDict 1085, topDict 1219] topT60

noncomputable def topT62 : BT := BT.fork topT30 [6, topDict 1, topDict 2, topDict 561, topDict 661, topDict 735, topDict 1085, topDict 1219] topT61

noncomputable def topT63 : BT :=
  packedTree topDict topRaw 11 6 40 [18025228487173599798, 11092009087549798877, 12027704013921671144, 12967073840602522215, 15074628177861648051, 14943469105049202415, 13782368899393370950, 1386378188209909307, 17860673192087974013, 17603717575796222442, 18139208036686695365, 4310283039423498654, 11605593540049402863, 17448774467356948534, 4165751720029141455, 5102360436861191887, 4115804965306214766, 15702711519811701223, 6325545300331558856, 4465211040462486759, 15057577993039953427, 3093633708216298222, 14008452024869815144, 11525716367000705935, 12550372400043245321, 17582673110658]

noncomputable def topT64 : BT :=
  packedTree topDict topRaw 11 6 41 [4233248206757952550, 9084676716494887445, 5551280894455075556, 681344307338908152, 15419241556722049332, 17337174915639726125, 7506070105931953999, 12373631510859603906, 12673468080307767712, 9714257653074920814, 13528677851008252855, 18308048547962984970, 9010999201042553070, 3279393526753531255, 16536134274530664756, 15012159176695009365, 13764918378314911110, 17274610831699872443, 17317991661905039445, 8073261282175749988, 8070725748857505762, 1150873909015267807, 3315141406598619872, 154496665086]

noncomputable def topT65 : BT := BT.fork topT63 [6, topDict 413, topDict 561, topDict 735, topDict 913, topDict 1045, topDict 1085, topDict 1219] topT64

noncomputable def topT66 : BT :=
  packedTree topDict topRaw 11 5 20 [11105898588046589719, 9245804772643208083, 4452313388696358501, 14979781772868990465, 13261691526318099328, 18413953406665242616, 18359430034549526019, 1672172742121188865, 10372194725260954111, 44025280]

noncomputable def topT67 : BT :=
  packedTree topDict topRaw 11 5 21 [17397455922431622935, 15652689326251819183, 17049514654917574743, 18315583604557258795, 18381334815677429783, 13896967639038450700, 13866540612708085559, 10392034820182972205, 13267602500917103515, 2335973604344]

noncomputable def topT68 : BT := BT.fork topT66 [7, topDict 1, topDict 2, topDict 21, topDict 366, topDict 561, topDict 735, topDict 1085, topDict 1219] topT67

noncomputable def topT69 : BT :=
  packedTree topDict topRaw 11 5 20 [170966253695073063, 13802296526957747383, 11512831704925883912, 13856411241410402052, 17304499162175212451, 11779509728520882640, 16349676420343486976, 2944877010122146431, 8735636397295783840, 13590760311582679203, 4862033]

noncomputable def topT70 : BT :=
  packedTree topDict topRaw 11 5 21 [14046823430474858263, 14828146811453734795, 13884555018046349001, 6942277505734612781, 6913439428684780443, 13608111953388947905, 873905558697937952, 9430505599591299227, 14671478269141568923, 3894438967832003083, 11209672828475116817, 13941652893352054675, 129062]

noncomputable def topT71 : BT := BT.fork topT69 [7, topDict 1, topDict 2, topDict 40, topDict 435, topDict 561, topDict 735, topDict 1085, topDict 1219] topT70

noncomputable def topT72 : BT := BT.fork topT68 [7, topDict 1, topDict 2, topDict 34, topDict 366, topDict 561, topDict 735, topDict 1085, topDict 1219] topT71

noncomputable def topT73 : BT := BT.fork topT65 [7, topDict 1, topDict 2, topDict 9, topDict 366, topDict 561, topDict 735, topDict 1085, topDict 1219] topT72

noncomputable def topT74 : BT :=
  packedTree topDict topRaw 11 4 10 [9436561720510756647, 15874488254169801805, 6831077413513879212, 941356556089756944, 11292511909555526782, 11676665721038855916, 554204822477713]

noncomputable def topT75 : BT :=
  packedTree topDict topRaw 11 4 10 [18097545939800009527, 11289964577437347863, 15856045723305926380, 3456035918974792306, 6465346100106218544, 6970966646490775743, 49]

noncomputable def topT76 : BT := BT.fork topT74 [7, topDict 1, topDict 2, topDict 47, topDict 256, topDict 561, topDict 735, topDict 1085] topT75

noncomputable def topT77 : BT :=
  packedTree topDict topRaw 11 5 20 [213609768233189159, 15966273743163792660, 5648289636874923019, 17727834760219209694, 10629330624353138873, 4017628623854898171, 426656574567571023, 12621168771566484300, 11359770399579358231, 6920868878415323116, 3420007995981886067, 3480]

noncomputable def topT78 : BT := BT.fork topT76 [7, topDict 1, topDict 2, topDict 47, topDict 395, topDict 561, topDict 735, topDict 1085, topDict 1219] topT77

noncomputable def topT79 : BT :=
  packedTree topDict topRaw 11 5 20 [12065247772049768215, 9330247261831822739, 18359431409475931757, 2825763290963622149, 5405154515598448635, 900592001758522525, 16348304110597373486, 3960438740052837199, 17923372171372645232, 1024440837152628963, 0]

noncomputable def topT80 : BT :=
  packedTree topDict topRaw 11 5 21 [10790763162364837655, 17922139580489727883, 1098750232614854887, 567389566630032974, 9511570414294235943, 13988164443256782227, 18184445675390394309, 657461508303843469, 9547599211313527591, 1212299]

noncomputable def topT81 : BT := BT.fork topT79 [7, topDict 1, topDict 2, topDict 57, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT80

noncomputable def topT82 : BT := BT.fork topT78 [7, topDict 1, topDict 2, topDict 47, topDict 435, topDict 561, topDict 735, topDict 1085, topDict 1219] topT81

noncomputable def topT83 : BT :=
  packedTree topDict topRaw 11 5 20 [360117439522437927, 14006178832067615927, 18184452822216040389, 17748223797694197915, 9157799361420871760, 13802291374674713640, 2396998262608244244, 5812419357375928150, 5212052687905852324, 180340176]

noncomputable def topT84 : BT :=
  packedTree topDict topRaw 11 5 21 [12614777979896954647, 14033200439530765715, 13590786699856371653, 8327743114687799473, 14436533037527385842, 8500887778271939034, 13095443169109575137, 6770686001730220656, 3368453977175083888, 18185083421139989472, 12749729979]

noncomputable def topT85 : BT := BT.fork topT83 [7, topDict 1, topDict 2, topDict 86, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT84

noncomputable def topT86 : BT :=
  packedTree topDict topRaw 11 4 10 [9662726860675534631, 18413958904223581261, 7952095631937793559, 7038649300197859734, 14659446637446678152, 3947906316760790221, 63500]

noncomputable def topT87 : BT :=
  packedTree topDict topRaw 11 4 10 [441182226306095911, 7895812904663686318, 5646250661280610328, 8290070050495291830, 6465815762610575801, 7027543116809617799, 46]

noncomputable def topT88 : BT := BT.fork topT86 [7, topDict 1, topDict 2, topDict 97, topDict 252, topDict 561, topDict 735, topDict 1219] topT87

noncomputable def topT89 : BT :=
  packedTree topDict topRaw 11 5 21 [11052048356811530007, 9443400201027485075, 4524371808844402273, 1671224168529106444, 10638206846363250943, 4414385195714615419, 879268337121615439, 11468247270315080497, 11359773818373788720, 8221441600924992444, 7034145903477764723, 502529406919904]

noncomputable def topT90 : BT := BT.fork topT88 [7, topDict 1, topDict 2, topDict 97, topDict 390, topDict 561, topDict 735, topDict 1085, topDict 1219] topT89

noncomputable def topT91 : BT := BT.fork topT85 [7, topDict 1, topDict 2, topDict 95, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT90

noncomputable def topT92 : BT := BT.fork topT82 [7, topDict 1, topDict 2, topDict 74, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT91

noncomputable def topT93 : BT := BT.fork topT73 [7, topDict 1, topDict 2, topDict 47, topDict 155, topDict 366, topDict 561, topDict 1085] topT92

noncomputable def topT94 : BT :=
  packedTree topDict topRaw 11 5 20 [9669196455880093479, 14055649177327136147, 3947913358639255197, 2833539904778704396, 10053811054086468347, 15265294422656293119, 16428106942755843521, 1661405799912042864, 12101577832574761855, 251643331]

noncomputable def topT95 : BT :=
  packedTree topDict topRaw 11 5 20 [9781786391938595623, 15735709994221189003, 18184477011472228293, 18315677356916895987, 9795297174642800765, 6429029197743650699, 2717992654593704447, 3450580592149604198, 13294905574064884616, 135160]

noncomputable def topT96 : BT := BT.fork topT94 [7, topDict 1, topDict 2, topDict 120, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT95

noncomputable def topT97 : BT :=
  packedTree topDict topRaw 11 5 20 [9840333194409605927, 17922222043863039883, 18184610642808594963, 17748223805344608527, 13344466132246612105, 18413961996599961592, 2461174558254575138, 8150948373860390742, 8110690795906168690, 2538625419723]

noncomputable def topT98 : BT :=
  packedTree topDict topRaw 11 5 21 [12385223866397196055, 17922234138491125643, 18184610645761385023, 1330754061379662117, 9898879967615827020, 17958270632091615115, 16553063972469342813, 8764609466999607266, 16011267390327545395, 14538982929057985604, 13702009]

noncomputable def topT99 : BT := BT.fork topT97 [7, topDict 1, topDict 2, topDict 143, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT98

noncomputable def topT100 : BT := BT.fork topT96 [7, topDict 1, topDict 2, topDict 132, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT99

noncomputable def topT101 : BT :=
  packedTree topDict topRaw 11 5 20 [702391005366582055, 17695645695772236974, 5637949138037504038, 5842152546781141974, 15653159002461657529, 16532799904447054447, 12769865057518075236, 16119072512342856600, 14540927597443703172, 4972659779895497598, 702391007379843879, 37938379136203]

noncomputable def topT102 : BT :=
  packedTree topDict topRaw 11 5 21 [701968810014276391, 18414039449156230734, 5711152019077492262, 3536306239298378718, 5597735979599255867, 2807312162540942292, 1403656081689899890, 16944603118058420886, 4578905040829930573, 16321037046472650279, 91193892615618404]

noncomputable def topT103 : BT := BT.fork topT101 [7, topDict 1, topDict 2, topDict 155, topDict 413, topDict 561, topDict 720, topDict 1085, topDict 1288] topT102

noncomputable def topT104 : BT :=
  packedTree topDict topRaw 11 5 20 [17397772581785108247, 17922477226403153183, 2972247705518269067, 3297378030542454318, 10872063251149225751, 14224603433627516307, 18184503399751712709, 1576195846648721755, 389211485567767]

noncomputable def topT105 : BT :=
  packedTree topDict topRaw 11 5 21 [814981003634998055, 14233540247894645943, 16343555052496363209, 8276540232569663458, 13309542273521135538, 6702635662142789624, 5700859692980465148, 2816790210937402870, 10631819918722751739, 14539255333060095805, 32774046]

noncomputable def topT106 : BT := BT.fork topT104 [7, topDict 1, topDict 2, topDict 176, topDict 561, topDict 631, topDict 735, topDict 1085, topDict 1219] topT105

noncomputable def topT107 : BT := BT.fork topT103 [7, topDict 1, topDict 2, topDict 162, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT106

noncomputable def topT108 : BT := BT.fork topT100 [7, topDict 1, topDict 2, topDict 155, topDict 248, topDict 561, topDict 1085, topDict 1219] topT107

noncomputable def topT109 : BT :=
  packedTree topDict topRaw 11 5 20 [10097038376258629415, 15616442806324707211, 17049777219265946355, 16018794523842240899, 4250861743353698497, 13287020946027384697, 3328432303354405605, 11233353114205078526, 5616676565692590732, 871847854662]

noncomputable def topT110 : BT :=
  packedTree topDict topRaw 11 5 20 [14803783859890061079, 14296661017733856659, 18202537039714942917, 16018797822377845146, 13627076290289330381, 11289975744352174072, 17308592942570644428, 7385186711335281, 15653159002475813305, 16532829625620742983, 3071090276]

noncomputable def topT111 : BT := BT.fork topT109 [7, topDict 1, topDict 2, topDict 203, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT110

noncomputable def topT112 : BT :=
  packedTree topDict topRaw 11 5 20 [11002755601274568471, 5084478711218338195, 5677996178135215711, 9663104986911920614, 7564683098076977465, 15896797994601997912, 8734789165467730339, 16776434516947799794, 5150214672278866391, 16495546791566469507, 8246552559565311254, 13387406]

noncomputable def topT113 : BT :=
  packedTree topDict topRaw 11 5 21 [12205216701782521623, 472440851083328915, 4524387410042048295, 2825766081618671386, 5408012146290223479, 3800910161806347421, 3297575942638534190, 17397871537833017111, 7799978483282986679, 3899998120174484636, 29124293042]

noncomputable def topT114 : BT := BT.fork topT112 [7, topDict 1, topDict 2, topDict 209, topDict 413, topDict 844, topDict 1085, topDict 1219] topT113

noncomputable def topT115 : BT := BT.fork topT111 [7, topDict 1, topDict 2, topDict 209, topDict 366, topDict 817, topDict 1085, topDict 1219] topT114

noncomputable def topT116 : BT :=
  packedTree topDict topRaw 11 5 20 [17469944525034127127, 15652500190663624395, 16886366628775576423, 8196547325985660388, 8874091826349797361, 18413968043914147952, 16394185906891664952, 16271484135392876366, 4031128770239501206, 486524359]

noncomputable def topT117 : BT :=
  packedTree topDict topRaw 11 5 21 [10290693177551056679, 14659472931663003531, 16406605446827015625, 8276555900610584546, 13325586347260868338, 11292511080726903800, 16877072110706620, 17472295553006278370, 14411782511302248318, 12437948208378674117, 66243622527455]

noncomputable def topT118 : BT := BT.fork topT116 [7, topDict 1, topDict 2, topDict 231, topDict 413, topDict 604, topDict 735, topDict 1085, topDict 1219] topT117

noncomputable def topT119 : BT :=
  packedTree topDict topRaw 11 5 20 [14258934616642289431, 14384481209226702739, 17049636975585157061, 18315644627452355049, 8869608310292691189, 2131212945830222971, 15870693623964237886, 17470268067794891634, 16643325644311857091, 16553117298779430853, 3700395876]

noncomputable def topT120 : BT :=
  packedTree topDict topRaw 11 5 21 [10358247144246115111, 15616506578000051595, 4521486000142345187, 16604522830905521774, 4106146165597735164, 11564811903251510233, 17990997341780272360, 10872244671662823137, 4437058703973981814, 5677992287443031615, 2819147564101205118, 221281903]

noncomputable def topT121 : BT := BT.fork topT119 [7, topDict 1, topDict 2, topDict 248, topDict 561, topDict 735, topDict 1085, topDict 1219] topT120

noncomputable def topT122 : BT := BT.fork topT118 [7, topDict 1, topDict 2, topDict 242, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT121

noncomputable def topT123 : BT := BT.fork topT115 [7, topDict 1, topDict 2, topDict 217, topDict 366, topDict 561, topDict 735, topDict 1085, topDict 1219] topT122

noncomputable def topT124 : BT := BT.fork topT108 [7, topDict 1, topDict 2, topDict 188, topDict 561, topDict 735, topDict 1085, topDict 1219] topT123

noncomputable def topT125 : BT := BT.fork topT93 [7, topDict 1, topDict 2, topDict 97, topDict 457, topDict 561, topDict 735, topDict 1219] topT124

noncomputable def topT126 : BT :=
  packedTree topDict topRaw 11 5 20 [10362610009069517607, 5181306108945316243, 11441927983277690478, 2832451852123674143, 10993231048794472043, 4554709116797906077, 2296494720696809784, 10367254335973800331, 17922356149923856267, 17049716762794583039, 1499649]

noncomputable def topT127 : BT :=
  packedTree topDict topRaw 11 5 20 [10385268742010600231, 14413754623179372435, 1930313099586312909, 3414542172672438560, 16213792424441383824, 6666452348233041354, 3340413287064013820, 11521021605555275006, 5184050936414049168, 1572517890504]

noncomputable def topT128 : BT := BT.fork topT126 [7, topDict 1, topDict 2, topDict 256, topDict 366, topDict 561, topDict 817, topDict 1085, topDict 1219] topT127

noncomputable def topT129 : BT :=
  packedTree topDict topRaw 11 5 20 [10872296347617984279, 17922369378423357323, 4917802773801788459, 3297853019572731438, 17398018872393203479, 10158756416811550935, 5097392606646822328, 2557703502980805340, 8874148333725759854, 374926]

noncomputable def topT130 : BT :=
  packedTree topDict topRaw 11 5 21 [8874216371589700407, 11419600092876396686, 5640546927999334652, 1307059608122105054, 10338900427218344251, 5169450202026927384, 18315801348315181788, 13488612680857663774, 8897207500995328857, 7273762614724223652, 12295458019136279023, 14483491143608155539, 98]

noncomputable def topT131 : BT := BT.fork topT129 [7, topDict 1, topDict 2, topDict 284, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT130

noncomputable def topT132 : BT := BT.fork topT128 [7, topDict 1, topDict 2, topDict 266, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT131

noncomputable def topT133 : BT :=
  packedTree topDict topRaw 11 5 20 [10529245393232919335, 4437068738224495780, 4524368302263446600, 2262184168311572004, 10634760429581940498, 6595819293147416701, 2611465224337847906, 18097489447285766679, 11318691687387507856, 16881848291491464060, 2440475155538637433, 6289]

noncomputable def topT134 : BT :=
  packedTree topDict topRaw 11 5 21 [10529245412694489895, 8616429258542980327, 5676023233916592712, 11251183507005317622, 10446986997054036284, 17049849263072537132, 8318791715648033347, 5846224609061965746, 10374246977268271573, 3335407605218534116, 9215179111737665022, 18]

noncomputable def topT135 : BT := BT.fork topT133 [7, topDict 1, topDict 2, topDict 289, topDict 413, topDict 561, topDict 789, topDict 1085, topDict 1219] topT134

noncomputable def topT136 : BT :=
  packedTree topDict topRaw 11 5 20 [8874173902953605943, 9190600748703266966, 16478663035712319050, 8240457418343104356, 4119947234119348146, 6383987879999486937, 6754445902800184550, 3458252466738148114, 11023447590447864121, 5509480775086695792, 3347164]

noncomputable def topT137 : BT :=
  packedTree topDict topRaw 11 5 21 [10599191941119277863, 9048744724179754618, 3342103648752834124, 2829673196724761086, 11966941504010754287, 5511723916288310429, 2774153365514449778, 12205427808018202391, 14828440381062725515, 18184581465078448069, 42411848301]

noncomputable def topT138 : BT := BT.fork topT136 [7, topDict 1, topDict 2, topDict 305, topDict 390, topDict 561, topDict 735, topDict 1085, topDict 1219] topT137

noncomputable def topT139 : BT := BT.fork topT135 [7, topDict 1, topDict 2, topDict 296, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT138

noncomputable def topT140 : BT := BT.fork topT132 [7, topDict 1, topDict 2, topDict 287, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT139

noncomputable def topT141 : BT :=
  packedTree topDict topRaw 11 5 20 [10664491940585732903, 14551114412721141651, 17049677657515990981, 8276578715477402237, 13348948770428686258, 8121982917391222776, 7416479394554537706, 1472506592857887851, 11355992360198397111, 16596239150726942140, 3542322766654468472, 3]

noncomputable def topT142 : BT :=
  packedTree topDict topRaw 11 5 20 [14353691009762983703, 736182916879596947, 16053614002946592423, 2839208522875170344, 4149059237928280939, 5908040770741202078, 8711751178762023692, 4127828533467303858, 13305035344910296025, 10659066790495085797, 12903618129088452706, 13628505491]

noncomputable def topT143 : BT := BT.fork topT141 [7, topDict 1, topDict 2, topDict 326, topDict 413, topDict 561, topDict 1085, topDict 1180, topDict 1219] topT142

noncomputable def topT144 : BT :=
  packedTree topDict topRaw 11 5 20 [1485032232071786279, 9190666318628298320, 4019974220748312146, 2854900796313334569, 10670327023697962223, 5942380622337260701, 17748269185969059480, 4159401080503880009, 911129170959214521, 10659067640898610408, 12859164874111166818, 13158991]

noncomputable def topT145 : BT :=
  packedTree topDict topRaw 11 5 21 [10709389428593580839, 9048772968689999414, 5677713461387615314, 3974777182952704502, 11888139135521118523, 17050125800984342988, 8318802710766490259, 5670729093403528883, 5144150129538681930, 7270265520720182831, 17398148614792287519, 181441776231]

noncomputable def topT146 : BT := BT.fork topT144 [7, topDict 1, topDict 2, topDict 329, topDict 561, topDict 735, topDict 813, topDict 1085, topDict 1219] topT145

noncomputable def topT147 : BT := BT.fork topT143 [7, topDict 1, topDict 2, topDict 329, topDict 413, topDict 552, topDict 735, topDict 1085, topDict 1219] topT146

noncomputable def topT148 : BT :=
  packedTree topDict topRaw 11 5 20 [1544564187901721383, 9190604127953788480, 16527076732427972181, 8264101316386975588, 4362064850441648049, 11289815181848567769, 3339066780179150316, 1698074126515263478, 10634936858248523391, 9010268758122977085, 0]

noncomputable def topT149 : BT :=
  packedTree topDict topRaw 11 5 21 [1571585763453074215, 4437069358714101087, 5657166440922627159, 11325320277661408502, 12572686060379953466, 17049896557910223680, 8719064800571867833, 8745135395866077106, 8347768638477879777, 7273767146384494277, 14515868974888097231, 5397478911495323027, 302]

noncomputable def topT150 : BT := BT.fork topT148 [7, topDict 1, topDict 2, topDict 348, topDict 521, topDict 561, topDict 735, topDict 1085, topDict 1219] topT149

noncomputable def topT151 : BT :=
  packedTree topDict topRaw 11 5 20 [15024775732753694487, 14620850951638433171, 392896432907366192, 2262200870193801119, 10651667027176765206, 14540733351707957053, 3298204863329414302, 14538399960978816791, 15652661818857963403, 17426875000125007251, 7190531940]

noncomputable def topT152 : BT :=
  packedTree topDict topRaw 11 5 21 [1652089787629664039, 11411161373345629367, 1322718620525189612, 7851513971083817593, 15653159018086226361, 16580203767730890171, 9429900576391884644, 8354874443631137714, 13508891706148207947, 16497134823377691301, 13025216874488403693, 826254909427660691, 167]

noncomputable def topT153 : BT := BT.fork topT151 [7, topDict 1, topDict 2, topDict 364, topDict 561, topDict 735, topDict 1085, topDict 1161, topDict 1219] topT152

noncomputable def topT154 : BT := BT.fork topT150 [7, topDict 1, topDict 2, topDict 348, topDict 561, topDict 735, topDict 1085, topDict 1219] topT153

noncomputable def topT155 : BT := BT.fork topT147 [7, topDict 1, topDict 2, topDict 339, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT154

noncomputable def topT156 : BT := BT.fork topT140 [7, topDict 1, topDict 2, topDict 316, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT155

noncomputable def topT157 : BT :=
  packedTree topDict topRaw 11 5 20 [10875459621770197799, 13660434524225182956, 5651537542683783771, 14928833298142162678, 13221204274655779129, 17049763521835100060, 1442378616223494877, 11227618905028926387, 6610602225392180149, 16604350212658590696, 3562055172438903150, 13535913940367624656, 16677]

noncomputable def topT158 : BT :=
  packedTree topDict topRaw 11 5 20 [10876022575280388903, 15971488943672450315, 15919342430446607788, 11615590397282787474, 10049557667419766163, 7099796679506089095, 7995664532510323318, 15675395526030643489, 15909503251057073357, 2829674245233715245, 2852730630666762107, 6610602162023951517, 166075508618360]

noncomputable def topT159 : BT := BT.fork topT157 [7, topDict 1, topDict 2, topDict 366, topDict 521, topDict 561, topDict 735, topDict 1085, topDict 1269] topT158

noncomputable def topT160 : BT :=
  packedTree topDict topRaw 11 5 20 [10876022582796581671, 13660445038305123649, 5663078033908877915, 8155419458659774198, 13221204361628866874, 17049856430567647784, 8454483270265537245, 16820652475996141490, 13535914597497620948, 7361912832947344677, 1652089796823579431, 98400721806607701]

noncomputable def topT161 : BT :=
  packedTree topDict topRaw 11 5 21 [10876022587292875559, 15967701469712145766, 15991330660952497388, 12859345233746570210, 1621699208089308023, 5678008344117669698, 15505294050575085302, 13221204430348343610, 17049906458346711964, 8501771066353238749, 13361887962481784754, 13535915117188663768, 3510429161054597]

noncomputable def topT162 : BT := BT.fork topT160 [7, topDict 1, topDict 2, topDict 366, topDict 561, topDict 702, topDict 735, topDict 1085, topDict 1219] topT161

noncomputable def topT163 : BT := BT.fork topT159 [7, topDict 1, topDict 2, topDict 366, topDict 561, topDict 605, topDict 735, topDict 1085, topDict 1219] topT162

noncomputable def topT164 : BT :=
  packedTree topDict topRaw 11 5 20 [10876022594607741735, 13660458026286226838, 5676729570279441499, 2895215093984882422, 13221204453970663739, 17049949889056009412, 8552999512114991837, 9326662696764667826, 13535915353411865050, 7273520894434568837, 13178339467967567599, 78307426807195]

noncomputable def topT165 : BT :=
  packedTree topDict topRaw 11 5 21 [1652650577147427623, 13660477130300759590, 5696292081160973915, 4408424568929218294, 13221204612884453692, 17050112067021107576, 8713440248841265885, 6444358936434538418, 13535916581772511715, 7273797971364777573, 14412325765876094703, 10049697326166687123, 289]

noncomputable def topT166 : BT := BT.fork topT164 [7, topDict 1, topDict 2, topDict 366, topDict 561, topDict 735, topDict 1077, topDict 1085, topDict 1219] topT165

noncomputable def topT167 : BT :=
  packedTree topDict topRaw 11 5 20 [14556440953926155031, 10049697327039102355, 16053613350784225061, 2851664477789396013, 6347523941674039163, 6610602324695837854, 17748466003516488050, 4380364022464547182, 6680943982218165209, 15991330602618938611, 12860534905327832706, 20663159]

noncomputable def topT168 : BT :=
  packedTree topDict topRaw 11 5 21 [1652650589898111783, 13660490255720816260, 5709591773810649691, 157026520792657654, 13221204714889926973, 17050214871358305360, 15713159832377897693, 8625090283834282961, 14549223219938675339, 11458769171744370126, 6572830645122841885, 11004364440000908471, 3594918076180209]

noncomputable def topT169 : BT := BT.fork topT167 [7, topDict 1, topDict 2, topDict 366, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1266] topT168

noncomputable def topT170 : BT := BT.fork topT166 [7, topDict 1, topDict 2, topDict 366, topDict 561, topDict 735, topDict 1085, topDict 1161, topDict 1219] topT169

noncomputable def topT171 : BT := BT.fork topT163 [7, topDict 1, topDict 2, topDict 366, topDict 561, topDict 735, topDict 799, topDict 1085, topDict 1219] topT170

noncomputable def topT172 : BT :=
  packedTree topDict topRaw 11 5 20 [7725803307242318647, 14174916237981435063, 7362458190714725932, 10875461841664305959, 15967678425220343192, 7417936116506781420, 10875461860268218093, 15679448049068850584, 7274357490105280241, 3680247580036994797, 16019782243143442008, 15973386489573858732, 3680247580053123858, 16031744929653644932, 2766822104492]

noncomputable def topT173 : BT :=
  packedTree topDict topRaw 11 5 21 [12232583408764354327, 13086275004668818843, 10978568163003118171, 12860610552819790710, 17922483693287836534, 17448445888294217167, 8288871121551834980, 13605707758544089073, 6803698647799555032, 3403749486151007212, 1674923514055459830, 49791]

noncomputable def topT174 : BT := BT.fork topT172 [7, topDict 1, topDict 2, topDict 366, topDict 561, topDict 844, topDict 1085, topDict 1219] topT173

noncomputable def topT175 : BT :=
  packedTree topDict topRaw 11 5 20 [10972849966732770087, 11419616358521691770, 16888814796530715116, 9580897197594489465, 14087003716743584057, 7042947674983492764, 17748321146080752658, 4227244933667719558, 17925306350475549657, 1003350100009772266, 12859380443888463347, 13487159]

noncomputable def topT176 : BT :=
  packedTree topDict topRaw 11 5 21 [1760736976727931687, 13660476993667112507, 5680811782075604577, 4409268993884522230, 5879571792680179900, 7042947881947229342, 17748483049167944070, 4393315169928221062, 5819630553571662809, 1440129902290363636, 12860656823588598643, 1581196635168918583]

noncomputable def topT177 : BT := BT.fork topT175 [7, topDict 1, topDict 2, topDict 390, topDict 561, topDict 735, topDict 857, topDict 1085, topDict 1219] topT176

noncomputable def topT178 : BT := BT.fork topT174 [7, topDict 1, topDict 2, topDict 388, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1269] topT177

noncomputable def topT179 : BT :=
  packedTree topDict topRaw 11 5 20 [1783254928358505255, 9048743971285409018, 8919885179636025954, 13791401052626170161, 11214124803115781912, 7133019908600259317, 8795728037476004940, 9911286222772002738, 3447851505262971349, 7272430241176836614, 12534388492925966527, 28762635667]

noncomputable def topT180 : BT :=
  packedTree topDict topRaw 11 5 21 [11006627012189485863, 18272163424579132996, 5695870865128321634, 8444670181869980662, 14266022187943057724, 7133019881474616476, 17748485798618102224, 4397819456750387595, 8414407626401918937, 1705983043568624884, 3680311351726846835, 17697936055265435268, 1351173730]

noncomputable def topT181 : BT := BT.fork topT179 [7, topDict 1, topDict 2, topDict 395, topDict 561, topDict 735, topDict 1071, topDict 1085, topDict 1219] topT180

noncomputable def topT182 : BT :=
  packedTree topDict topRaw 11 5 20 [1810276523438734119, 5516824276145823370, 452569128859741910, 8062274429716735905, 13236770143448306585, 14542019391552120204, 4973763552141718238, 1832794523655961383, 11425247988978343183, 7090281630306348524, 10877968450814718581, 5761]

noncomputable def topT183 : BT :=
  packedTree topDict topRaw 11 5 21 [11056166603124865831, 13660459333298462231, 5672016238809038437, 3977486379462006518, 14662356506001529147, 17050098883618992588, 8795641937157198637, 1843931917599946674, 16198175893055522278, 3309194058428015859, 12860669088696095315, 2970571413863746743]

noncomputable def topT184 : BT := BT.fork topT182 [7, topDict 1, topDict 2, topDict 406, topDict 561, topDict 732, topDict 735, topDict 1085, topDict 1219] topT183

noncomputable def topT185 : BT := BT.fork topT181 [7, topDict 1, topDict 2, topDict 401, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT184

noncomputable def topT186 : BT := BT.fork topT178 [7, topDict 1, topDict 2, topDict 393, topDict 561, topDict 735, topDict 1085, topDict 1219] topT185

noncomputable def topT187 : BT := BT.fork topT171 [7, topDict 1, topDict 2, topDict 366, topDict 561, topDict 808, topDict 1085, topDict 1219] topT186

noncomputable def topT188 : BT := BT.fork topT156 [7, topDict 1, topDict 2, topDict 366, topDict 441, topDict 561, topDict 735, topDict 1085] topT187

noncomputable def topT189 : BT := BT.fork topT125 [7, topDict 1, topDict 2, topDict 252, topDict 413, topDict 561, topDict 1085, topDict 1180, topDict 1219] topT188

noncomputable def topT190 : BT := BT.fork topT62 [6, topDict 2, topDict 561, topDict 735, topDict 939, topDict 978, topDict 1085, topDict 1219] topT189

noncomputable def topT191 : BT :=
  packedTree topDict topRaw 11 5 20 [11074181008412506919, 13802346017597464206, 5712648733493456486, 2824705595381226230, 10635742976464965115, 14541243250226390717, 4973794475952649135, 11078684610120252199, 931948749653827214, 13531586668206640935, 7198243238195]

noncomputable def topT192 : BT :=
  packedTree topDict topRaw 11 5 20 [17398377313189920535, 15239925182052552071, 14253224255070010460, 8645887503919167679, 1673720330324013427, 8066355529978275839, 6695585008752510414, 18430364236429634044, 58]

noncomputable def topT193 : BT := BT.fork topT191 [7, topDict 1, topDict 2, topDict 413, topDict 422, topDict 561, topDict 735, topDict 1085, topDict 1219] topT192

noncomputable def topT194 : BT :=
  packedTree topDict topRaw 11 5 20 [17398454279004618519, 17041365058233683662, 14253567302702726236, 13689919153146117183, 1674529570895163763, 2878208956815963007, 6698681233544562127, 13818678973916501500, 61]

noncomputable def topT195 : BT :=
  packedTree topDict topRaw 11 5 21 [17470555853508149015, 17922620067090812795, 18202887920940279739, 8550220745585677278, 4175397807887191538, 14193726615049455481, 16716338212801275123, 17653598759841395315, 18045685409334409529, 18203055048016325828, 475267438344098792]

noncomputable def topT196 : BT := BT.fork topT194 [7, topDict 1, topDict 2, topDict 413, topDict 494, topDict 561, topDict 735, topDict 1085, topDict 1219] topT195

noncomputable def topT197 : BT := BT.fork topT193 [7, topDict 1, topDict 2, topDict 413, topDict 472, topDict 561, topDict 735, topDict 1085, topDict 1219] topT196

noncomputable def topT198 : BT :=
  packedTree topDict topRaw 11 5 20 [17470569047647977239, 16492732546057113510, 9789551510743325641, 8354736260027193159, 18381229517773455345, 14985711765650431228, 18184689217219575749, 18315801378916824063, 11546918179841817090, 260]

noncomputable def topT199 : BT :=
  packedTree topDict topRaw 11 5 21 [8009544908723762999, 17839778951353676035, 15837418400238932096, 1701982538701687360, 3959354634419373183, 14830619697397835536, 4701135582874059053, 13496236710253148708, 2862385585531135673, 16494601881849906440, 14867529146056614039, 2858107351607705483]

noncomputable def topT200 : BT := BT.fork topT198 [7, topDict 1, topDict 2, topDict 413, topDict 515, topDict 561, topDict 735, topDict 1085, topDict 1219] topT199

noncomputable def topT201 : BT :=
  packedTree topDict topRaw 11 5 20 [13025556624633626391, 8616427410901737082, 5701997267682468994, 5350623570431183326, 357797935656188219, 18185058247363586289, 4737722832307450901, 17398558732610600727, 648262445206720631, 9768482905690078301, 0]

noncomputable def topT202 : BT :=
  packedTree topDict topRaw 11 5 21 [11665501559370678039, 17922660749009059723, 9617317850849142863, 16019095039270615352, 17809276917763432983, 11318709073415906571, 17043586452001404892, 2012597544988668536, 1107647559233419578, 18185107181167505817, 315632682955837]

noncomputable def topT203 : BT := BT.fork topT201 [7, topDict 1, topDict 2, topDict 413, topDict 531, topDict 561, topDict 735, topDict 1085, topDict 1219] topT202

noncomputable def topT204 : BT := BT.fork topT200 [7, topDict 1, topDict 2, topDict 413, topDict 521, topDict 561, topDict 735, topDict 1158, topDict 1219] topT203

noncomputable def topT205 : BT := BT.fork topT197 [7, topDict 1, topDict 2, topDict 413, topDict 500, topDict 561, topDict 852, topDict 1085, topDict 1219] topT204

noncomputable def topT206 : BT :=
  packedTree topDict topRaw 11 5 20 [11841157338001145623, 5834116958417041299, 15837427789798985420, 1687029599323331651, 17830441692878934143, 11527167901415942800, 3353281266511241960, 9792207246400824318, 5148305219513121442, 6045290726328849]

noncomputable def topT207 : BT :=
  packedTree topDict topRaw 11 5 20 [11713551408217487143, 4292965103879101851, 5668995398257441930, 15872125214469531886, 1474690859074304314, 15897051524113952101, 8756838513955296337, 5343782981629724530, 11797386508768233956, 5898763867941430504, 8248864479745658708, 21107015]

noncomputable def topT208 : BT := BT.fork topT206 [7, topDict 1, topDict 2, topDict 413, topDict 552, topDict 689, topDict 735, topDict 1085, topDict 1219] topT207

noncomputable def topT209 : BT :=
  packedTree topDict topRaw 11 5 20 [11711301815413143335, 11426373939202651770, 4218249507058766300, 2949381930749227642, 17923330658399807802, 17615403480240285875, 18315730097302327010, 8586011984203954733, 11408078409313842454, 4218601350783851484, 3602368712749838970, 2]

noncomputable def topT210 : BT :=
  packedTree topDict topRaw 11 5 21 [17470711984161718039, 15675396283891388814, 16779278327151472585, 8391890962642836964, 18381238605924388849, 15134330555601804573, 18184725501103833029, 5251133196538573957, 17398682977426407191, 4671]

noncomputable def topT211 : BT := BT.fork topT209 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 561, topDict 735, topDict 1085, topDict 1269] topT210

noncomputable def topT212 : BT := BT.fork topT208 [7, topDict 1, topDict 2, topDict 413, topDict 552, topDict 735, topDict 1085, topDict 1219, topDict 1309] topT211

noncomputable def topT213 : BT :=
  packedTree topDict topRaw 11 5 20 [17398700569612844823, 2629846310777639511, 14254551365624265821, 11239961194227255807, 1678435036254695796, 10948660442546645759, 6714162357496432082, 9206996769420129276, 75]

noncomputable def topT214 : BT :=
  packedTree topDict topRaw 11 5 21 [17398746749101899543, 3350422261894337271, 14254737183092112477, 14266380188917386399, 1679314645567926644, 3959355467643041407, 13256550493333701139, 17292800590887118057, 22447379539030388]

noncomputable def topT215 : BT := BT.fork topT213 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 604, topDict 735, topDict 1085, topDict 1219] topT214

noncomputable def topT216 : BT :=
  packedTree topDict topRaw 11 5 20 [12128161861099446055, 17922779496266629003, 11583130321362807291, 16350925346357050926, 10844191414733744271, 5187890937241921450, 14255220968214363229, 3295681983498638207, 718325658821]

noncomputable def topT217 : BT :=
  packedTree topDict topRaw 11 5 21 [17398905078778625815, 5692294103023605031, 14255352909613104221, 16351661317803169151, 12816768086955502255, 6340812459028633994, 4419592482801450077, 16495220854342417967, 13025927158999952157, 11337611]

noncomputable def topT218 : BT := BT.fork topT216 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 669, topDict 735, topDict 1085, topDict 1219] topT217

noncomputable def topT219 : BT := BT.fork topT215 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 638, topDict 735, topDict 1085, topDict 1219] topT218

noncomputable def topT220 : BT := BT.fork topT212 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 584, topDict 735, topDict 1085, topDict 1219] topT219

noncomputable def topT221 : BT := BT.fork topT205 [7, topDict 1, topDict 2, topDict 413, topDict 542, topDict 561, topDict 789, topDict 1085, topDict 1219] topT220

noncomputable def topT222 : BT :=
  packedTree topDict topRaw 11 5 20 [12389370630831566631, 15411301952829454227, 18184795320093155269, 9101436566549722489, 4391387661620193982, 6728939794288278393, 18430372379687748604, 8471266902105069399, 9157885947962341361, 356]

noncomputable def topT223 : BT :=
  packedTree topDict topRaw 11 5 20 [3232991813097254695, 15445078934453771908, 18184804116186349509, 18315925651329283481, 3245939655492287184, 1623251302789963326, 2002371902166683431, 1702654518547401818, 10948661542058289919, 1524614614]

noncomputable def topT224 : BT := BT.fork topT222 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 713, topDict 735, topDict 1085, topDict 1219] topT223

noncomputable def topT225 : BT :=
  packedTree topDict topRaw 11 5 20 [15025613354468081431, 16736176515065462667, 18202825111765712837, 8795731521585501616, 18381260871035185137, 15494618531126599022, 16969555411409301449, 18315780966895722466, 3350646149147572965]

noncomputable def topT226 : BT :=
  packedTree topDict topRaw 11 5 21 [17399059010408906519, 8430482717267056487, 14255986228319878237, 16283993126922051167, 1684275642107425141, 13830965612813057407, 6736821093469767127, 16124531535137604604, 6475945823]

noncomputable def topT227 : BT := BT.fork topT225 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 745, topDict 1085, topDict 1219] topT226

noncomputable def topT228 : BT := BT.fork topT224 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 727, topDict 735, topDict 1085, topDict 1219] topT227

noncomputable def topT229 : BT :=
  packedTree topDict topRaw 11 5 20 [17399118384037625623, 9403260251274598463, 14256223722835016797, 1728359189242667455, 1685120067051188598, 9795740570027395583, 6741606168124179928, 16124532359771339260, 99]

noncomputable def topT230 : BT :=
  packedTree topDict topRaw 11 5 21 [17399175558643154711, 10376037785282140431, 14256452421257002077, 5475354135049495807, 1686105229483307382, 7489897792741939071, 6744139442973296089, 9207004328562682876, 6903764838]

noncomputable def topT231 : BT := BT.fork topT229 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 799, topDict 1085, topDict 1219] topT230

noncomputable def topT232 : BT :=
  packedTree topDict topRaw 11 5 20 [17399232733248618263, 17923470439486183879, 14879765297990135007, 16351730188880576046, 5259692888916997119, 10066776495325182139, 3744949008040120639, 5679742318076224237, 665537662]

noncomputable def topT233 : BT :=
  packedTree topDict topRaw 11 5 21 [17399281111760961303, 12105420067962215055, 14256874633728359517, 12392883265769794303, 1687688526252470646, 14695939058058505727, 8356635120956816730, 3375517790004830957, 14963544121342]

noncomputable def topT234 : BT := BT.fork topT232 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 847, topDict 1085, topDict 1219] topT233

noncomputable def topT235 : BT := BT.fork topT231 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 823, topDict 1085, topDict 1219] topT234

noncomputable def topT236 : BT := BT.fork topT228 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 772, topDict 1085, topDict 1219] topT235

noncomputable def topT237 : BT :=
  packedTree topDict topRaw 11 5 20 [13172996971978800935, 17923034582968074123, 15762470837839654303, 16351932499023101486, 3602368480521467615, 1720137099568412988, 18185116119262884302, 9691682496100530273, 2370531468345111]

noncomputable def topT238 : BT :=
  packedTree topDict topRaw 11 5 20 [14091731295962840871, 16266985885022412691, 12961953048171044805, 13826882594091771811, 13563151230867311555, 4578969156102191096, 17364746275668242192, 18315877449042501602, 4931409641976937540]

noncomputable def topT239 : BT := BT.fork topT237 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1078, topDict 1085, topDict 1219] topT238

noncomputable def topT240 : BT :=
  packedTree topDict topRaw 11 5 20 [17399826469536497431, 2593817788099715663, 14259056064830372958, 11239962295886383647, 1696449435033137528, 11525125592896645887, 6786360690096457186, 11512857370820130300, 139]

noncomputable def topT241 : BT :=
  packedTree topDict topRaw 11 5 21 [17399877047072096023, 3386451334328083199, 14259249578879745118, 14554611668875709663, 1697258675602715000, 5760518258840974847, 6788753227446732259, 18430387223094944764, 9554565005]

noncomputable def topT242 : BT := BT.fork topT240 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1117, topDict 1219] topT241

noncomputable def topT243 : BT := BT.fork topT239 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1095, topDict 1219] topT242

noncomputable def topT244 : BT :=
  packedTree topDict topRaw 11 5 20 [17399921027537862423, 4179084880556450735, 2143585670318062750, 16353106777459064367, 9439033679198013327, 10072300441825441980, 1727337723597889407, 3395995094863569650, 296702]

noncomputable def topT245 : BT :=
  packedTree topDict topRaw 11 5 21 [17399965008003628823, 4899660831673148495, 4423744238770322526, 16353194738390597167, 10880185581431408847, 10072634693365266620, 6050793451772912767, 3397543207258546930, 20272123779070]

noncomputable def topT246 : BT := BT.fork topT244 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1159, topDict 1219] topT245

noncomputable def topT247 : BT :=
  packedTree topDict topRaw 11 5 20 [17400015585539260183, 5656265580882552063, 14259812528841555038, 16353650318500140191, 12537510268999813695, 10073056905836624060, 14121244082805090943, 3399020950908297970, 307710]

noncomputable def topT248 : BT :=
  packedTree topDict topRaw 11 5 21 [17400061765028544279, 6448899126574048679, 14259997246797773918, 8213543573926680415, 8062273635949211769, 13602276253213101004, 4578978295792739320, 17522372264975019827, 5038050]

noncomputable def topT249 : BT := BT.fork topT247 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1202, topDict 1219] topT248

noncomputable def topT250 : BT := BT.fork topT246 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1180, topDict 1219] topT249

noncomputable def topT251 : BT := BT.fork topT243 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1139, topDict 1219] topT250

noncomputable def topT252 : BT := BT.fork topT236 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 871, topDict 1085, topDict 1219] topT251

noncomputable def topT253 : BT := BT.fork topT221 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 692, topDict 735, topDict 1085, topDict 1219] topT252

noncomputable def topT254 : BT :=
  packedTree topDict topRaw 11 5 20 [17400125536703676183, 7493734255693260431, 14260252333499219038, 12392884090403527423, 1701269694080086393, 16136812788145090431, 6805641726288446950, 13818705087318050300, 156]

noncomputable def topT255 : BT :=
  packedTree topDict topRaw 11 5 20 [17400176114239307543, 8322396599477462855, 14260454643641744478, 15707533465540337119, 1702043750278099321, 10372205445499484799, 6808597213590046183, 6901176815591223804, 159]

noncomputable def topT256 : BT := BT.fork topT254 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1254] topT255

noncomputable def topT257 : BT :=
  packedTree topDict topRaw 11 5 20 [17400222293728427799, 9079001348149995503, 14260639361597963358, 287208386520916159, 1702817806476112250, 5184058872337171839, 6811693438380000744, 2289491553078091260, 162]

noncomputable def topT258 : BT :=
  packedTree topDict topRaw 11 5 21 [17400286065403723543, 9871634894378363039, 14260832875647335518, 4466548902997763103, 1703802968908755322, 2301755342748291839, 11426616419098281449, 3407746675301258492, 45338662505622014]

noncomputable def topT259 : BT := BT.fork topT257 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1297] topT258

noncomputable def topT260 : BT := BT.fork topT256 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1275] topT259

noncomputable def topT261 : BT :=
  packedTree topDict topRaw 11 5 20 [14904633227933826855, 7420791415933525626, 5749381231930134331, 1703402557969070237, 10075073418918525631, 14548787291629763679, 11705935122913402639, 5717289989171756839, 3428314475239612032, 5712642567464109843, 9910936007806351486, 4]

noncomputable def topT262 : BT :=
  packedTree topDict topRaw 11 5 21 [14396850165203398439, 16372257527655165843, 15121672736932091849, 11233369616562464656, 10649386998959067208, 4762344342121291631, 11604645362951118383, 12672534435728420647, 15689146776307414923, 891564546381306825, 10224563743789885345, 137138]

noncomputable def topT263 : BT := BT.fork topT261 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1118, topDict 1142, topDict 1219] topT262

noncomputable def topT264 : BT :=
  packedTree topDict topRaw 11 5 20 [3669840994001022759, 13228145805899898500, 13531585454133392074, 2839005781628356709, 11219343965782644975, 14733407103349931165, 16019067314451412700, 4355937671573648177, 2709178128922363769, 7186722879086388466, 3593396603514188406, 10091]

noncomputable def topT265 : BT :=
  packedTree topDict topRaw 11 5 21 [14539431302901624599, 1841675904427521939, 18143287399380045634, 2839955931473335398, 11976230178154194031, 15183767192520866973, 16019054948569479262, 4276565438992429900, 17700957600491582329, 11077832639335228656, 5538951628593754742, 1340758259524683]

noncomputable def topT266 : BT := BT.fork topT264 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 817, topDict 1085, topDict 1219, topDict 1272] topT265

noncomputable def topT267 : BT := BT.fork topT263 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 808, topDict 1085, topDict 1219] topT266

noncomputable def topT268 : BT := BT.fork topT260 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1239, topDict 1272] topT267

noncomputable def topT269 : BT :=
  packedTree topDict topRaw 11 5 20 [13028321027000102695, 4004772670674345614, 5709256350823475923, 606186916351266014, 12281078223548676413, 13591435642283553421, 8744050351911089843, 16445419945860394738, 3132460934186650084, 17130741176013284593, 17472059020567366088, 21111790]

noncomputable def topT270 : BT :=
  packedTree topDict topRaw 11 5 20 [14541530507235979047, 8616452378083499601, 5703567134063933730, 617903312194542814, 6541986316936247485, 2825889790635392158, 16019090728197192071, 4397927333443988636, 11407599265884828537, 1236510311956694972, 12456445580488929914, 4]

noncomputable def topT271 : BT := BT.fork topT269 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 1085, topDict 1154, topDict 1180, topDict 1219] topT270

noncomputable def topT272 : BT :=
  packedTree topDict topRaw 11 5 20 [11889191794964264743, 13514125817161751980, 13675717125226778253, 1702089027047164232, 10647342097920511607, 4473463604760450875, 3773675537154111055, 3107172471772069149, 14810001008417857089, 16621617155870645961, 1785698]

noncomputable def topT273 : BT :=
  packedTree topDict topRaw 11 5 21 [11213792558744140583, 9048751188373970200, 4524373489510216302, 2828584818189147703, 6384872152512388347, 7961682047829011613, 17748417635071194492, 4244421916633971129, 7267960045133293529, 8353224702669317357, 12860178744091068259, 2574293129558445519]

noncomputable def topT274 : BT := BT.fork topT272 [7, topDict 1, topDict 2, topDict 438, topDict 561, topDict 735, topDict 1085, topDict 1219] topT273

noncomputable def topT275 : BT := BT.fork topT271 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 1085, topDict 1201, topDict 1219, topDict 1288] topT274

noncomputable def topT276 : BT :=
  packedTree topDict topRaw 11 5 20 [14952922647881612055, 16508430376632221067, 12026820183939563209, 11485572186274211741, 10651527088552449307, 2471921708606451325, 4178999423225427535, 18093043171378936950, 18272145422760582372, 5664912053663771771, 8087971017359749110, 2]

noncomputable def topT277 : BT :=
  packedTree topDict topRaw 11 5 21 [11479504932399446823, 4437073624421932347, 5664912122383227005, 8088076570478638326, 18049063151471679802, 17591407174870297176, 17587661130352836452, 5707033626059576232, 11930096652514002832, 4701416975304881742, 4392508031151749751, 4685145658683303897, 3713373436733162]

noncomputable def topT278 : BT := BT.fork topT276 [7, topDict 1, topDict 2, topDict 497, topDict 561, topDict 631, topDict 735, topDict 1085, topDict 1219] topT277

noncomputable def topT279 : BT :=
  packedTree topDict topRaw 11 5 20 [12174423779147774743, 5809558261128887699, 16053596208043019948, 2832210543681107779, 4297312987730483451, 10753905044878126237, 5686256157915412014, 2747025253320588071, 4437079057287126347, 18359437901344120988, 10736759371597]

noncomputable def topT280 : BT :=
  packedTree topDict topRaw 11 5 21 [12069476516270701351, 18272136219585191279, 18359437970063552157, 2834956453712416846, 12441052567146675195, 11384417832032791709, 17748458342502791290, 4362104570300887671, 11329925366193709017, 17338292951640764396, 8644183656379691641, 1404415630763882]

noncomputable def topT281 : BT := BT.fork topT279 [7, topDict 1, topDict 2, topDict 561, topDict 625, topDict 735, topDict 1085, topDict 1219] topT280

noncomputable def topT282 : BT := BT.fork topT278 [7, topDict 1, topDict 2, topDict 531, topDict 561, topDict 662, topDict 735, topDict 1085, topDict 1219] topT281

noncomputable def topT283 : BT := BT.fork topT275 [7, topDict 1, topDict 2, topDict 441, topDict 561, topDict 735, topDict 1085, topDict 1161, topDict 1219] topT282

noncomputable def topT284 : BT := BT.fork topT268 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 844, topDict 1085, topDict 1219, topDict 1261] topT283

noncomputable def topT285 : BT :=
  packedTree topDict topRaw 11 5 20 [14367916491213929239, 6034738263034295699, 9136088691275878215, 2833549422426273617, 10640017327887566843, 14543389496837972925, 6325969615149028062, 2985716037465111335, 13660452332501769547, 5679906334250021541, 7373200498481600246, 3]

noncomputable def topT286 : BT :=
  packedTree topDict topRaw 11 5 20 [12209085914957970215, 6104544052360101267, 16053610263373827855, 2851106613077254994, 8550487846917852027, 11942864292131237022, 8524977459097139696, 4403767127461833366, 3552050549061475289, 5091668558145872621, 12175005631114097273, 6586]

noncomputable def topT287 : BT := BT.fork topT285 [7, topDict 1, topDict 2, topDict 561, topDict 662, topDict 735, topDict 1071, topDict 1085, topDict 1219] topT286

noncomputable def topT288 : BT :=
  packedTree topDict topRaw 11 5 20 [12299160075189680935, 9048795314331098681, 5700876838490238634, 3554851701913201398, 6155056621531158843, 17050130293788568773, 8708462484823094627, 9994039866433048498, 14400606353695361497, 7273833849374084330, 14331971257094482719, 40310177171]

noncomputable def topT289 : BT :=
  packedTree topDict topRaw 11 5 21 [9437192896289758503, 8474577474682134026, 7110187189430283948, 3421133709057708662, 16806288170697744240, 17317492843203117447, 5852344831665643428, 4598588481952715713, 8028013871874656707, 11885092110567177666, 13930095393451216158, 5084373179073592979, 261]

noncomputable def topT290 : BT := BT.fork topT288 [7, topDict 1, topDict 2, topDict 561, topDict 689, topDict 817, topDict 1085, topDict 1219] topT289

noncomputable def topT291 : BT := BT.fork topT287 [7, topDict 1, topDict 2, topDict 561, topDict 680, topDict 735, topDict 1085, topDict 1142, topDict 1219] topT290

noncomputable def topT292 : BT :=
  packedTree topDict topRaw 11 5 20 [1283425769465380135, 4509160209758068223, 5694035162283105343, 17158607145443851506, 10338355442039384379, 17317623135331149240, 2489915128432172964, 10363477815684142016, 5611671099102135625, 2972175505801750750, 18241689850198178837, 143999669107685540]

noncomputable def topT293 : BT :=
  packedTree topDict topRaw 11 5 21 [10875952238954183975, 11388091160408153610, 314054140845284852, 7994539152294515320, 16806331265460068345, 17317694053831223231, 16434748424741396388, 12092860047634109375, 5611584044410013007, 4674536167509475645, 18241692474423196693, 15998088383854299396, 2726252778228]

noncomputable def topT294 : BT := BT.fork topT292 [7, topDict 1, topDict 366, topDict 413, topDict 561, topDict 735, topDict 1026, topDict 1085, topDict 1219] topT293

noncomputable def topT295 : BT :=
  packedTree topDict topRaw 11 5 20 [2445354474816699687, 8834867661544660489, 10989476452079512194, 15165896517443895638, 16188917812348047607, 12140553664771538761, 18421112625208043394, 10646709226302212781, 168313044427517886, 7727976714878384719, 18241692496099359765, 69198951765403]

noncomputable def topT296 : BT :=
  packedTree topDict topRaw 11 5 21 [13848466534051708199, 16736491095654907531, 17347304451722886981, 8659019100485320610, 9018318887587962833, 11391786398990226952, 3100023091589819380, 2847048238473138552, 791832560334793020, 17626591143538258470, 668509110890911787]

noncomputable def topT297 : BT := BT.fork topT295 [7, topDict 1, topDict 413, topDict 561, topDict 735, topDict 1013, topDict 1085, topDict 1219] topT296

noncomputable def topT298 : BT := BT.fork topT294 [7, topDict 1, topDict 413, topDict 521, topDict 561, topDict 844, topDict 1045, topDict 1085, topDict 1219] topT297

noncomputable def topT299 : BT := BT.fork topT291 [7, topDict 1, topDict 217, topDict 413, topDict 561, topDict 735, topDict 1045, topDict 1085, topDict 1219] topT298

noncomputable def topT300 : BT :=
  packedTree topDict topRaw 11 5 20 [4710665087388904743, 9118606412169387644, 13783801108486573829, 2854631630444492162, 10250579388952611581, 386909141847504030, 17460136898283600363, 3176516848030100118, 5323442321868344801, 7935553586243928766, 171071836339551783, 61436805553599]

noncomputable def topT301 : BT :=
  packedTree topDict topRaw 11 5 21 [9437228071803477543, 16074394974996176349, 5683403641025143307, 12323519330772332540, 3530302511867425083, 17914718447456284100, 18180498703334838467, 4299543701931022433, 17020930549631518705, 16138822839445472494, 7925295324267788560, 60121537880]

noncomputable def topT302 : BT := BT.fork topT300 [7, topDict 2, topDict 47, topDict 413, topDict 561, topDict 735, topDict 894, topDict 1085, topDict 1219] topT301

noncomputable def topT303 : BT :=
  packedTree topDict topRaw 11 5 20 [9925305683168263719, 18380239774540144072, 5682492558202577446, 13480258339720436700, 5615469139369390395, 17914709680320737004, 8608125440981799331, 9858920882872160098, 5165975922355964379, 14190214048475739491, 13524789036351589903, 30639341331]

noncomputable def topT304 : BT :=
  packedTree topDict topRaw 11 5 21 [10362577057276132903, 4545177736782061021, 5686577278259525183, 10457251174738885876, 10195629977604190523, 17914695418915384860, 1338211741455790645, 1421117525973605305, 16449652598823601983, 2584936291420273742, 18313730948877859725, 4951446240860445840, 1952366707950]

noncomputable def topT305 : BT := BT.fork topT303 [7, topDict 2, topDict 252, topDict 413, topDict 561, topDict 735, topDict 939, topDict 1085, topDict 1219] topT304

noncomputable def topT306 : BT := BT.fork topT302 [7, topDict 2, topDict 155, topDict 413, topDict 561, topDict 735, topDict 881, topDict 1085, topDict 1219] topT305

noncomputable def topT307 : BT :=
  packedTree topDict topRaw 11 5 20 [10529212444727934503, 11375408898953346504, 2470364118326068216, 7167235455338914679, 14524076326654331151, 4578432978006068970, 2843852499616237350, 13192291558909060350, 17914695432068722264, 8587328470600364679, 12775019233889898466, 2878147131514784220, 30565]

noncomputable def topT308 : BT :=
  packedTree topDict topRaw 11 5 21 [10876128153092717095, 13768551976486346205, 5684750335536994907, 10821551262858309372, 13220940617350893883, 7480680716606859300, 18430117554010335093, 1421188305707192862, 16918747964820052925, 3728850602417847374, 18313734948566154155, 11373171255351897335, 984867832]

noncomputable def topT309 : BT := BT.fork topT307 [7, topDict 2, topDict 329, topDict 561, topDict 735, topDict 913, topDict 1085, topDict 1219] topT308

noncomputable def topT310 : BT :=
  packedTree topDict topRaw 11 5 20 [11479610504574598695, 4545181249797922269, 5684052524684223101, 12051245067363022076, 18047673538425385275, 1057495363809300140, 11512588527627806625, 15970296527526414496, 9349213048345065629, 18180717855184680814, 4299602010407025161, 17079055132308023281, 14]

noncomputable def topT311 : BT :=
  packedTree topDict topRaw 11 5 21 [11659754490475544103, 15989814646615367133, 1367086431197205432, 13570524322031385524, 15057752882055282451, 16107648028050738921, 2843293621291814211, 14457434159467805694, 9781558612575770781, 18180731329570830198, 4299625100151183921, 17098899118126450673, 2051570386158]

noncomputable def topT312 : BT := BT.fork topT310 [7, topDict 2, topDict 413, topDict 521, topDict 561, topDict 735, topDict 955, topDict 1085, topDict 1269] topT311

noncomputable def topT313 : BT := BT.fork topT309 [7, topDict 2, topDict 413, topDict 500, topDict 561, topDict 735, topDict 903, topDict 1085, topDict 1219] topT312

noncomputable def topT314 : BT := BT.fork topT306 [7, topDict 2, topDict 289, topDict 413, topDict 561, topDict 735, topDict 913, topDict 1085, topDict 1219] topT313

noncomputable def topT315 : BT := BT.fork topT299 [7, topDict 1, topDict 413, topDict 561, topDict 735, topDict 1045, topDict 1085, topDict 1218, topDict 1219] topT314

noncomputable def topT316 : BT := BT.fork topT284 [7, topDict 1, topDict 2, topDict 561, topDict 631, topDict 735, topDict 1085, topDict 1219, topDict 1288] topT315

noncomputable def topT317 : BT := BT.fork topT253 [7, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1231] topT316

noncomputable def topT318 : BT :=
  packedTree topDict topRaw 11 5 20 [12389337630383832615, 13768553774232149461, 5684762843555526317, 10473085241686933244, 7529499010126836027, 17914718623281507909, 8584650335152944545, 6548229799164706786, 6913372398490192349, 14190540730130723372, 13454064050406798207, 32058326803]

noncomputable def topT319 : BT :=
  packedTree topDict topRaw 11 5 20 [13227007158262332967, 9156868860752207502, 3378925469338916566, 10359666485852076284, 17861688507603208376, 11946077456959505883, 2591995101041378543, 10519369568626653463, 17382882402133204595, 17347242333611470407, 9583534020]

noncomputable def topT320 : BT := BT.fork topT318 [7, topDict 2, topDict 413, topDict 561, topDict 735, topDict 857, topDict 913, topDict 1085, topDict 1219] topT319

noncomputable def topT321 : BT :=
  packedTree topDict topRaw 11 5 20 [4116225138667093543, 9156886660975730291, 5702221851254146788, 2842404159147971068, 8951220665145477374, 16464900541783472286, 18180726981587532334, 9090360677219785634, 18380239355964865995, 3380757874186099946, 34567202220517372]

noncomputable def topT322 : BT :=
  packedTree topDict topRaw 11 5 21 [13456690762613128743, 18380249833890422340, 5690752639306325738, 8535868898961763324, 6934065428829302972, 16933274883169187998, 8466637409442953606, 18313781295155592456, 11425274637491358165, 6840403869631469560, 13041385408787112568, 511093104091]

noncomputable def topT323 : BT := BT.fork topT321 [7, topDict 2, topDict 413, topDict 561, topDict 735, topDict 939, topDict 998, topDict 1085, topDict 1219] topT322

noncomputable def topT324 : BT := BT.fork topT320 [7, topDict 2, topDict 413, topDict 561, topDict 735, topDict 913, topDict 1085, topDict 1161, topDict 1219] topT323

noncomputable def topT325 : BT :=
  packedTree topDict topRaw 11 5 20 [14111879867072904727, 11376060187693481747, 9190120450447658739, 2845587700763602807, 4952763067827871230, 17221505247243401374, 18180822916795627896, 4390296601414314939, 16275444074401427441, 8644833734710248691, 16319416599840018903, 18718223]

noncomputable def topT326 : BT :=
  packedTree topDict topRaw 11 4 10 [13573782130539427367, 16001255912068185875, 7868757480895249289, 2217159948254979959, 1421649515938441017, 127725307]

noncomputable def topT327 : BT :=
  packedTree topDict topRaw 11 4 11 [11479471966113233447, 12482745955028785621, 1434640868106487022, 12205902780957703092, 9012751750409002461, 5687717264585335468, 15453396827008383988, 3]

noncomputable def topT328 : BT := BT.fork topT326 [7, topDict 2, topDict 413, topDict 735, topDict 955, topDict 1085, topDict 1161, topDict 1219] topT327

noncomputable def topT329 : BT := BT.fork topT325 [7, topDict 2, topDict 413, topDict 561, topDict 735, topDict 961, topDict 1085, topDict 1219] topT328

noncomputable def topT330 : BT :=
  packedTree topDict topRaw 11 4 10 [9225594156364095272, 9087069254568680471, 13979243149341980290, 71582655481115264, 17960525738722068104, 235313592303575043]

noncomputable def topT331 : BT :=
  packedTree topDict topRaw 11 4 10 [12862282719224659736, 567454645316681735, 11251049570582474, 9235752960770793445, 7879311885369330]

noncomputable def topT332 : BT := BT.fork topT330 [8, topDict 0, topDict 1, topDict 2, topDict 252, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT331

noncomputable def topT333 : BT :=
  packedTree topDict topRaw 11 4 10 [9380968340154154792, 18416348007197614103, 3462073133061233158, 2883958131266691838, 10088731543837873215, 2623]

noncomputable def topT334 : BT :=
  packedTree topDict topRaw 11 4 11 [198126504278204200, 13932996505348276116, 17278624536073228299, 2885717465835253509, 3495628823737931775, 855565223558380704, 310]

noncomputable def topT335 : BT := BT.fork topT333 [8, topDict 1, topDict 2, topDict 43, topDict 47, topDict 413, topDict 561, topDict 735, topDict 1085] topT334

noncomputable def topT336 : BT := BT.fork topT332 [8, topDict 1, topDict 2, topDict 27, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1261] topT335

noncomputable def topT337 : BT := BT.fork topT329 [7, topDict 413, topDict 521, topDict 561, topDict 735, topDict 955, topDict 1045, topDict 1085, topDict 1219] topT336

noncomputable def topT338 : BT := BT.fork topT324 [7, topDict 2, topDict 413, topDict 561, topDict 735, topDict 955, topDict 955, topDict 1085, topDict 1219] topT337

noncomputable def topT339 : BT :=
  packedTree topDict topRaw 11 4 10 [9437263346368247592, 15534051667832774760, 5779316220281042443, 18160183623901786110, 1711130499193239872, 138551339844592]

noncomputable def topT340 : BT :=
  packedTree topDict topRaw 11 4 10 [9437263354421313320, 16110521628550275224, 5787760471729914379, 7928005270566350846, 1711130560396523841, 201223502628280]

noncomputable def topT341 : BT := BT.fork topT339 [8, topDict 1, topDict 2, topDict 47, topDict 289, topDict 413, topDict 561, topDict 735, topDict 1085] topT340

noncomputable def topT342 : BT :=
  packedTree topDict topRaw 11 4 10 [9437263365896929064, 16110530149765390556, 5799793526984358411, 2163398847115046910, 1711130643611515202, 297980534261796]

noncomputable def topT343 : BT :=
  packedTree topDict topRaw 11 4 10 [213891341725728552, 16110540320247947550, 5813093219634012683, 14989650585934901246, 1711130740785150274, 395837069134584]

noncomputable def topT344 : BT := BT.fork topT342 [8, topDict 1, topDict 2, topDict 47, topDict 413, topDict 561, topDict 561, topDict 735, topDict 1085] topT343

noncomputable def topT345 : BT := BT.fork topT341 [8, topDict 1, topDict 2, topDict 47, topDict 413, topDict 413, topDict 561, topDict 735, topDict 1085] topT344

noncomputable def topT346 : BT :=
  packedTree topDict topRaw 11 4 10 [9437263387573092136, 16110552277436899699, 5822522631353908747, 3388377945918156798, 1711130824000141636, 588801359809892]

noncomputable def topT347 : BT :=
  packedTree topDict topRaw 11 4 10 [9439515208794488616, 16108324529423295006, 17278660441999822859, 2923153642033005573, 4252242357508118463, 318639111330]

noncomputable def topT348 : BT := BT.fork topT346 [8, topDict 1, topDict 2, topDict 47, topDict 413, topDict 561, topDict 735, topDict 1085] topT347

noncomputable def topT349 : BT :=
  packedTree topDict topRaw 11 4 10 [9439515218592399144, 13943129604542456417, 18431588131359576360, 2926672070651997445, 10269051459717306367, 341456125090]

noncomputable def topT350 : BT :=
  packedTree topDict topRaw 11 4 11 [213891375146172200, 16110591722399769237, 5795641787184451595, 2884520128081833846, 10089030611292659583, 10045447440699903]

noncomputable def topT351 : BT := BT.fork topT349 [8, topDict 1, topDict 2, topDict 47, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1288] topT350

noncomputable def topT352 : BT := BT.fork topT348 [8, topDict 1, topDict 2, topDict 47, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1187, topDict 1219] topT351

noncomputable def topT353 : BT := BT.fork topT345 [8, topDict 1, topDict 2, topDict 47, topDict 413, topDict 561, topDict 735, topDict 735, topDict 1085] topT352

noncomputable def topT354 : BT :=
  packedTree topDict topRaw 11 4 10 [17474144659514752792, 218513635123151493, 2401537081219913674, 1202879602867771404, 17290023490514031622, 6210]

noncomputable def topT355 : BT :=
  packedTree topDict topRaw 11 4 10 [9664695123928211240, 4822777410707284016, 4020030944785092632, 2889658978797641996, 5586185257225040079, 56115821728]

noncomputable def topT356 : BT := BT.fork topT354 [8, topDict 1, topDict 2, topDict 93, topDict 97, topDict 413, topDict 561, topDict 735, topDict 1219] topT355

noncomputable def topT357 : BT :=
  packedTree topDict topRaw 11 4 10 [441323093582994216, 8904756728866578558, 5782343812521239064, 3534269944527086014, 3530584768528185665, 167701761033348]

noncomputable def topT358 : BT :=
  packedTree topDict topRaw 11 4 11 [441323101233404712, 9192995351357595831, 5790365849357554200, 14919369802579468734, 3530584835100178753, 8980452561188619892, 1896643]

noncomputable def topT359 : BT := BT.fork topT357 [8, topDict 1, topDict 2, topDict 97, topDict 329, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT358

noncomputable def topT360 : BT := BT.fork topT356 [8, topDict 1, topDict 2, topDict 97, topDict 209, topDict 413, topDict 735, topDict 1085, topDict 1219] topT359

noncomputable def topT361 : BT :=
  packedTree topDict topRaw 11 4 10 [9663569251267575592, 8040087040898670852, 5802750740816717848, 4975413029344666110, 3521577726039816514, 378808060676292]

noncomputable def topT362 : BT :=
  packedTree topDict topRaw 11 4 10 [440197226089742120, 8040099479123960159, 5815276377280438808, 17369319203961594366, 3521577818381613378, 452475339737980]

noncomputable def topT363 : BT := BT.fork topT361 [8, topDict 1, topDict 2, topDict 97, topDict 413, topDict 561, topDict 689, topDict 735, topDict 1219] topT362

noncomputable def topT364 : BT :=
  packedTree topDict topRaw 11 4 10 [9663569286432620328, 8040110130642854316, 5839975806486867480, 11748835665280262654, 3530585236679686468, 26304778712]

noncomputable def topT365 : BT :=
  packedTree topDict topRaw 11 4 11 [9664695201371848488, 9193056992736617078, 5855245832563557912, 9875329424306495998, 3530585226479073604, 1760788733283734696, 2374]

noncomputable def topT366 : BT := BT.fork topT364 [8, topDict 1, topDict 2, topDict 97, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1219] topT365

noncomputable def topT367 : BT := BT.fork topT363 [8, topDict 1, topDict 2, topDict 97, topDict 413, topDict 561, topDict 735, topDict 823, topDict 1219] topT366

noncomputable def topT368 : BT := BT.fork topT360 [8, topDict 1, topDict 2, topDict 97, topDict 413, topDict 500, topDict 561, topDict 735, topDict 1219] topT367

noncomputable def topT369 : BT := BT.fork topT353 [8, topDict 1, topDict 2, topDict 80, topDict 97, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT368

noncomputable def topT370 : BT := BT.fork topT338 [8, topDict 1, topDict 2, topDict 47, topDict 155, topDict 413, topDict 561, topDict 1085] topT369

noncomputable def topT371 : BT :=
  packedTree topDict topRaw 11 4 10 [9663569301464997672, 8040135488121381494, 5855245823973623320, 2885892319028994494, 10738301032153756415, 230064520354]

noncomputable def topT372 : BT :=
  packedTree topDict topRaw 11 4 10 [17474245814586244888, 8737111912188068855, 174590348240314919, 9310668551004680163, 15606096753970149362, 4]

noncomputable def topT373 : BT := BT.fork topT371 [8, topDict 1, topDict 2, topDict 116, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT372

noncomputable def topT374 : BT :=
  packedTree topDict topRaw 11 4 10 [9907889503808126760, 14168028114289713229, 7088517656839335974, 13827461822811154451, 10667252045349677193, 27404027]

noncomputable def topT375 : BT :=
  packedTree topDict topRaw 11 4 10 [701968924501999400, 17551670970312073342, 5782345801091097126, 3536306240061742070, 5615751404605929793, 180911536931972]

noncomputable def topT376 : BT := BT.fork topT374 [8, topDict 1, topDict 2, topDict 155, topDict 209, topDict 413, topDict 1085, topDict 1219] topT375

noncomputable def topT377 : BT := BT.fork topT373 [8, topDict 1, topDict 2, topDict 147, topDict 155, topDict 413, topDict 561, topDict 1085, topDict 1219] topT376

noncomputable def topT378 : BT :=
  packedTree topDict topRaw 11 4 10 [701968932823498536, 17839909180484133047, 5790367837927412262, 15786097226569260022, 5615751495873984833, 274919781107316]

noncomputable def topT379 : BT :=
  packedTree topDict topRaw 11 4 10 [9925340979610386216, 17839919832003027204, 5802752737976510502, 5698034061351623678, 5615751558151010626, 378823629932740]

noncomputable def topT380 : BT := BT.fork topT378 [8, topDict 1, topDict 2, topDict 155, topDict 413, topDict 500, topDict 561, topDict 1085, topDict 1219] topT379

noncomputable def topT381 : BT :=
  packedTree topDict topRaw 11 5 21 [9925903965735485224, 18416393022527545711, 5813096943370730534, 14993468090384161758, 5620255415476418882, 18204002184740539748, 9917532208569241911, 5232055016650760178, 8068555481334925860, 4034275623069849698, 17476763879275253889, 2947777472700826847]

noncomputable def topT382 : BT := BT.fork topT380 [8, topDict 1, topDict 2, topDict 155, topDict 413, topDict 561, topDict 689, topDict 1085, topDict 1219] topT381

noncomputable def topT383 : BT := BT.fork topT377 [8, topDict 1, topDict 2, topDict 155, topDict 329, topDict 413, topDict 561, topDict 1085, topDict 1219] topT382

noncomputable def topT384 : BT :=
  packedTree topDict topRaw 11 4 10 [9925341015782059816, 18416401337584230828, 5840962966065402918, 11750871960814918622, 5615751864167397700, 41840480728]

noncomputable def topT385 : BT :=
  packedTree topDict topRaw 11 4 10 [9925341029807812392, 17839968760266269302, 5855247821133415974, 2887933012610161630, 10739323577875582975, 188463185058]

noncomputable def topT386 : BT := BT.fork topT384 [8, topDict 1, topDict 2, topDict 155, topDict 413, topDict 561, topDict 1085, topDict 1219, topDict 1219] topT385

noncomputable def topT387 : BT :=
  packedTree topDict topRaw 11 4 10 [17474338173564419864, 13348849607659767111, 235413132466070231, 9341081884442763235, 9856688879904886770, 6]

noncomputable def topT388 : BT :=
  packedTree topDict topRaw 11 4 11 [10151083887311781672, 5066394006674235496, 2537700603031597108, 2298247515930568730, 10668202487789420045, 4541475271097201785, 0]

noncomputable def topT389 : BT := BT.fork topT387 [8, topDict 1, topDict 2, topDict 201, topDict 209, topDict 413, topDict 735, topDict 1085, topDict 1219] topT388

noncomputable def topT390 : BT := BT.fork topT386 [8, topDict 1, topDict 2, topDict 163, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT389

noncomputable def topT391 : BT :=
  packedTree topDict topRaw 11 4 10 [10169098293874325288, 9192992606342914200, 5787766055187399220, 7933722731030827502, 7565810076020619585, 201266972394936]

noncomputable def topT392 : BT :=
  packedTree topDict topRaw 11 4 10 [10169098305349941032, 9193001127558029556, 5799799110441843252, 2169116307604689390, 7565810159235610946, 298024004028452]

noncomputable def topT393 : BT := BT.fork topT391 [8, topDict 1, topDict 2, topDict 209, topDict 413, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT392

noncomputable def topT394 : BT :=
  packedTree topDict topRaw 11 5 21 [945726309364465448, 9193020987488903551, 5804091603836822068, 14995368046484836862, 7565810454514628930, 18204002199236054372, 9920924751696744867, 5247254665393246194, 5186251719931054628, 11816495895130183779, 17476763937257312385, 2947836846328727183]

noncomputable def topT395 : BT := BT.fork topT393 [8, topDict 1, topDict 2, topDict 209, topDict 413, topDict 561, topDict 561, topDict 735, topDict 1085, topDict 1219] topT394

noncomputable def topT396 : BT := BT.fork topT390 [8, topDict 1, topDict 2, topDict 209, topDict 289, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT395

noncomputable def topT397 : BT := BT.fork topT383 [8, topDict 1, topDict 2, topDict 155, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1322] topT396

noncomputable def topT398 : BT :=
  packedTree topDict topRaw 11 4 10 [945444811369412392, 9193020094133608799, 5816335763176576052, 3394093207347319278, 7563558539810552132, 596541410970844]

noncomputable def topT399 : BT :=
  packedTree topDict topRaw 11 4 10 [10168816878624503592, 8904820847904858692, 4452378394764028468, 2927061889399956250, 7749884503001426167, 345772383394]

noncomputable def topT400 : BT := BT.fork topT398 [8, topDict 1, topDict 2, topDict 209, topDict 413, topDict 735, topDict 1085, topDict 1109, topDict 1219] topT399

noncomputable def topT401 : BT :=
  packedTree topDict topRaw 11 4 10 [2441421574523125528, 5084408442768358292, 13818750411713958215, 1144763061555374106, 4589876003643298830, 16135]

noncomputable def topT402 : BT :=
  packedTree topDict topRaw 11 4 10 [1076189903558703912, 18414110301738541182, 16124584178611015737, 10368698048505915421, 14407439524896472591, 7]

noncomputable def topT403 : BT := BT.fork topT401 [8, topDict 1, topDict 2, topDict 231, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT402

noncomputable def topT404 : BT := BT.fork topT400 [8, topDict 1, topDict 2, topDict 209, topDict 413, topDict 735, topDict 1085, topDict 1219, topDict 1309] topT403

noncomputable def topT405 : BT :=
  packedTree topDict topRaw 11 4 10 [1139240301898923816, 4434937058850283646, 11514025331534483518, 2893883765791203615, 10993233248219594367, 98280537248]

noncomputable def topT406 : BT :=
  packedTree topDict topRaw 11 4 10 [1139381056567148328, 4437199922499723514, 5802756075166030911, 13699844281689767166, 9115048521256663362, 395892098402672]

noncomputable def topT407 : BT := BT.fork topT405 [8, topDict 1, topDict 2, topDict 252, topDict 366, topDict 561, topDict 735, topDict 1085, topDict 1219] topT406

noncomputable def topT408 : BT :=
  packedTree topDict topRaw 11 5 21 [4886961934093418264, 14404748592356999060, 11514040655978320066, 2912461114791178015, 4255848755647250047, 4557524375787142306, 18325506732906940742, 4962720085537417468, 2341448668611343353, 18008947663672698132, 17475066337441357969, 1220753633873397735]

noncomputable def topT409 : BT := BT.fork topT407 [8, topDict 1, topDict 2, topDict 252, topDict 413, topDict 561, topDict 735, topDict 735, topDict 1085, topDict 1219] topT408

noncomputable def topT410 : BT := BT.fork topT404 [8, topDict 1, topDict 2, topDict 248, topDict 561, topDict 735, topDict 1085, topDict 1219] topT409

noncomputable def topT411 : BT :=
  packedTree topDict topRaw 11 4 10 [10362612367610510120, 4437213047918731608, 5815281710556013119, 6422026184442313974, 9113922693290514755, 588856380689452]

noncomputable def topT412 : BT :=
  packedTree topDict topRaw 11 4 10 [5143667044134058776, 5181306196656602516, 11441998592541610255, 2926675600578218271, 7030065576374206075, 341483056290]

noncomputable def topT413 : BT := BT.fork topT411 [8, topDict 1, topDict 2, topDict 252, topDict 561, topDict 735, topDict 1085, topDict 1085, topDict 1219] topT412

noncomputable def topT414 : BT :=
  packedTree topDict topRaw 11 4 10 [5954314977060880152, 569620184638111124, 2290655940446671170, 5757012182487363104, 5760809818132620432, 19528]

noncomputable def topT415 : BT :=
  packedTree topDict topRaw 11 4 11 [1242961644880756520, 598962817223425940, 2624465266266038218, 14980385390085482532, 16713282860527685777, 2238275635720]

noncomputable def topT416 : BT := BT.fork topT414 [8, topDict 1, topDict 2, topDict 265, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT415

noncomputable def topT417 : BT := BT.fork topT413 [8, topDict 1, topDict 2, topDict 252, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1288] topT416

noncomputable def topT418 : BT :=
  packedTree topDict topRaw 11 5 20 [10529386266549615400, 13804683918754750608, 3479110941906492487, 2901378621698547454, 11858575837314191611, 5224056902404799648, 18325301129198600924, 4752463363174320417, 8687724229327882233, 4898967963025007880, 17475481992598662114, 12044559]

noncomputable def topT419 : BT :=
  packedTree topDict topRaw 11 5 21 [10529386323793477416, 9193031641692152371, 5820279163776822856, 3396910156329067006, 10448114278329743684, 18186163194306040356, 18325336313562300995, 4966665820452667681, 8399493854939875321, 6484236251630134548, 12862951561052296338, 1581094414970538255]

noncomputable def topT420 : BT := BT.fork topT418 [8, topDict 1, topDict 2, topDict 289, topDict 413, topDict 561, topDict 735, topDict 791, topDict 1085, topDict 1219] topT419

noncomputable def topT421 : BT := BT.fork topT417 [8, topDict 1, topDict 2, topDict 286, topDict 289, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT420

noncomputable def topT422 : BT := BT.fork topT410 [8, topDict 1, topDict 2, topDict 252, topDict 561, topDict 561, topDict 735, topDict 1085, topDict 1219] topT421

noncomputable def topT423 : BT := BT.fork topT397 [8, topDict 1, topDict 2, topDict 209, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1322] topT422

noncomputable def topT424 : BT := BT.fork topT370 [8, topDict 1, topDict 2, topDict 97, topDict 413, topDict 561, topDict 735, topDict 1219, topDict 1219] topT423

noncomputable def topT425 : BT :=
  packedTree topDict topRaw 11 5 20 [1364558828982042408, 5293966530852929428, 341140255119650892, 2298249475216058458, 10670314375285356307, 6595961126115232895, 2756143684779114064, 18386017104969679390, 11608189804743217304, 8956674033320092668, 3602405452841742981, 5881]

noncomputable def topT426 : BT :=
  packedTree topDict topRaw 11 5 20 [1378071883460181800, 9193046348197044795, 5822531513346339404, 4406279422837600766, 5878077007136815300, 5512287508339358882, 18325373149340928390, 4969764244219773233, 8401745654768257017, 12848910010857546516, 5115615071519617670, 2633]

noncomputable def topT427 : BT := BT.fork topT425 [8, topDict 1, topDict 2, topDict 305, topDict 413, topDict 561, topDict 735, topDict 823, topDict 1085, topDict 1219] topT426

noncomputable def topT428 : BT :=
  packedTree topDict topRaw 11 5 20 [1486158226602131240, 13660617179253219511, 5790373718811401297, 2893808802254637566, 14885698474393773311, 5944632859163880608, 18325344840154514450, 4800038131796904265, 17916725766027290617, 10663575707292001546, 17475583190618092194, 14043727]

noncomputable def topT429 : BT :=
  packedTree topDict topRaw 11 4 10 [5143836437646737176, 14578137186803285908, 4596527160230826251, 2926676923965016361, 7031420724458333439, 341493152930]

noncomputable def topT430 : BT :=
  packedTree topDict topRaw 11 4 11 [1485032368236298024, 9193062704237814331, 5844979966299213906, 2894581759187962358, 10094202713989754491, 10442495692396863]

noncomputable def topT431 : BT := BT.fork topT429 [8, topDict 1, topDict 2, topDict 329, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1288] topT430

noncomputable def topT432 : BT := BT.fork topT428 [8, topDict 1, topDict 2, topDict 329, topDict 413, topDict 561, topDict 735, topDict 1071, topDict 1085, topDict 1219] topT431

noncomputable def topT433 : BT := BT.fork topT427 [8, topDict 1, topDict 2, topDict 326, topDict 366, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT432

noncomputable def topT434 : BT :=
  packedTree topDict topRaw 11 5 20 [1652791424761429800, 13660571963179704591, 5790375093200936027, 17594965378156031742, 13222331381448440129, 18203858205357181608, 9826392315351786205, 9903132253637801970, 13544930880608258585, 16506212391913548581, 4887212622773589743, 38962708372]

noncomputable def topT435 : BT :=
  packedTree topDict topRaw 11 4 10 [10876163499734040360, 14661453755811914337, 16125745127497814312, 2911055696265276717, 10274663367049525055, 134265826466]

noncomputable def topT436 : BT :=
  packedTree topDict topRaw 11 4 11 [10876022722919889704, 13660580827991154968, 5813104196496659035, 3543733441332866806, 13221205506237651267, 17051099428462857024, 3371741]

noncomputable def topT437 : BT := BT.fork topT435 [8, topDict 1, topDict 2, topDict 366, topDict 521, topDict 561, topDict 735, topDict 1085, topDict 1219] topT436

noncomputable def topT438 : BT := BT.fork topT434 [8, topDict 1, topDict 2, topDict 366, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1187, topDict 1219] topT437

noncomputable def topT439 : BT :=
  packedTree topDict topRaw 11 4 10 [10876022755467688744, 13660618142667022905, 5846318243748798043, 17090561120704491254, 13221188173897128260, 341497998496]

noncomputable def topT440 : BT :=
  packedTree topDict topRaw 11 4 10 [3680247579016395544, 826325363400097172, 16124619227993624898, 13826917411950897200, 6895444170005910552, 12]

noncomputable def topT441 : BT := BT.fork topT439 [8, topDict 1, topDict 2, topDict 366, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1288] topT440

noncomputable def topT442 : BT :=
  packedTree topDict topRaw 11 5 21 [11087832642023784232, 13802496925435207886, 16053688083701715045, 16133308231673257266, 10673693002718842649, 10109719088414091135, 3728921261609188944, 18386044462569177823, 11649855523000088782, 1326168889778977788, 11384626095399629449, 1305342563197417]

noncomputable def topT443 : BT := BT.fork topT441 [8, topDict 1, topDict 2, topDict 395, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1288] topT442

noncomputable def topT444 : BT := BT.fork topT438 [8, topDict 1, topDict 2, topDict 366, topDict 561, topDict 735, topDict 1071, topDict 1085, topDict 1219] topT443

noncomputable def topT445 : BT := BT.fork topT433 [8, topDict 1, topDict 2, topDict 366, topDict 366, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT444

noncomputable def topT446 : BT :=
  packedTree topDict topRaw 11 4 10 [11087832683631279912, 9190804722489795190, 13819902668828463207, 18438589476881365043, 137920747577248796]

noncomputable def topT447 : BT :=
  packedTree topDict topRaw 11 4 10 [2233755764751138600, 18416380595714957663, 3493965996832843899, 1746983049956028414, 10677194569296181503, 68320575]

noncomputable def topT448 : BT := BT.fork topT446 [8, topDict 1, topDict 2, topDict 413, topDict 495, topDict 500, topDict 561, topDict 735, topDict 1085, topDict 1219] topT447

noncomputable def topT449 : BT :=
  packedTree topDict topRaw 11 5 20 [2256273799328202536, 4581330099743007080, 5802764596381246077, 12771821283569693950, 18050190272219052354, 18203953898839149788, 18325284595660157929, 4935169622680029684, 10158571721658455033, 16860529746068366610, 17476647701483638483, 20844455]

noncomputable def topT450 : BT := BT.fork topT448 [8, topDict 1, topDict 2, topDict 413, topDict 500, topDict 542, topDict 561, topDict 735, topDict 1085, topDict 1219] topT449

noncomputable def topT451 : BT :=
  packedTree topDict topRaw 11 4 10 [11479082868647526184, 4581376691548234156, 5824930748650098813, 2179988278999119070, 143860381224008002, 287562398881]

noncomputable def topT452 : BT :=
  packedTree topDict topRaw 11 4 10 [2350849363116621608, 13802442778346299663, 4452390466179977345, 2907645477199683137, 6386280077691782399, 197368478881]

noncomputable def topT453 : BT := BT.fork topT451 [8, topDict 1, topDict 2, topDict 413, topDict 518, topDict 561, topDict 735, topDict 1085, topDict 1219] topT452

noncomputable def topT454 : BT :=
  packedTree topDict topRaw 11 4 10 [11574221432183652136, 9193030756123582892, 5840975546024357506, 2900669755201030654, 4945128197060363519, 327291239586]

noncomputable def topT455 : BT :=
  packedTree topDict topRaw 11 4 11 [2350849403851685672, 9193059961901195900, 5856738144720378498, 9890254195150424574, 351043729679153476, 9583541402594382373, 2284]

noncomputable def topT456 : BT := BT.fork topT454 [8, topDict 1, topDict 2, topDict 413, topDict 521, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1261] topT455

noncomputable def topT457 : BT := BT.fork topT453 [8, topDict 1, topDict 2, topDict 413, topDict 521, topDict 561, topDict 735, topDict 823, topDict 1085, topDict 1219] topT456

noncomputable def topT458 : BT := BT.fork topT450 [8, topDict 1, topDict 2, topDict 413, topDict 500, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1288] topT457

noncomputable def topT459 : BT :=
  packedTree topDict topRaw 11 5 20 [11668797004897550120, 18414130240587342168, 16125742209755402373, 2902051522814847299, 7503542221195251583, 9781699831905778849, 18325465265266132590, 4913220346932488734, 15640859842454256633, 5082241347456328465, 2233311673051509385, 9754]

noncomputable def topT460 : BT :=
  packedTree topDict topRaw 11 4 10 [2445424996228495144, 13804746187191657092, 5854135205560441479, 2901690102116392702, 10674181903528301183, 168855999]

noncomputable def topT461 : BT :=
  packedTree topDict topRaw 11 4 11 [2490177279378390824, 1245229397981151124, 12151759913521397706, 2298255816760699043, 10676878459703224355, 14830793319712459903, 0]

noncomputable def topT462 : BT := BT.fork topT460 [8, topDict 1, topDict 2, topDict 413, topDict 552, topDict 561, topDict 735, topDict 1085, topDict 1219] topT461

noncomputable def topT463 : BT := BT.fork topT459 [8, topDict 1, topDict 2, topDict 413, topDict 542, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1261] topT462

noncomputable def topT464 : BT :=
  packedTree topDict topRaw 11 4 10 [5144346611049627416, 15100554743582064532, 4596527164123140363, 2927067937787644230, 7035502111621454079, 345818528930]

noncomputable def topT465 : BT :=
  packedTree topDict topRaw 11 4 10 [2621063143550582568, 2948223874410430348, 18185860746876526534, 5539363854815954185, 46259371816]

noncomputable def topT466 : BT := BT.fork topT464 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1309] topT465

noncomputable def topT467 : BT :=
  packedTree topDict topRaw 11 4 10 [17403382290193907480, 6088611959543305399, 12429816409328057505, 18316329168003040636, 99002351174314]

noncomputable def topT468 : BT :=
  packedTree topDict topRaw 11 4 11 [12330826165762195240, 9193029318651716012, 5839996156041871020, 10904973685001204222, 6412888998351993156, 12429816409505337817, 2374]

noncomputable def topT469 : BT := BT.fork topT467 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 689, topDict 735, topDict 735, topDict 1085, topDict 1219] topT468

noncomputable def topT470 : BT := BT.fork topT466 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 651, topDict 735, topDict 1085, topDict 1219] topT469

noncomputable def topT471 : BT := BT.fork topT463 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 561, topDict 735, topDict 1071, topDict 1085, topDict 1219] topT470

noncomputable def topT472 : BT := BT.fork topT458 [8, topDict 1, topDict 2, topDict 413, topDict 535, topDict 561, topDict 735, topDict 1085, topDict 1187, topDict 1219] topT471

noncomputable def topT473 : BT := BT.fork topT445 [8, topDict 1, topDict 2, topDict 413, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT472

noncomputable def topT474 : BT :=
  packedTree topDict topRaw 11 5 20 [12330826140059926312, 9193060173696770702, 5850410730180434604, 168392173564375550, 6773176920225872197, 18185921411806464833, 18325377325810746743, 4818666744989686462, 15951608216455674873, 9078309201489421580, 17475851871960974069, 18716151]

noncomputable def topT475 : BT :=
  packedTree topDict topRaw 11 5 20 [3166000930908761896, 15418058504484446844, 16125741319204000040, 2925205588428516695, 9523969604174831487, 12659500150314368162, 18325344892633647430, 18386043609182128845, 4581336061041564004, 5821912453940145844, 5934090411843440894, 3]

noncomputable def topT476 : BT := BT.fork topT474 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 702, topDict 735, topDict 1085, topDict 1161, topDict 1219] topT475

noncomputable def topT477 : BT :=
  packedTree topDict topRaw 11 4 10 [12470437760855473960, 4581360343694746142, 5846330408169812660, 14076598538342682878, 5885377764454037700, 338591612066]

noncomputable def topT478 : BT :=
  packedTree topDict topRaw 11 4 10 [5896797393523572504, 1623532865490010004, 1137766123301654846, 1774149319398852698, 10110253165327772927, 46911]

noncomputable def topT479 : BT := BT.fork topT477 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 720, topDict 735, topDict 1085, topDict 1219, topDict 1272] topT478

noncomputable def topT480 : BT :=
  packedTree topDict topRaw 11 4 10 [12537991748622745384, 4581337254453879195, 5839997736590129847, 11771283294560903166, 8070213661236394308, 197566599641]

noncomputable def topT481 : BT :=
  packedTree topDict topRaw 11 4 11 [5730197192660221720, 15492367917071728532, 18431589414212620592, 17285673194954754139, 13483775432083868719, 1660929561]

noncomputable def topT482 : BT := BT.fork topT480 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 735, topDict 1085, topDict 1219, topDict 1219] topT481

noncomputable def topT483 : BT := BT.fork topT479 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 732, topDict 735, topDict 1085, topDict 1219, topDict 1309] topT482

noncomputable def topT484 : BT := BT.fork topT476 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 720, topDict 735, topDict 857, topDict 1085, topDict 1219] topT483

noncomputable def topT485 : BT :=
  packedTree topDict topRaw 11 4 10 [17403692352477298456, 10880442042522409247, 14843745845586427041, 18316366019627746994, 120864137364273]

noncomputable def topT486 : BT :=
  packedTree topDict topRaw 11 4 10 [3710936486764085032, 18416419364505690683, 5848163534571593421, 17106641478270793726, 11240730237880760644, 341557902497]

noncomputable def topT487 : BT := BT.fork topT485 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 823, topDict 1071, topDict 1085, topDict 1219] topT486

noncomputable def topT488 : BT :=
  packedTree topDict topRaw 11 4 10 [5897023892922531608, 1855468246569713556, 3244836123809034562, 10854234348186441835, 239533215860100149]

noncomputable def topT489 : BT :=
  packedTree topDict topRaw 11 4 11 [13087430906991148840, 4579093842509996471, 4596523664395882709, 2924856407587303275, 4951039171571330303, 15456226705122000034, 0]

noncomputable def topT490 : BT := BT.fork topT488 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 852, topDict 1085, topDict 1219] topT489

noncomputable def topT491 : BT := BT.fork topT487 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 823, topDict 1085, topDict 1219, topDict 1288] topT490

noncomputable def topT492 : BT :=
  packedTree topDict topRaw 11 5 20 [3963135863727587112, 1932029439967133588, 4596529711709835582, 2928058185447447915, 2216615325929707519, 864572668834217122, 18325482103819634925, 4943973824600546351, 11680084639588859897, 17369257400355807228, 3458290879347815049, 10476]

noncomputable def topT493 : BT :=
  packedTree topDict topRaw 11 4 10 [4854848597866053416, 7024474719324467092, 12742927742060605767, 11521633870965319837, 17290031951165686851, 73121]

noncomputable def topT494 : BT :=
  packedTree topDict topRaw 11 4 11 [4890877394885213992, 7057125812529495956, 13819901752389816610, 16133320017600365447, 10110731229547630275, 4728728655231]

noncomputable def topT495 : BT := BT.fork topT493 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1085, topDict 1161, topDict 1219] topT494

noncomputable def topT496 : BT := BT.fork topT492 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1071, topDict 1085, topDict 1309] topT495

noncomputable def topT497 : BT := BT.fork topT491 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 857, topDict 1085, topDict 1219, topDict 1261] topT496

noncomputable def topT498 : BT := BT.fork topT484 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 799, topDict 1085, topDict 1219] topT497

noncomputable def topT499 : BT :=
  packedTree topDict topRaw 11 4 10 [17404398238952816408, 3962913186143150911, 2143594982074481826, 18316453748495517971, 161567475319923]

noncomputable def topT500 : BT :=
  packedTree topDict topRaw 11 4 10 [5147582573647200040, 16408850439235026836, 16125744762559811880, 2928590847291474830, 9531710166034430847, 150731874]

noncomputable def topT501 : BT := BT.fork topT499 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1142, topDict 1187, topDict 1219] topT500

noncomputable def topT502 : BT :=
  packedTree topDict topRaw 11 4 10 [5201625762666708776, 2615607313366531980, 1304910040059166666, 9904297936861831139, 2056454329403199474, 38]

noncomputable def topT503 : BT :=
  packedTree topDict topRaw 11 4 11 [5803191570619170584, 7228262601222946708, 4596531640955457851, 11521072561048067473, 2302053298221323337, 5089505913061]

noncomputable def topT504 : BT := BT.fork topT502 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1161, topDict 1219, topDict 1261] topT503

noncomputable def topT505 : BT := BT.fork topT501 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1152, topDict 1161, topDict 1219] topT504

noncomputable def topT506 : BT :=
  packedTree topDict topRaw 11 4 10 [5350244556880346920, 7286809394265259924, 9208215735673704748, 2928732357873943444, 9532501814406435327, 157547618]

noncomputable def topT507 : BT :=
  packedTree topDict topRaw 11 4 10 [5494359744957251368, 7061407370815356804, 18186205775148684214, 18325506862695483797, 169598698144963]

noncomputable def topT508 : BT := BT.fork topT506 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1209, topDict 1219] topT507

noncomputable def topT509 : BT :=
  packedTree topDict topRaw 11 4 10 [17404668718817410840, 8466512878475028223, 4658815427023076450, 11367026256662888017, 177106063017197]

noncomputable def topT510 : BT :=
  packedTree topDict topRaw 11 4 11 [5925008662886907672, 2841756565407235988, 1426507231817249092, 3022474599877021669, 14407729827136115792, 11440388394010471]

noncomputable def topT511 : BT := BT.fork topT509 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1261, topDict 1296] topT510

noncomputable def topT512 : BT := BT.fork topT508 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1239] topT511

noncomputable def topT513 : BT := BT.fork topT505 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1187, topDict 1201, topDict 1219] topT512

noncomputable def topT514 : BT :=
  packedTree topDict topRaw 11 4 10 [5791597321976577832, 2967020025698893708, 1451277030080454602, 15713618350067191781, 9795762574317294673, 40]

noncomputable def topT515 : BT :=
  packedTree topDict topRaw 11 4 10 [15123057950455693096, 2929575658641973902, 8392450506007756746, 9965336100807317668, 181830765060081]

noncomputable def topT516 : BT := BT.fork topT514 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1300] topT515

noncomputable def topT517 : BT :=
  packedTree topDict topRaw 11 4 10 [3683349739084771112, 2858643964498419604, 1450612006467509190, 9888141588180909541, 124401155699736306]

noncomputable def topT518 : BT :=
  packedTree topDict topRaw 11 4 11 [2846102417833524008, 14963124572008906132, 16052546211449032861, 6891367542460131410, 5756312989892252737, 8261683064663760]

noncomputable def topT519 : BT := BT.fork topT517 [8, topDict 1, topDict 2, topDict 500, topDict 561, topDict 631, topDict 735, topDict 1085, topDict 1219] topT518

noncomputable def topT520 : BT := BT.fork topT516 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1269] topT519

noncomputable def topT521 : BT :=
  packedTree topDict topRaw 11 3 5 [16251054504695168536, 1711113896980798607, 0]

noncomputable def topT522 : BT :=
  packedTree topDict topRaw 11 3 5 [17406627498813161241, 5615734860884099855, 0]

noncomputable def topT523 : BT := BT.fork topT521 [9, topDict 1, topDict 2, topDict 97, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT522

noncomputable def topT524 : BT :=
  packedTree topDict topRaw 11 3 5 [8183596860321987353, 10448097312592250511, 0]

noncomputable def topT525 : BT :=
  packedTree topDict topRaw 11 3 5 [17407219585831631641, 14915668247633611343, 0]

noncomputable def topT526 : BT := BT.fork topT524 [9, topDict 1, topDict 2, topDict 329, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT525

noncomputable def topT527 : BT := BT.fork topT523 [9, topDict 1, topDict 2, topDict 209, topDict 413, topDict 735, topDict 1085, topDict 1219] topT526

noncomputable def topT528 : BT :=
  packedTree topDict topRaw 11 3 5 [17407606613930999577, 6412872259606040655, 1]

noncomputable def topT529 : BT :=
  packedTree topDict topRaw 11 3 5 [17408031025427906329, 12465710356897355399, 1]

noncomputable def topT530 : BT := BT.fork topT528 [9, topDict 1, topDict 2, topDict 413, topDict 561, topDict 720, topDict 735, topDict 1085, topDict 1219] topT529

noncomputable def topT531 : BT :=
  packedTree topDict topRaw 11 3 5 [17408926027903991577, 20899393536418287]

noncomputable def topT532 : BT :=
  packedTree topDict topRaw 11 3 6 [17409187711675563801, 10159850962920302111, 83839]

noncomputable def topT533 : BT := BT.fork topT531 [9, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1219] topT532

noncomputable def topT534 : BT := BT.fork topT530 [9, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1085, topDict 1219] topT533

noncomputable def topT535 : BT := BT.fork topT527 [9, topDict 1, topDict 2, topDict 413, topDict 521, topDict 561, topDict 735, topDict 1085, topDict 1219] topT534

noncomputable def topT536 : BT := BT.fork topT520 [8, topDict 2, topDict 413, topDict 561, topDict 735, topDict 913, topDict 1085, topDict 1219] topT535

noncomputable def topT537 : BT := BT.fork topT513 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219, topDict 1272, topDict 1317] topT536

noncomputable def topT538 : BT := BT.fork topT498 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1118, topDict 1219] topT537

noncomputable def topT539 : BT := BT.fork topT473 [8, topDict 1, topDict 2, topDict 413, topDict 561, topDict 689, topDict 735, topDict 1085, topDict 1219, topDict 1219] topT538

noncomputable def topT540 : BT := BT.fork topT424 [8, topDict 1, topDict 2, topDict 300, topDict 413, topDict 561, topDict 735, topDict 1085, topDict 1219] topT539

noncomputable def topT541 : BT := BT.fork topT317 [7, topDict 2, topDict 413, topDict 561, topDict 693, topDict 735, topDict 913, topDict 1085, topDict 1219] topT540

noncomputable def topT542 : BT := BT.fork topT190 [7, topDict 1, topDict 2, topDict 406, topDict 561, topDict 735, topDict 1085, topDict 1272, topDict 1309] topT541

noncomputable def topTree : BT := topT542

noncomputable def topEntry (x : List ℕ) : Bool :=
  markedStep topPrim topDeriv topMask topTarget topDist topNeg topTree x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT0OK : nodesOK topEntry topT0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT1OK : nodesOK topEntry topT1 = true := by
  decide +kernel

theorem topT2OK : nodesOK topEntry topT2 = true := nodesFork topT0OK topT1OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT3OK : nodesOK topEntry topT3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT4OK : nodesOK topEntry topT4 = true := by
  decide +kernel

theorem topT5OK : nodesOK topEntry topT5 = true := nodesFork topT3OK topT4OK

theorem topT6OK : nodesOK topEntry topT6 = true := nodesFork topT2OK topT5OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT7OK : nodesOK topEntry topT7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT8OK : nodesOK topEntry topT8 = true := by
  decide +kernel

theorem topT9OK : nodesOK topEntry topT9 = true := nodesFork topT7OK topT8OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT10OK : nodesOK topEntry topT10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT11OK : nodesOK topEntry topT11 = true := by
  decide +kernel

theorem topT12OK : nodesOK topEntry topT12 = true := nodesFork topT10OK topT11OK

theorem topT13OK : nodesOK topEntry topT13 = true := nodesFork topT9OK topT12OK

theorem topT14OK : nodesOK topEntry topT14 = true := nodesFork topT6OK topT13OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT15OK : nodesOK topEntry topT15 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT16OK : nodesOK topEntry topT16 = true := by
  decide +kernel

theorem topT17OK : nodesOK topEntry topT17 = true := nodesFork topT15OK topT16OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT18OK : nodesOK topEntry topT18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT19OK : nodesOK topEntry topT19 = true := by
  decide +kernel

theorem topT20OK : nodesOK topEntry topT20 = true := nodesFork topT18OK topT19OK

theorem topT21OK : nodesOK topEntry topT21 = true := nodesFork topT17OK topT20OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT22OK : nodesOK topEntry topT22 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT23OK : nodesOK topEntry topT23 = true := by
  decide +kernel

theorem topT24OK : nodesOK topEntry topT24 = true := nodesFork topT22OK topT23OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT25OK : nodesOK topEntry topT25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT26OK : nodesOK topEntry topT26 = true := by
  decide +kernel

theorem topT27OK : nodesOK topEntry topT27 = true := nodesFork topT25OK topT26OK

theorem topT28OK : nodesOK topEntry topT28 = true := nodesFork topT24OK topT27OK

theorem topT29OK : nodesOK topEntry topT29 = true := nodesFork topT21OK topT28OK

theorem topT30OK : nodesOK topEntry topT30 = true := nodesFork topT14OK topT29OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT31OK : nodesOK topEntry topT31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT32OK : nodesOK topEntry topT32 = true := by
  decide +kernel

theorem topT33OK : nodesOK topEntry topT33 = true := nodesFork topT31OK topT32OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT34OK : nodesOK topEntry topT34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT35OK : nodesOK topEntry topT35 = true := by
  decide +kernel

theorem topT36OK : nodesOK topEntry topT36 = true := nodesFork topT34OK topT35OK

theorem topT37OK : nodesOK topEntry topT37 = true := nodesFork topT33OK topT36OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT38OK : nodesOK topEntry topT38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT39OK : nodesOK topEntry topT39 = true := by
  decide +kernel

theorem topT40OK : nodesOK topEntry topT40 = true := nodesFork topT38OK topT39OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT41OK : nodesOK topEntry topT41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT42OK : nodesOK topEntry topT42 = true := by
  decide +kernel

theorem topT43OK : nodesOK topEntry topT43 = true := nodesFork topT41OK topT42OK

theorem topT44OK : nodesOK topEntry topT44 = true := nodesFork topT40OK topT43OK

theorem topT45OK : nodesOK topEntry topT45 = true := nodesFork topT37OK topT44OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT46OK : nodesOK topEntry topT46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT47OK : nodesOK topEntry topT47 = true := by
  decide +kernel

theorem topT48OK : nodesOK topEntry topT48 = true := nodesFork topT46OK topT47OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT49OK : nodesOK topEntry topT49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT50OK : nodesOK topEntry topT50 = true := by
  decide +kernel

theorem topT51OK : nodesOK topEntry topT51 = true := nodesFork topT49OK topT50OK

theorem topT52OK : nodesOK topEntry topT52 = true := nodesFork topT48OK topT51OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT53OK : nodesOK topEntry topT53 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT54OK : nodesOK topEntry topT54 = true := by
  decide +kernel

theorem topT55OK : nodesOK topEntry topT55 = true := nodesFork topT53OK topT54OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT56OK : nodesOK topEntry topT56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT57OK : nodesOK topEntry topT57 = true := by
  decide +kernel

theorem topT58OK : nodesOK topEntry topT58 = true := nodesFork topT56OK topT57OK

theorem topT59OK : nodesOK topEntry topT59 = true := nodesFork topT55OK topT58OK

theorem topT60OK : nodesOK topEntry topT60 = true := nodesFork topT52OK topT59OK

theorem topT61OK : nodesOK topEntry topT61 = true := nodesFork topT45OK topT60OK

theorem topT62OK : nodesOK topEntry topT62 = true := nodesFork topT30OK topT61OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT63OK : nodesOK topEntry topT63 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT64OK : nodesOK topEntry topT64 = true := by
  decide +kernel

theorem topT65OK : nodesOK topEntry topT65 = true := nodesFork topT63OK topT64OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT66OK : nodesOK topEntry topT66 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT67OK : nodesOK topEntry topT67 = true := by
  decide +kernel

theorem topT68OK : nodesOK topEntry topT68 = true := nodesFork topT66OK topT67OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT69OK : nodesOK topEntry topT69 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT70OK : nodesOK topEntry topT70 = true := by
  decide +kernel

theorem topT71OK : nodesOK topEntry topT71 = true := nodesFork topT69OK topT70OK

theorem topT72OK : nodesOK topEntry topT72 = true := nodesFork topT68OK topT71OK

theorem topT73OK : nodesOK topEntry topT73 = true := nodesFork topT65OK topT72OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT74OK : nodesOK topEntry topT74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT75OK : nodesOK topEntry topT75 = true := by
  decide +kernel

theorem topT76OK : nodesOK topEntry topT76 = true := nodesFork topT74OK topT75OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT77OK : nodesOK topEntry topT77 = true := by
  decide +kernel

theorem topT78OK : nodesOK topEntry topT78 = true := nodesFork topT76OK topT77OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT79OK : nodesOK topEntry topT79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT80OK : nodesOK topEntry topT80 = true := by
  decide +kernel

theorem topT81OK : nodesOK topEntry topT81 = true := nodesFork topT79OK topT80OK

theorem topT82OK : nodesOK topEntry topT82 = true := nodesFork topT78OK topT81OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT83OK : nodesOK topEntry topT83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT84OK : nodesOK topEntry topT84 = true := by
  decide +kernel

theorem topT85OK : nodesOK topEntry topT85 = true := nodesFork topT83OK topT84OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT86OK : nodesOK topEntry topT86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT87OK : nodesOK topEntry topT87 = true := by
  decide +kernel

theorem topT88OK : nodesOK topEntry topT88 = true := nodesFork topT86OK topT87OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT89OK : nodesOK topEntry topT89 = true := by
  decide +kernel

theorem topT90OK : nodesOK topEntry topT90 = true := nodesFork topT88OK topT89OK

theorem topT91OK : nodesOK topEntry topT91 = true := nodesFork topT85OK topT90OK

theorem topT92OK : nodesOK topEntry topT92 = true := nodesFork topT82OK topT91OK

theorem topT93OK : nodesOK topEntry topT93 = true := nodesFork topT73OK topT92OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT94OK : nodesOK topEntry topT94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT95OK : nodesOK topEntry topT95 = true := by
  decide +kernel

theorem topT96OK : nodesOK topEntry topT96 = true := nodesFork topT94OK topT95OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT97OK : nodesOK topEntry topT97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT98OK : nodesOK topEntry topT98 = true := by
  decide +kernel

theorem topT99OK : nodesOK topEntry topT99 = true := nodesFork topT97OK topT98OK

theorem topT100OK : nodesOK topEntry topT100 = true := nodesFork topT96OK topT99OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT101OK : nodesOK topEntry topT101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT102OK : nodesOK topEntry topT102 = true := by
  decide +kernel

theorem topT103OK : nodesOK topEntry topT103 = true := nodesFork topT101OK topT102OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT104OK : nodesOK topEntry topT104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT105OK : nodesOK topEntry topT105 = true := by
  decide +kernel

theorem topT106OK : nodesOK topEntry topT106 = true := nodesFork topT104OK topT105OK

theorem topT107OK : nodesOK topEntry topT107 = true := nodesFork topT103OK topT106OK

theorem topT108OK : nodesOK topEntry topT108 = true := nodesFork topT100OK topT107OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT109OK : nodesOK topEntry topT109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT110OK : nodesOK topEntry topT110 = true := by
  decide +kernel

theorem topT111OK : nodesOK topEntry topT111 = true := nodesFork topT109OK topT110OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT112OK : nodesOK topEntry topT112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT113OK : nodesOK topEntry topT113 = true := by
  decide +kernel

theorem topT114OK : nodesOK topEntry topT114 = true := nodesFork topT112OK topT113OK

theorem topT115OK : nodesOK topEntry topT115 = true := nodesFork topT111OK topT114OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT116OK : nodesOK topEntry topT116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT117OK : nodesOK topEntry topT117 = true := by
  decide +kernel

theorem topT118OK : nodesOK topEntry topT118 = true := nodesFork topT116OK topT117OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT119OK : nodesOK topEntry topT119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT120OK : nodesOK topEntry topT120 = true := by
  decide +kernel

theorem topT121OK : nodesOK topEntry topT121 = true := nodesFork topT119OK topT120OK

theorem topT122OK : nodesOK topEntry topT122 = true := nodesFork topT118OK topT121OK

theorem topT123OK : nodesOK topEntry topT123 = true := nodesFork topT115OK topT122OK

theorem topT124OK : nodesOK topEntry topT124 = true := nodesFork topT108OK topT123OK

theorem topT125OK : nodesOK topEntry topT125 = true := nodesFork topT93OK topT124OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT126OK : nodesOK topEntry topT126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT127OK : nodesOK topEntry topT127 = true := by
  decide +kernel

theorem topT128OK : nodesOK topEntry topT128 = true := nodesFork topT126OK topT127OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT129OK : nodesOK topEntry topT129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT130OK : nodesOK topEntry topT130 = true := by
  decide +kernel

theorem topT131OK : nodesOK topEntry topT131 = true := nodesFork topT129OK topT130OK

theorem topT132OK : nodesOK topEntry topT132 = true := nodesFork topT128OK topT131OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT133OK : nodesOK topEntry topT133 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT134OK : nodesOK topEntry topT134 = true := by
  decide +kernel

theorem topT135OK : nodesOK topEntry topT135 = true := nodesFork topT133OK topT134OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT136OK : nodesOK topEntry topT136 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT137OK : nodesOK topEntry topT137 = true := by
  decide +kernel

theorem topT138OK : nodesOK topEntry topT138 = true := nodesFork topT136OK topT137OK

theorem topT139OK : nodesOK topEntry topT139 = true := nodesFork topT135OK topT138OK

theorem topT140OK : nodesOK topEntry topT140 = true := nodesFork topT132OK topT139OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT141OK : nodesOK topEntry topT141 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT142OK : nodesOK topEntry topT142 = true := by
  decide +kernel

theorem topT143OK : nodesOK topEntry topT143 = true := nodesFork topT141OK topT142OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT144OK : nodesOK topEntry topT144 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT145OK : nodesOK topEntry topT145 = true := by
  decide +kernel

theorem topT146OK : nodesOK topEntry topT146 = true := nodesFork topT144OK topT145OK

theorem topT147OK : nodesOK topEntry topT147 = true := nodesFork topT143OK topT146OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT148OK : nodesOK topEntry topT148 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT149OK : nodesOK topEntry topT149 = true := by
  decide +kernel

theorem topT150OK : nodesOK topEntry topT150 = true := nodesFork topT148OK topT149OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT151OK : nodesOK topEntry topT151 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT152OK : nodesOK topEntry topT152 = true := by
  decide +kernel

theorem topT153OK : nodesOK topEntry topT153 = true := nodesFork topT151OK topT152OK

theorem topT154OK : nodesOK topEntry topT154 = true := nodesFork topT150OK topT153OK

theorem topT155OK : nodesOK topEntry topT155 = true := nodesFork topT147OK topT154OK

theorem topT156OK : nodesOK topEntry topT156 = true := nodesFork topT140OK topT155OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT157OK : nodesOK topEntry topT157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT158OK : nodesOK topEntry topT158 = true := by
  decide +kernel

theorem topT159OK : nodesOK topEntry topT159 = true := nodesFork topT157OK topT158OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT160OK : nodesOK topEntry topT160 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT161OK : nodesOK topEntry topT161 = true := by
  decide +kernel

theorem topT162OK : nodesOK topEntry topT162 = true := nodesFork topT160OK topT161OK

theorem topT163OK : nodesOK topEntry topT163 = true := nodesFork topT159OK topT162OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT164OK : nodesOK topEntry topT164 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT165OK : nodesOK topEntry topT165 = true := by
  decide +kernel

theorem topT166OK : nodesOK topEntry topT166 = true := nodesFork topT164OK topT165OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT167OK : nodesOK topEntry topT167 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT168OK : nodesOK topEntry topT168 = true := by
  decide +kernel

theorem topT169OK : nodesOK topEntry topT169 = true := nodesFork topT167OK topT168OK

theorem topT170OK : nodesOK topEntry topT170 = true := nodesFork topT166OK topT169OK

theorem topT171OK : nodesOK topEntry topT171 = true := nodesFork topT163OK topT170OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT172OK : nodesOK topEntry topT172 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT173OK : nodesOK topEntry topT173 = true := by
  decide +kernel

theorem topT174OK : nodesOK topEntry topT174 = true := nodesFork topT172OK topT173OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT175OK : nodesOK topEntry topT175 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT176OK : nodesOK topEntry topT176 = true := by
  decide +kernel

theorem topT177OK : nodesOK topEntry topT177 = true := nodesFork topT175OK topT176OK

theorem topT178OK : nodesOK topEntry topT178 = true := nodesFork topT174OK topT177OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT179OK : nodesOK topEntry topT179 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT180OK : nodesOK topEntry topT180 = true := by
  decide +kernel

theorem topT181OK : nodesOK topEntry topT181 = true := nodesFork topT179OK topT180OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT182OK : nodesOK topEntry topT182 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT183OK : nodesOK topEntry topT183 = true := by
  decide +kernel

theorem topT184OK : nodesOK topEntry topT184 = true := nodesFork topT182OK topT183OK

theorem topT185OK : nodesOK topEntry topT185 = true := nodesFork topT181OK topT184OK

theorem topT186OK : nodesOK topEntry topT186 = true := nodesFork topT178OK topT185OK

theorem topT187OK : nodesOK topEntry topT187 = true := nodesFork topT171OK topT186OK

theorem topT188OK : nodesOK topEntry topT188 = true := nodesFork topT156OK topT187OK

theorem topT189OK : nodesOK topEntry topT189 = true := nodesFork topT125OK topT188OK

theorem topT190OK : nodesOK topEntry topT190 = true := nodesFork topT62OK topT189OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT191OK : nodesOK topEntry topT191 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT192OK : nodesOK topEntry topT192 = true := by
  decide +kernel

theorem topT193OK : nodesOK topEntry topT193 = true := nodesFork topT191OK topT192OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT194OK : nodesOK topEntry topT194 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT195OK : nodesOK topEntry topT195 = true := by
  decide +kernel

theorem topT196OK : nodesOK topEntry topT196 = true := nodesFork topT194OK topT195OK

theorem topT197OK : nodesOK topEntry topT197 = true := nodesFork topT193OK topT196OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT198OK : nodesOK topEntry topT198 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT199OK : nodesOK topEntry topT199 = true := by
  decide +kernel

theorem topT200OK : nodesOK topEntry topT200 = true := nodesFork topT198OK topT199OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT201OK : nodesOK topEntry topT201 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT202OK : nodesOK topEntry topT202 = true := by
  decide +kernel

theorem topT203OK : nodesOK topEntry topT203 = true := nodesFork topT201OK topT202OK

theorem topT204OK : nodesOK topEntry topT204 = true := nodesFork topT200OK topT203OK

theorem topT205OK : nodesOK topEntry topT205 = true := nodesFork topT197OK topT204OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT206OK : nodesOK topEntry topT206 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT207OK : nodesOK topEntry topT207 = true := by
  decide +kernel

theorem topT208OK : nodesOK topEntry topT208 = true := nodesFork topT206OK topT207OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT209OK : nodesOK topEntry topT209 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT210OK : nodesOK topEntry topT210 = true := by
  decide +kernel

theorem topT211OK : nodesOK topEntry topT211 = true := nodesFork topT209OK topT210OK

theorem topT212OK : nodesOK topEntry topT212 = true := nodesFork topT208OK topT211OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT213OK : nodesOK topEntry topT213 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT214OK : nodesOK topEntry topT214 = true := by
  decide +kernel

theorem topT215OK : nodesOK topEntry topT215 = true := nodesFork topT213OK topT214OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT216OK : nodesOK topEntry topT216 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT217OK : nodesOK topEntry topT217 = true := by
  decide +kernel

theorem topT218OK : nodesOK topEntry topT218 = true := nodesFork topT216OK topT217OK

theorem topT219OK : nodesOK topEntry topT219 = true := nodesFork topT215OK topT218OK

theorem topT220OK : nodesOK topEntry topT220 = true := nodesFork topT212OK topT219OK

theorem topT221OK : nodesOK topEntry topT221 = true := nodesFork topT205OK topT220OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT222OK : nodesOK topEntry topT222 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT223OK : nodesOK topEntry topT223 = true := by
  decide +kernel

theorem topT224OK : nodesOK topEntry topT224 = true := nodesFork topT222OK topT223OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT225OK : nodesOK topEntry topT225 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT226OK : nodesOK topEntry topT226 = true := by
  decide +kernel

theorem topT227OK : nodesOK topEntry topT227 = true := nodesFork topT225OK topT226OK

theorem topT228OK : nodesOK topEntry topT228 = true := nodesFork topT224OK topT227OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT229OK : nodesOK topEntry topT229 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT230OK : nodesOK topEntry topT230 = true := by
  decide +kernel

theorem topT231OK : nodesOK topEntry topT231 = true := nodesFork topT229OK topT230OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT232OK : nodesOK topEntry topT232 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT233OK : nodesOK topEntry topT233 = true := by
  decide +kernel

theorem topT234OK : nodesOK topEntry topT234 = true := nodesFork topT232OK topT233OK

theorem topT235OK : nodesOK topEntry topT235 = true := nodesFork topT231OK topT234OK

theorem topT236OK : nodesOK topEntry topT236 = true := nodesFork topT228OK topT235OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT237OK : nodesOK topEntry topT237 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT238OK : nodesOK topEntry topT238 = true := by
  decide +kernel

theorem topT239OK : nodesOK topEntry topT239 = true := nodesFork topT237OK topT238OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT240OK : nodesOK topEntry topT240 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT241OK : nodesOK topEntry topT241 = true := by
  decide +kernel

theorem topT242OK : nodesOK topEntry topT242 = true := nodesFork topT240OK topT241OK

theorem topT243OK : nodesOK topEntry topT243 = true := nodesFork topT239OK topT242OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT244OK : nodesOK topEntry topT244 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT245OK : nodesOK topEntry topT245 = true := by
  decide +kernel

theorem topT246OK : nodesOK topEntry topT246 = true := nodesFork topT244OK topT245OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT247OK : nodesOK topEntry topT247 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT248OK : nodesOK topEntry topT248 = true := by
  decide +kernel

theorem topT249OK : nodesOK topEntry topT249 = true := nodesFork topT247OK topT248OK

theorem topT250OK : nodesOK topEntry topT250 = true := nodesFork topT246OK topT249OK

theorem topT251OK : nodesOK topEntry topT251 = true := nodesFork topT243OK topT250OK

theorem topT252OK : nodesOK topEntry topT252 = true := nodesFork topT236OK topT251OK

theorem topT253OK : nodesOK topEntry topT253 = true := nodesFork topT221OK topT252OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT254OK : nodesOK topEntry topT254 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT255OK : nodesOK topEntry topT255 = true := by
  decide +kernel

theorem topT256OK : nodesOK topEntry topT256 = true := nodesFork topT254OK topT255OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT257OK : nodesOK topEntry topT257 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT258OK : nodesOK topEntry topT258 = true := by
  decide +kernel

theorem topT259OK : nodesOK topEntry topT259 = true := nodesFork topT257OK topT258OK

theorem topT260OK : nodesOK topEntry topT260 = true := nodesFork topT256OK topT259OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT261OK : nodesOK topEntry topT261 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT262OK : nodesOK topEntry topT262 = true := by
  decide +kernel

theorem topT263OK : nodesOK topEntry topT263 = true := nodesFork topT261OK topT262OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT264OK : nodesOK topEntry topT264 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT265OK : nodesOK topEntry topT265 = true := by
  decide +kernel

theorem topT266OK : nodesOK topEntry topT266 = true := nodesFork topT264OK topT265OK

theorem topT267OK : nodesOK topEntry topT267 = true := nodesFork topT263OK topT266OK

theorem topT268OK : nodesOK topEntry topT268 = true := nodesFork topT260OK topT267OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT269OK : nodesOK topEntry topT269 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT270OK : nodesOK topEntry topT270 = true := by
  decide +kernel

theorem topT271OK : nodesOK topEntry topT271 = true := nodesFork topT269OK topT270OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT272OK : nodesOK topEntry topT272 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT273OK : nodesOK topEntry topT273 = true := by
  decide +kernel

theorem topT274OK : nodesOK topEntry topT274 = true := nodesFork topT272OK topT273OK

theorem topT275OK : nodesOK topEntry topT275 = true := nodesFork topT271OK topT274OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT276OK : nodesOK topEntry topT276 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT277OK : nodesOK topEntry topT277 = true := by
  decide +kernel

theorem topT278OK : nodesOK topEntry topT278 = true := nodesFork topT276OK topT277OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT279OK : nodesOK topEntry topT279 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT280OK : nodesOK topEntry topT280 = true := by
  decide +kernel

theorem topT281OK : nodesOK topEntry topT281 = true := nodesFork topT279OK topT280OK

theorem topT282OK : nodesOK topEntry topT282 = true := nodesFork topT278OK topT281OK

theorem topT283OK : nodesOK topEntry topT283 = true := nodesFork topT275OK topT282OK

theorem topT284OK : nodesOK topEntry topT284 = true := nodesFork topT268OK topT283OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT285OK : nodesOK topEntry topT285 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT286OK : nodesOK topEntry topT286 = true := by
  decide +kernel

theorem topT287OK : nodesOK topEntry topT287 = true := nodesFork topT285OK topT286OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT288OK : nodesOK topEntry topT288 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT289OK : nodesOK topEntry topT289 = true := by
  decide +kernel

theorem topT290OK : nodesOK topEntry topT290 = true := nodesFork topT288OK topT289OK

theorem topT291OK : nodesOK topEntry topT291 = true := nodesFork topT287OK topT290OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT292OK : nodesOK topEntry topT292 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT293OK : nodesOK topEntry topT293 = true := by
  decide +kernel

theorem topT294OK : nodesOK topEntry topT294 = true := nodesFork topT292OK topT293OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT295OK : nodesOK topEntry topT295 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT296OK : nodesOK topEntry topT296 = true := by
  decide +kernel

theorem topT297OK : nodesOK topEntry topT297 = true := nodesFork topT295OK topT296OK

theorem topT298OK : nodesOK topEntry topT298 = true := nodesFork topT294OK topT297OK

theorem topT299OK : nodesOK topEntry topT299 = true := nodesFork topT291OK topT298OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT300OK : nodesOK topEntry topT300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT301OK : nodesOK topEntry topT301 = true := by
  decide +kernel

theorem topT302OK : nodesOK topEntry topT302 = true := nodesFork topT300OK topT301OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT303OK : nodesOK topEntry topT303 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT304OK : nodesOK topEntry topT304 = true := by
  decide +kernel

theorem topT305OK : nodesOK topEntry topT305 = true := nodesFork topT303OK topT304OK

theorem topT306OK : nodesOK topEntry topT306 = true := nodesFork topT302OK topT305OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT307OK : nodesOK topEntry topT307 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT308OK : nodesOK topEntry topT308 = true := by
  decide +kernel

theorem topT309OK : nodesOK topEntry topT309 = true := nodesFork topT307OK topT308OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT310OK : nodesOK topEntry topT310 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT311OK : nodesOK topEntry topT311 = true := by
  decide +kernel

theorem topT312OK : nodesOK topEntry topT312 = true := nodesFork topT310OK topT311OK

theorem topT313OK : nodesOK topEntry topT313 = true := nodesFork topT309OK topT312OK

theorem topT314OK : nodesOK topEntry topT314 = true := nodesFork topT306OK topT313OK

theorem topT315OK : nodesOK topEntry topT315 = true := nodesFork topT299OK topT314OK

theorem topT316OK : nodesOK topEntry topT316 = true := nodesFork topT284OK topT315OK

theorem topT317OK : nodesOK topEntry topT317 = true := nodesFork topT253OK topT316OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT318OK : nodesOK topEntry topT318 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT319OK : nodesOK topEntry topT319 = true := by
  decide +kernel

theorem topT320OK : nodesOK topEntry topT320 = true := nodesFork topT318OK topT319OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT321OK : nodesOK topEntry topT321 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT322OK : nodesOK topEntry topT322 = true := by
  decide +kernel

theorem topT323OK : nodesOK topEntry topT323 = true := nodesFork topT321OK topT322OK

theorem topT324OK : nodesOK topEntry topT324 = true := nodesFork topT320OK topT323OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT325OK : nodesOK topEntry topT325 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT326OK : nodesOK topEntry topT326 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT327OK : nodesOK topEntry topT327 = true := by
  decide +kernel

theorem topT328OK : nodesOK topEntry topT328 = true := nodesFork topT326OK topT327OK

theorem topT329OK : nodesOK topEntry topT329 = true := nodesFork topT325OK topT328OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT330OK : nodesOK topEntry topT330 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT331OK : nodesOK topEntry topT331 = true := by
  decide +kernel

theorem topT332OK : nodesOK topEntry topT332 = true := nodesFork topT330OK topT331OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT333OK : nodesOK topEntry topT333 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT334OK : nodesOK topEntry topT334 = true := by
  decide +kernel

theorem topT335OK : nodesOK topEntry topT335 = true := nodesFork topT333OK topT334OK

theorem topT336OK : nodesOK topEntry topT336 = true := nodesFork topT332OK topT335OK

theorem topT337OK : nodesOK topEntry topT337 = true := nodesFork topT329OK topT336OK

theorem topT338OK : nodesOK topEntry topT338 = true := nodesFork topT324OK topT337OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT339OK : nodesOK topEntry topT339 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT340OK : nodesOK topEntry topT340 = true := by
  decide +kernel

theorem topT341OK : nodesOK topEntry topT341 = true := nodesFork topT339OK topT340OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT342OK : nodesOK topEntry topT342 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT343OK : nodesOK topEntry topT343 = true := by
  decide +kernel

theorem topT344OK : nodesOK topEntry topT344 = true := nodesFork topT342OK topT343OK

theorem topT345OK : nodesOK topEntry topT345 = true := nodesFork topT341OK topT344OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT346OK : nodesOK topEntry topT346 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT347OK : nodesOK topEntry topT347 = true := by
  decide +kernel

theorem topT348OK : nodesOK topEntry topT348 = true := nodesFork topT346OK topT347OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT349OK : nodesOK topEntry topT349 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT350OK : nodesOK topEntry topT350 = true := by
  decide +kernel

theorem topT351OK : nodesOK topEntry topT351 = true := nodesFork topT349OK topT350OK

theorem topT352OK : nodesOK topEntry topT352 = true := nodesFork topT348OK topT351OK

theorem topT353OK : nodesOK topEntry topT353 = true := nodesFork topT345OK topT352OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT354OK : nodesOK topEntry topT354 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT355OK : nodesOK topEntry topT355 = true := by
  decide +kernel

theorem topT356OK : nodesOK topEntry topT356 = true := nodesFork topT354OK topT355OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT357OK : nodesOK topEntry topT357 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT358OK : nodesOK topEntry topT358 = true := by
  decide +kernel

theorem topT359OK : nodesOK topEntry topT359 = true := nodesFork topT357OK topT358OK

theorem topT360OK : nodesOK topEntry topT360 = true := nodesFork topT356OK topT359OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT361OK : nodesOK topEntry topT361 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT362OK : nodesOK topEntry topT362 = true := by
  decide +kernel

theorem topT363OK : nodesOK topEntry topT363 = true := nodesFork topT361OK topT362OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT364OK : nodesOK topEntry topT364 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT365OK : nodesOK topEntry topT365 = true := by
  decide +kernel

theorem topT366OK : nodesOK topEntry topT366 = true := nodesFork topT364OK topT365OK

theorem topT367OK : nodesOK topEntry topT367 = true := nodesFork topT363OK topT366OK

theorem topT368OK : nodesOK topEntry topT368 = true := nodesFork topT360OK topT367OK

theorem topT369OK : nodesOK topEntry topT369 = true := nodesFork topT353OK topT368OK

theorem topT370OK : nodesOK topEntry topT370 = true := nodesFork topT338OK topT369OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT371OK : nodesOK topEntry topT371 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT372OK : nodesOK topEntry topT372 = true := by
  decide +kernel

theorem topT373OK : nodesOK topEntry topT373 = true := nodesFork topT371OK topT372OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT374OK : nodesOK topEntry topT374 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT375OK : nodesOK topEntry topT375 = true := by
  decide +kernel

theorem topT376OK : nodesOK topEntry topT376 = true := nodesFork topT374OK topT375OK

theorem topT377OK : nodesOK topEntry topT377 = true := nodesFork topT373OK topT376OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT378OK : nodesOK topEntry topT378 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT379OK : nodesOK topEntry topT379 = true := by
  decide +kernel

theorem topT380OK : nodesOK topEntry topT380 = true := nodesFork topT378OK topT379OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT381OK : nodesOK topEntry topT381 = true := by
  decide +kernel

theorem topT382OK : nodesOK topEntry topT382 = true := nodesFork topT380OK topT381OK

theorem topT383OK : nodesOK topEntry topT383 = true := nodesFork topT377OK topT382OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT384OK : nodesOK topEntry topT384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT385OK : nodesOK topEntry topT385 = true := by
  decide +kernel

theorem topT386OK : nodesOK topEntry topT386 = true := nodesFork topT384OK topT385OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT387OK : nodesOK topEntry topT387 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT388OK : nodesOK topEntry topT388 = true := by
  decide +kernel

theorem topT389OK : nodesOK topEntry topT389 = true := nodesFork topT387OK topT388OK

theorem topT390OK : nodesOK topEntry topT390 = true := nodesFork topT386OK topT389OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT391OK : nodesOK topEntry topT391 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT392OK : nodesOK topEntry topT392 = true := by
  decide +kernel

theorem topT393OK : nodesOK topEntry topT393 = true := nodesFork topT391OK topT392OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT394OK : nodesOK topEntry topT394 = true := by
  decide +kernel

theorem topT395OK : nodesOK topEntry topT395 = true := nodesFork topT393OK topT394OK

theorem topT396OK : nodesOK topEntry topT396 = true := nodesFork topT390OK topT395OK

theorem topT397OK : nodesOK topEntry topT397 = true := nodesFork topT383OK topT396OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT398OK : nodesOK topEntry topT398 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT399OK : nodesOK topEntry topT399 = true := by
  decide +kernel

theorem topT400OK : nodesOK topEntry topT400 = true := nodesFork topT398OK topT399OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT401OK : nodesOK topEntry topT401 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT402OK : nodesOK topEntry topT402 = true := by
  decide +kernel

theorem topT403OK : nodesOK topEntry topT403 = true := nodesFork topT401OK topT402OK

theorem topT404OK : nodesOK topEntry topT404 = true := nodesFork topT400OK topT403OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT405OK : nodesOK topEntry topT405 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT406OK : nodesOK topEntry topT406 = true := by
  decide +kernel

theorem topT407OK : nodesOK topEntry topT407 = true := nodesFork topT405OK topT406OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT408OK : nodesOK topEntry topT408 = true := by
  decide +kernel

theorem topT409OK : nodesOK topEntry topT409 = true := nodesFork topT407OK topT408OK

theorem topT410OK : nodesOK topEntry topT410 = true := nodesFork topT404OK topT409OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT411OK : nodesOK topEntry topT411 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT412OK : nodesOK topEntry topT412 = true := by
  decide +kernel

theorem topT413OK : nodesOK topEntry topT413 = true := nodesFork topT411OK topT412OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT414OK : nodesOK topEntry topT414 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT415OK : nodesOK topEntry topT415 = true := by
  decide +kernel

theorem topT416OK : nodesOK topEntry topT416 = true := nodesFork topT414OK topT415OK

theorem topT417OK : nodesOK topEntry topT417 = true := nodesFork topT413OK topT416OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT418OK : nodesOK topEntry topT418 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT419OK : nodesOK topEntry topT419 = true := by
  decide +kernel

theorem topT420OK : nodesOK topEntry topT420 = true := nodesFork topT418OK topT419OK

theorem topT421OK : nodesOK topEntry topT421 = true := nodesFork topT417OK topT420OK

theorem topT422OK : nodesOK topEntry topT422 = true := nodesFork topT410OK topT421OK

theorem topT423OK : nodesOK topEntry topT423 = true := nodesFork topT397OK topT422OK

theorem topT424OK : nodesOK topEntry topT424 = true := nodesFork topT370OK topT423OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT425OK : nodesOK topEntry topT425 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT426OK : nodesOK topEntry topT426 = true := by
  decide +kernel

theorem topT427OK : nodesOK topEntry topT427 = true := nodesFork topT425OK topT426OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT428OK : nodesOK topEntry topT428 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT429OK : nodesOK topEntry topT429 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT430OK : nodesOK topEntry topT430 = true := by
  decide +kernel

theorem topT431OK : nodesOK topEntry topT431 = true := nodesFork topT429OK topT430OK

theorem topT432OK : nodesOK topEntry topT432 = true := nodesFork topT428OK topT431OK

theorem topT433OK : nodesOK topEntry topT433 = true := nodesFork topT427OK topT432OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT434OK : nodesOK topEntry topT434 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT435OK : nodesOK topEntry topT435 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT436OK : nodesOK topEntry topT436 = true := by
  decide +kernel

theorem topT437OK : nodesOK topEntry topT437 = true := nodesFork topT435OK topT436OK

theorem topT438OK : nodesOK topEntry topT438 = true := nodesFork topT434OK topT437OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT439OK : nodesOK topEntry topT439 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT440OK : nodesOK topEntry topT440 = true := by
  decide +kernel

theorem topT441OK : nodesOK topEntry topT441 = true := nodesFork topT439OK topT440OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT442OK : nodesOK topEntry topT442 = true := by
  decide +kernel

theorem topT443OK : nodesOK topEntry topT443 = true := nodesFork topT441OK topT442OK

theorem topT444OK : nodesOK topEntry topT444 = true := nodesFork topT438OK topT443OK

theorem topT445OK : nodesOK topEntry topT445 = true := nodesFork topT433OK topT444OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT446OK : nodesOK topEntry topT446 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT447OK : nodesOK topEntry topT447 = true := by
  decide +kernel

theorem topT448OK : nodesOK topEntry topT448 = true := nodesFork topT446OK topT447OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT449OK : nodesOK topEntry topT449 = true := by
  decide +kernel

theorem topT450OK : nodesOK topEntry topT450 = true := nodesFork topT448OK topT449OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT451OK : nodesOK topEntry topT451 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT452OK : nodesOK topEntry topT452 = true := by
  decide +kernel

theorem topT453OK : nodesOK topEntry topT453 = true := nodesFork topT451OK topT452OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT454OK : nodesOK topEntry topT454 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT455OK : nodesOK topEntry topT455 = true := by
  decide +kernel

theorem topT456OK : nodesOK topEntry topT456 = true := nodesFork topT454OK topT455OK

theorem topT457OK : nodesOK topEntry topT457 = true := nodesFork topT453OK topT456OK

theorem topT458OK : nodesOK topEntry topT458 = true := nodesFork topT450OK topT457OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT459OK : nodesOK topEntry topT459 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT460OK : nodesOK topEntry topT460 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT461OK : nodesOK topEntry topT461 = true := by
  decide +kernel

theorem topT462OK : nodesOK topEntry topT462 = true := nodesFork topT460OK topT461OK

theorem topT463OK : nodesOK topEntry topT463 = true := nodesFork topT459OK topT462OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT464OK : nodesOK topEntry topT464 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT465OK : nodesOK topEntry topT465 = true := by
  decide +kernel

theorem topT466OK : nodesOK topEntry topT466 = true := nodesFork topT464OK topT465OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT467OK : nodesOK topEntry topT467 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT468OK : nodesOK topEntry topT468 = true := by
  decide +kernel

theorem topT469OK : nodesOK topEntry topT469 = true := nodesFork topT467OK topT468OK

theorem topT470OK : nodesOK topEntry topT470 = true := nodesFork topT466OK topT469OK

theorem topT471OK : nodesOK topEntry topT471 = true := nodesFork topT463OK topT470OK

theorem topT472OK : nodesOK topEntry topT472 = true := nodesFork topT458OK topT471OK

theorem topT473OK : nodesOK topEntry topT473 = true := nodesFork topT445OK topT472OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT474OK : nodesOK topEntry topT474 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT475OK : nodesOK topEntry topT475 = true := by
  decide +kernel

theorem topT476OK : nodesOK topEntry topT476 = true := nodesFork topT474OK topT475OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT477OK : nodesOK topEntry topT477 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT478OK : nodesOK topEntry topT478 = true := by
  decide +kernel

theorem topT479OK : nodesOK topEntry topT479 = true := nodesFork topT477OK topT478OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT480OK : nodesOK topEntry topT480 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT481OK : nodesOK topEntry topT481 = true := by
  decide +kernel

theorem topT482OK : nodesOK topEntry topT482 = true := nodesFork topT480OK topT481OK

theorem topT483OK : nodesOK topEntry topT483 = true := nodesFork topT479OK topT482OK

theorem topT484OK : nodesOK topEntry topT484 = true := nodesFork topT476OK topT483OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT485OK : nodesOK topEntry topT485 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT486OK : nodesOK topEntry topT486 = true := by
  decide +kernel

theorem topT487OK : nodesOK topEntry topT487 = true := nodesFork topT485OK topT486OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT488OK : nodesOK topEntry topT488 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT489OK : nodesOK topEntry topT489 = true := by
  decide +kernel

theorem topT490OK : nodesOK topEntry topT490 = true := nodesFork topT488OK topT489OK

theorem topT491OK : nodesOK topEntry topT491 = true := nodesFork topT487OK topT490OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT492OK : nodesOK topEntry topT492 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT493OK : nodesOK topEntry topT493 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT494OK : nodesOK topEntry topT494 = true := by
  decide +kernel

theorem topT495OK : nodesOK topEntry topT495 = true := nodesFork topT493OK topT494OK

theorem topT496OK : nodesOK topEntry topT496 = true := nodesFork topT492OK topT495OK

theorem topT497OK : nodesOK topEntry topT497 = true := nodesFork topT491OK topT496OK

theorem topT498OK : nodesOK topEntry topT498 = true := nodesFork topT484OK topT497OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT499OK : nodesOK topEntry topT499 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT500OK : nodesOK topEntry topT500 = true := by
  decide +kernel

theorem topT501OK : nodesOK topEntry topT501 = true := nodesFork topT499OK topT500OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT502OK : nodesOK topEntry topT502 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT503OK : nodesOK topEntry topT503 = true := by
  decide +kernel

theorem topT504OK : nodesOK topEntry topT504 = true := nodesFork topT502OK topT503OK

theorem topT505OK : nodesOK topEntry topT505 = true := nodesFork topT501OK topT504OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT506OK : nodesOK topEntry topT506 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT507OK : nodesOK topEntry topT507 = true := by
  decide +kernel

theorem topT508OK : nodesOK topEntry topT508 = true := nodesFork topT506OK topT507OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT509OK : nodesOK topEntry topT509 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT510OK : nodesOK topEntry topT510 = true := by
  decide +kernel

theorem topT511OK : nodesOK topEntry topT511 = true := nodesFork topT509OK topT510OK

theorem topT512OK : nodesOK topEntry topT512 = true := nodesFork topT508OK topT511OK

theorem topT513OK : nodesOK topEntry topT513 = true := nodesFork topT505OK topT512OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT514OK : nodesOK topEntry topT514 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT515OK : nodesOK topEntry topT515 = true := by
  decide +kernel

theorem topT516OK : nodesOK topEntry topT516 = true := nodesFork topT514OK topT515OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT517OK : nodesOK topEntry topT517 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT518OK : nodesOK topEntry topT518 = true := by
  decide +kernel

theorem topT519OK : nodesOK topEntry topT519 = true := nodesFork topT517OK topT518OK

theorem topT520OK : nodesOK topEntry topT520 = true := nodesFork topT516OK topT519OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT521OK : nodesOK topEntry topT521 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT522OK : nodesOK topEntry topT522 = true := by
  decide +kernel

theorem topT523OK : nodesOK topEntry topT523 = true := nodesFork topT521OK topT522OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT524OK : nodesOK topEntry topT524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT525OK : nodesOK topEntry topT525 = true := by
  decide +kernel

theorem topT526OK : nodesOK topEntry topT526 = true := nodesFork topT524OK topT525OK

theorem topT527OK : nodesOK topEntry topT527 = true := nodesFork topT523OK topT526OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT528OK : nodesOK topEntry topT528 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT529OK : nodesOK topEntry topT529 = true := by
  decide +kernel

theorem topT530OK : nodesOK topEntry topT530 = true := nodesFork topT528OK topT529OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT531OK : nodesOK topEntry topT531 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topT532OK : nodesOK topEntry topT532 = true := by
  decide +kernel

theorem topT533OK : nodesOK topEntry topT533 = true := nodesFork topT531OK topT532OK

theorem topT534OK : nodesOK topEntry topT534 = true := nodesFork topT530OK topT533OK

theorem topT535OK : nodesOK topEntry topT535 = true := nodesFork topT527OK topT534OK

theorem topT536OK : nodesOK topEntry topT536 = true := nodesFork topT520OK topT535OK

theorem topT537OK : nodesOK topEntry topT537 = true := nodesFork topT513OK topT536OK

theorem topT538OK : nodesOK topEntry topT538 = true := nodesFork topT498OK topT537OK

theorem topT539OK : nodesOK topEntry topT539 = true := nodesFork topT473OK topT538OK

theorem topT540OK : nodesOK topEntry topT540 = true := nodesFork topT424OK topT539OK

theorem topT541OK : nodesOK topEntry topT541 = true := nodesFork topT317OK topT540OK

theorem topT542OK : nodesOK topEntry topT542 = true := nodesFork topT190OK topT541OK

theorem topTreeOK : nodesOK topEntry topTree = true := topT542OK

theorem topClosed : ∀ x, topTree.mem x = true → topEntry x = true := by
  intro x hx
  exact nodesGood topTree topTreeOK hx

set_option maxRecDepth 8192 in
theorem top_mask_eq : topMask = 2 ^ topRows.length - 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem top_target_eq : encL target topRows = topTarget := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem top_inputs_eq :
    (List.ofFn fun i : Fin 7 =>
      if i = 3 then 1 else if i = 4 then 2 else 4 * encL (fun x : Fin 7 → Bool => x i) topRows) =
        topInputs := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem top_primary_eq (b : Bool) :
    encL (fun x : Fin 7 → Bool => x (if b then 4 else 3)) topRows = topPrim b := by
  cases b <;> decide +kernel

set_option maxRecDepth 8192 in
theorem top_derivative_eq (b : Bool) :
    derivativeMask target (if b then 4 else 3) topRows = topDeriv b := by
  cases b <;> decide +kernel

def UniqueOr (gs : List Gate) (p : ℕ) : Prop :=
  ∃ pre G post, gs = pre ++ G :: post ∧ p ∈ G.inputs ∧ G.op = .or ∧
    (∃ j ∈ G.inputs, j ≠ p) ∧ ∀ a ∈ pre ++ post, p ∉ a.inputs

theorem reader_position {pre post : List Gate} {p i : ℕ} {G g : Gate}
    (hnot : ∀ a ∈ pre ++ post, p ∉ a.inputs)
    (atG : (pre ++ g :: post)[i]? = some G) (hmem : p ∈ G.inputs) : i = pre.length := by
  rcases lt_trichotomy i pre.length with hlt | heq | hgt
  · rw [List.getElem?_append_left hlt] at atG
    exact (hnot G (List.mem_append_left post (List.mem_of_getElem? atG)) hmem).elim
  · exact heq
  · rw [List.getElem?_append_right (by omega)] at atG
    have hd : i - pre.length = (i - pre.length - 1) + 1 := by omega
    rw [hd] at atG
    have hpost : post[i - pre.length - 1]? = some G := atG
    exact (hnot G (List.mem_append_right pre (List.mem_of_getElem? hpost)) hmem).elim

theorem read_unique_or {gs : List Gate} {p i : ℕ} {G : Gate} (h : UniqueOr gs p)
    (atG : gs[i]? = some G) (hmem : p ∈ G.inputs) :
    ∃ pre post, gs = pre ++ G :: post ∧ pre.length = i ∧ G.op = .or ∧
      (∃ j ∈ G.inputs, j ≠ p) ∧ ∀ a ∈ pre ++ post, p ∉ a.inputs := by
  obtain ⟨pre, g, post, hgs, _, hop, htwo, hnot⟩ := h
  rw [hgs] at atG
  have hpos := reader_position hnot atG hmem
  rw [List.getElem?_append_right (by omega), hpos, Nat.sub_self] at atG
  simp at atG
  subst g
  exact ⟨pre, post, hgs, hpos.symm, hop, htwo, hnot⟩

def pivot (b : Bool) : Fin 7 := if b then 4 else 3

def gateConj : GateOp → Bool
  | .and => true
  | _ => false

def gateNeg : GateOp → Bool
  | .not => true
  | _ => false

def markWire (gs : List Gate) (i : ℕ) : ℕ :=
  if i = 3 then 1 else if i = 4 then 2 else 4 * encL (val gs 7 i) topRows

theorem mark_wire_value (gs : List Gate) (i : ℕ) :
    markedValue topPrim (markWire gs i) = encL (val gs 7 i) topRows := by
  by_cases h3 : i = 3
  · subst i
    have hval := congrArg (fun f => encL f topRows) (val_input gs 7 (3 : Fin 7))
    simpa [markWire, markedValue, ← top_primary_eq false] using hval.symm
  · by_cases h4 : i = 4
    · subst i
      have hval := congrArg (fun f => encL f topRows) (val_input gs 7 (4 : Fin 7))
      simpa [markWire, markedValue, ← top_primary_eq true] using hval.symm
    · simp [markWire, h3, h4, markedValue_plain]

theorem output_not_pivot {gs : List Gate} {o : ℕ} (hev : ∀ x, val gs 7 o x = target x) (b : Bool) :
    o ≠ (pivot b).val := by
  intro h
  have e := hev (pt 7 34)
  rw [h, val_input] at e
  cases b
  · exact (show pt 7 34 (pivot false) ≠ target (pt 7 34) from by decide +kernel) e
  · exact (show pt 7 34 (pivot true) ≠ target (pt 7 34) from by decide +kernel) e

theorem pivot_gate_neutral {gs : List Gate} {o i a c : ℕ} {g : Gate}
    (hc : CleanL 7 gs) (hev : ∀ x, val gs 7 o x = target x)
    (readers : ∀ b : Bool, UniqueOr gs (pivot b).val)
    (atG : gs[i]? = some g) (hin : g.inputs = [a, c] ∨ g.inputs = [c, a]) (hne : c ≠ a)
    (b : Bool) (ha : a = (pivot b).val) :
    g.op = .or ∧ ¬ Live 7 gs o (i + 1) a ∧
      markedValue topPrim (markWire gs c) &&& topDeriv b = 0 := by
  have hamp : a ∈ g.inputs := by rcases hin with h | h <;> simp [h]
  have hcmp : c ∈ g.inputs := by rcases hin with h | h <;> simp [h]
  have hu : UniqueOr gs a := ha.symm ▸ readers b
  obtain ⟨pre, post, hgs, hi, hop, _, hno⟩ := read_unique_or hu atG hamp
  refine ⟨hop, ?_, ?_⟩
  · rintro (ho | ⟨q, hq, g', hg', hm, _⟩)
    · exact output_not_pivot hev b (ho.symm.trans ha)
    · rw [hgs] at hg'
      have hq' := reader_position hno hg' hm
      omega
  · have hl : c < 7 + pre.length := by rw [hi]; exact cleanG_lt (hc i g atG) c hcmp
    rw [mark_wire_value, ← top_derivative_eq b]
    have hmask := or_partner_mask (f := target) (p := pivot b) (pre := pre) (post := post)
      (G := g) (j := c) (o := o) topRows hop (ha ▸ hin) (ha ▸ hno) hl (ha ▸ hne)
      (output_not_pivot hev b) (hgs ▸ hev)
    exact hgs.symm ▸ hmask

theorem gate_marked_side {gs : List Gate} {o i a c : ℕ} {g : Gate}
    (hc : CleanL 7 gs) (hev : ∀ x, val gs 7 o x = target x)
    (hreader : ∀ b : Bool, UniqueOr gs (pivot b).val)
    (atG : gs[i]? = some g) (hin : g.inputs = [a, c] ∨ g.inputs = [c, a]) (hne : c ≠ a)
    [Decidable (Live 7 gs o (i + 1) a)] :
    markedSideOK topPrim topDeriv (markWire gs a) (markWire gs c)
      (gateConj g.op) (decide (Live 7 gs o (i + 1) a)) = true := by
  by_cases h3 : a = 3
  · obtain ⟨hop, hnot, hzero⟩ := pivot_gate_neutral hc hev hreader atG hin hne false h3
    have hw : markWire gs a = 1 := by simp [markWire, h3]
    rw [hw]
    simp [markedSideOK, gateConj, hop, hnot, hzero]
  · by_cases h4 : a = 4
    · obtain ⟨hop, hnot, hzero⟩ := pivot_gate_neutral hc hev hreader atG hin hne true h4
      have hw : markWire gs a = 2 := by simp [markWire, h3, h4]
      rw [hw]
      simp [markedSideOK, gateConj, hop, hnot, hzero]
    · have h1 (z : ℕ) : 4 * z ≠ 1 := by omega
      have h2 (z : ℕ) : 4 * z ≠ 2 := by omega
      simp [markWire, h3, h4, markedSideOK, h1, h2]

lemma clean_gate_restriction_form {m : Nat} {g : Gate} (h : CleanG m g) :
    Restrictions.Ok g ∧ Restrictions.vg g = g := by
  obtain ⟨op, ins⟩ := g
  rcases h with ⟨hop, j, _, hin⟩ | ⟨hop, j, k, _, _, hin⟩
  · simp only at hop hin
    subst op ins
    simp [Restrictions.Ok, Restrictions.vg]
  · simp only at hop hin
    subst ins
    rcases hop with rfl | rfl <;> simp [Restrictions.Ok, Restrictions.vg]

lemma clean_gate_restriction_of_mem {n : Nat} {gs : List Gate} (h : CleanL n gs)
    {g : Gate} (hg : g ∈ gs) : Restrictions.Ok g ∧ Restrictions.vg g = g := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hg
  exact clean_gate_restriction_form (h i g (List.getElem?_eq_some_iff.2 ⟨hi, he⟩))

def dRename : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

def eRename : Fin 6 → Fin 6 := ![0, 1, 2, 3, 5, 4]

lemma cofactorD_restore :
    (fun x : Fin 6 → Bool =>
      target ((Fin.snoc (x ∘ dRename) false) ∘ Equiv.swap (3 : Fin 7) (Fin.last 6))) = cofactorD := by
  funext x
  rw [cofactorD_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma cofactorE_restore :
    (fun x : Fin 6 → Bool =>
      target ((Fin.snoc (x ∘ eRename) false) ∘ Equiv.swap (4 : Fin 7) (Fin.last 6))) = cofactorE := by
  funext x
  rw [cofactorE_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem topOrReaders (gs : List Gate) (o : Nat) (hc : CleanL 7 gs) (hsize : gs.length ≤ 10)
    (hev : ∀ x, val gs 7 o x = target x) : ∀ b : Bool,
      UniqueOr gs ((if b then (4 : Fin 7) else 3) : Nat) := by
  let C : Circuit := ⟨gs, o⟩
  have legal : FanInTwo C := by
    intro g hg
    exact (clean_gate_restriction_of_mem hc hg).1
  have normMap : gs.map Restrictions.vg = gs := by
    calc
      gs.map Restrictions.vg = gs.map id :=
        List.map_congr_left (fun _ hg => (clean_gate_restriction_of_mem hc hg).2)
      _ = gs := List.map_id gs
  intro b
  cases b
  · have floorD (t : Nat) (ht : HasCircuitSize 6
        (fun y : Fin 6 → Bool => target ((Fin.snoc y false) ∘ Equiv.swap (3 : Fin 7) (Fin.last 6))) t) :
        10 - 1 ≤ t := by
      have hs := Restrictions.yn dRename _ t ht
      rw [cofactorD_restore] at hs
      exact lowD t hs
    have hs := Restrictions.forced_or_at 6 10 target C 3 legal hsize hev
      ⟨pt 7 32, by decide +kernel⟩ ⟨pt 6 0, pt 6 63, by decide +kernel⟩ floorD
    change UniqueOr gs 3
    have pval : (3 : Fin 7).val = 3 := by decide
    simpa only [UniqueOr, C, normMap, pval] using hs
  · have floorE (t : Nat) (ht : HasCircuitSize 6
        (fun y : Fin 6 → Bool => target ((Fin.snoc y false) ∘ Equiv.swap (4 : Fin 7) (Fin.last 6))) t) :
        10 - 1 ≤ t := by
      have hs := Restrictions.yn eRename _ t ht
      rw [cofactorE_restore] at hs
      exact lowE t hs
    have hs := Restrictions.forced_or_at 6 10 target C 4 legal hsize hev
      ⟨pt 7 4, by decide +kernel⟩ ⟨pt 6 0, pt 6 63, by decide +kernel⟩ floorE
    change UniqueOr gs 4
    have pval : (4 : Fin 7).val = 4 := by decide
    simpa only [UniqueOr, C, normMap, pval] using hs

theorem sole_operand_unmarked {gs : List Gate} {i j : ℕ} {g : Gate}
    (readers : ∀ b : Bool, UniqueOr gs (pivot b).val)
    (atG : gs[i]? = some g) (hin : ∀ k, k ∈ g.inputs ↔ k = j) (b : Bool) : j ≠ (pivot b).val := by
  intro h
  have hm : (pivot b).val ∈ g.inputs := (hin _).2 h.symm
  obtain ⟨_, _, _, _, _, ⟨k, hk, hne⟩, _⟩ := read_unique_or (readers b) atG hm
  exact hne (((hin k).1 hk).trans h)

theorem mark_single_eval {gs : List Gate} (hc : CleanL 7 gs) {i j : ℕ} {g : Gate}
    (atG : gs[i]? = some g) (hin : ∀ k, k ∈ g.inputs ↔ k = j)
    (h3 : j ≠ 3) (h4 : j ≠ 4) :
    markWire gs (7 + i) = markedUnary topPrim topMask (gateNeg g.op) (markWire gs j) := by
  have hGate : val gs 7 (7 + i) = if gateNeg g.op then invF (val gs 7 j) else val gs 7 j := by
    funext x
    rw [val_gate 7 gs i g atG (cleanG_lt (hc i g atG))]
    rcases hc i g atG with ⟨hop, a, _, hargs⟩ | ⟨hop, a, b, _, _, hargs⟩
    · have ha : a = j := (hin a).1 (by simp [hargs])
      subst a
      simp [hop, hargs, gateNeg, GateOp.eval]
    · have ha : a = j := (hin a).1 (by simp [hargs])
      have hb : b = j := (hin b).1 (by simp [hargs])
      subst a b
      rcases hop with hop | hop <;> simp [hop, hargs, gateNeg, GateOp.eval]
  have hgi3 : 7 + i ≠ 3 := by omega
  have hgi4 : 7 + i ≠ 4 := by omega
  have hw : markWire gs j = 4 * encL (val gs 7 j) topRows := by simp [markWire, h3, h4]
  rw [markWire, if_neg hgi3, if_neg hgi4, hGate]
  cases h : gateNeg g.op
  · simp [h, markedUnary, hw]
  · simp [h, markedUnary, mark_wire_value, encL_inv, top_mask_eq]

theorem mark_pair_eval {gs : List Gate} (hc : CleanL 7 gs) {i j k : ℕ} {g : Gate}
    (atG : gs[i]? = some g) (hin : g.inputs = [j, k]) :
    markWire gs (7 + i) = markedBinary topPrim (gateConj g.op) (markWire gs j) (markWire gs k) := by
  have hOps : g.op = .and ∨ g.op = .or := by
    rcases hc i g atG with ⟨_, a, _, hargs⟩ | ⟨hop, _⟩
    · rw [hin] at hargs
      have impossible := congrArg List.length hargs
      simp at impossible
    · exact hop
  have hGate : val gs 7 (7 + i) =
      if gateConj g.op then meetF (val gs 7 j) (val gs 7 k) else joinF (val gs 7 j) (val gs 7 k) := by
    funext x
    rw [val_gate 7 gs i g atG (cleanG_lt (hc i g atG))]
    rcases hOps with hop | hop <;> simp [hop, hin, gateConj, GateOp.eval]
  have hgi3 : 7 + i ≠ 3 := by omega
  have hgi4 : 7 + i ≠ 4 := by omega
  rw [markWire, if_neg hgi3, if_neg hgi4, hGate]
  cases h : gateConj g.op <;>
    simp [h, markedBinary, mark_wire_value, encL_and, encL_or]

open Classical in
theorem run_marked_circuit {gs : List Gate} {o : ℕ} (hc : CleanL 7 gs) (ho : o < 7 + gs.length)
    (hev : ∀ x, val gs 7 o x = target x) (readers : ∀ b : Bool, UniqueOr gs (pivot b).val) :
    ∃ t, t ≤ gs.length ∧ ∃ ws, ws.Sublist topInputs ∧ MarkedRun topPrim topDeriv topMask topTarget t ws := by
  let R := MarkedRun topPrim topDeriv topMask topTarget
  have h3 : o ≠ 3 := output_not_pivot hev false
  have h4 : o ≠ 4 := output_not_pivot hev true
  have hout : markWire gs o = 4 * topTarget := by
    simp [markWire, h3, h4, funext hev, top_target_eq]
  have base : R 0 [markWire gs o] := by rw [hout]; exact MarkedRun.done
  have stepOne (i : ℕ) (g : Gate) (atG : gs[i]? = some g) (j : ℕ)
      (hin : ∀ k, k ∈ g.inputs ↔ k = j) {t : ℕ} {r : List ℕ}
      (hr : R t (markWire gs (7 + i) :: kept (decide (Live 7 gs o (i + 1) j)) (markWire gs j) r)) :
      R (t + 1) (markWire gs j :: r) := by
    have h3j : j ≠ 3 := sole_operand_unmarked readers atG hin false
    have h4j : j ≠ 4 := sole_operand_unmarked readers atG hin true
    have oneOk : markedOneOK (markWire gs j) (gateNeg g.op) (decide (Live 7 gs o (i + 1) j)) = true := by
      have h1 (z : ℕ) : 4 * z ≠ 1 := by omega
      have h2 (z : ℕ) : 4 * z ≠ 2 := by omega
      simp [markedOneOK, markWire, h3j, h4j, h1, h2]
    rw [mark_single_eval hc atG hin h3j h4j] at hr
    exact MarkedRun.one _ _ oneOk hr
  have stepTwo (i : ℕ) (g : Gate) (atG : gs[i]? = some g) (j k : ℕ)
      (hin : g.inputs = [j, k]) (hne : j ≠ k) {t : ℕ} {r : List ℕ}
      (hr : R t (markWire gs (7 + i) :: kept (decide (Live 7 gs o (i + 1) j)) (markWire gs j)
        (kept (decide (Live 7 gs o (i + 1) k)) (markWire gs k) r))) :
      R (t + 1) (markWire gs j :: markWire gs k :: r) := by
    have okLeft := gate_marked_side hc hev readers atG (Or.inl hin) (Ne.symm hne)
    have okRight := gate_marked_side hc hev readers atG (Or.inr hin) hne
    have pairOk : markedTwoOK topPrim topDeriv (markWire gs j) (markWire gs k) (gateConj g.op)
        (decide (Live 7 gs o (i + 1) j)) (decide (Live 7 gs o (i + 1) k)) = true := by
      simp only [markedTwoOK, okLeft, okRight, Bool.true_and]
    rw [mark_pair_eval hc atG hin] at hr
    exact MarkedRun.two _ _ _ pairOk hr
  obtain ⟨t, ht, h⟩ := run_live_with 7 gs o hc ho (markWire gs) R base
    (fun p h => MarkedRun.perm p h) stepOne stepTwo gs.length 0 (by simp)
  refine ⟨t, ht, (liveList gs 7 o 0).map (markWire gs), ?_, h⟩
  have e : (List.range 7).map (markWire gs) = topInputs := by
    rw [← top_inputs_eq]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hi : i < 7 := by simpa using h1
      have hval : val gs 7 i = fun x => x ⟨i, hi⟩ := val_input gs 7 ⟨i, hi⟩
      simp [markWire, hval, Fin.ext_iff]
  rw [← e]
  exact (List.filter_sublist).map _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (s : ℕ) (hs : HasCircuitSize 7 target s) : 11 ≤ s := by
  by_contra hsmall
  have hs10 : s ≤ 10 := by omega
  obtain ⟨gs, o, hc, hsize, ho, hev⟩ := exists_clean 7 target s
    ⟨pt 7 127, pt 7 0, by decide +kernel⟩ hs
  have readers (b : Bool) : UniqueOr gs (pivot b).val := by
    cases b
    · exact topOrReaders gs o hc (hsize.trans hs10) hev false
    · exact topOrReaders gs o hc (hsize.trans hs10) hev true
  obtain ⟨t, ht, ws, hsub, hmark⟩ := run_marked_circuit hc ho hev readers
  exact markedCert (prim := topPrim) (der := topDeriv) (m := topMask) (y := topTarget)
    (pD := topDist) (pM := topNeg) (T := topTree) (cap := 10) (inputs := topInputs)
    (by decide +kernel) topClosed (by decide +kernel) (ht.trans (hsize.trans hs10)) hsub hmark

end PEqualNP.Outside.V_meta_105142__k11

open PEqualNP.Outside.V_meta_105142__k11 in
theorem PEqualNP.Outside.V_meta_105142__k11 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (18446744000695107528 * 18446744073709551616 + 18445899429483380736 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (18446744000695107528 * 18446744073709551616 + 18445899429483380736 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨upper, lower⟩
