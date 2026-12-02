import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124607__k13.Wires
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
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

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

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

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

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

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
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

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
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
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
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
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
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
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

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

end PEqualNP.Outside.V_meta_124607__k13.Wires

namespace PEqualNP.Outside.V_meta_124607__k13
theorem ignoreLast {n : ℕ} {F : (Fin (n+1) → Bool) → Bool}
    (h : ¬ ∃ v, F (Function.update v (Fin.last n) (!v (Fin.last n))) ≠ F v)
    {a b : Fin (n+1) → Bool} (agr : ∀ j : Fin n, a j.castSucc = b j.castSucc) : F a = F b := by
  by_cases eqv : a (Fin.last n) = b (Fin.last n)
  · apply congrArg F
    funext j
    exact Fin.lastCases eqv agr j
  · have hlast : (!a (Fin.last n)) = b (Fin.last n) := by
      cases ha : a (Fin.last n) <;> cases hb : b (Fin.last n) <;> simp_all
    have eqb : Function.update a (Fin.last n) (!a (Fin.last n)) = b := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Function.update_self] using hlast
      · simpa [Function.update_of_ne (Fin.castSucc_ne_last i)] using agr i
    by_contra hh
    exact h ⟨a, by rwa [eqb, ne_comm]⟩
end PEqualNP.Outside.V_meta_124607__k13
namespace PEqualNP.Outside.V_meta_124607__k13.Engine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_of_chunks {α : Type} (L : List α) (p : α → Bool) (n m : ℕ) (hn : 0 < n)
    (h : ∀ i < m, ((L.drop (i * n)).take n).all p = true) (hl : L.length ≤ m * n) : L.all p = true := by
  rw [List.all_eq_true]; intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hjm : j / n < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hr : j % n < n := Nat.mod_lt _ hn
  have he : j / n * n + j % n = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j n
  refine List.all_eq_true.mp (h (j / n) hjm) _ (List.mem_iff_getElem.mpr ⟨j % n, ?_, ?_⟩)
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop, he]

end Lists

section FastP

def P : ℕ := 150
def M60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)
def P60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000000 60) 0x0) 60) 0x0)
def M2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)
def NGOAL : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffff 60) 0xfffffffffffffff) 60) 0xfffffffc0000000) 60) 0x0) 60) 0x0)
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

end CircP
end PEqualNP.Outside.V_meta_124607__k13.Engine

namespace PEqualNP.Outside.V_meta_124607__k13.RootSSSS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 16) (j : Fin 8) : Bool := (![17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 68, 72, 129, 130, 132, 136] : Fin 16 → Nat) i |>.testBit j.val
def y (i : Fin 16) : Bool := (40508 : Nat).testBit i.val
open PEqualNP.Outside.V_meta_124607__k13.Engine
def rows2P : List (Fin 16) := [2,2,2,2,2,2,2,3,3,3,3,3,3,3,4,4,4,4,4,4,4,5,5,5,5,5,5,5,9,9,9,9,9,9,9,10,10,10,10,10,10,10,11,11,11,11,11,11,11,12,12,12,12,12,12,12,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0,1,6,7,8,13,14,0,1,6,7,8,13,14,0,1,6,7,8,13,14,0,1,6,7,8,13,14,0,1,6,7,8,13,14,0,1,6,7,8,13,14,0,1,6,7,8,13,14,0,1,6,7,8,13,14,0,1,6,7,8,13,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14]
def oneRow (i : Fin 16) := List.ofFn (x i)
def X2P := rows2P.map oneRow
def INP2P : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44891224 60) 0x489122440000000) 60) 0x0) 60) 0xfe0000001fc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x89122448 60) 0x912244880000000) 60) 0x0) 60) 0x7ffe00000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffff 60) 0xfffffff12244891) 60) 0x224489100000000) 60) 0x0) 60) 0x3f80000007f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20408102 60) 0x4081023fffffff) 60) 0xfffffffffffffff) 60) 0xf01fc0000003f80),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc183060 60) 0xc183060c0000000) 60) 0x0) 60) 0x3fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c183 60) 0x60c18300000000) 60) 0x0) 60) 0xfffc000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40810204 60) 0x81020400000000) 60) 0x0) 60) 0x1fffff0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffff 60) 0xfffffff83060c18) 60) 0x3060c183fffffff) 60) 0xfffffffffffffff) 60) 0xffe000000000000)]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (8 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (8 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 8 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 8 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 8).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map y) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok_len : (ROOTS).length ≤ 2 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_1 : (((ROOTS).drop (0 * 16)).take 16).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_2 : (((ROOTS).drop (1 * 16)).take 16).all (fun l => !nopt 8 l) = true := by decide +kernel
lemma roots_ok : (ROOTS).all (fun l => !nopt 8 l) = true := by
  refine all_of_chunks (ROOTS) _ 16 2 (by omega) (fun i hi => ?_) roots_ok_len
  match i, hi with
  | 0, _ => exact part_1
  | 1, _ => exact part_2
  | j + 2, h => exact absurd h (by omega)
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 8 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 8 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 8)
    (hrep : ∀ i, C.eval (List.ofFn (x i)) = y i) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 8
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildP C.gates hF 8 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 8 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 8 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (8 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 8) (fits : ∀ i, f (x i) = y i) : False := by
  obtain ⟨C, basis, hs, hv⟩ := sz
  apply refute_core C (fun g hg => ⟨(basis g hg).1, (basis g hg).2, by simp [NT]⟩) hs
  exact fun i => (hv (x i)).trans (fits i)
end PEqualNP.Outside.V_meta_124607__k13.RootSSSS

namespace PEqualNP.Outside.V_meta_124607__k13.RootSSSI
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 20) (j : Fin 8) : Bool := (![1, 2, 4, 8, 17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 68, 72, 129, 130, 132, 136] : Fin 20 → Nat) i |>.testBit j.val
def y (i : Fin 20) : Bool := (648129 : Nat).testBit i.val
open PEqualNP.Outside.V_meta_124607__k13.Engine
def rows2P : List (Fin 20) := [0,0,0,0,0,0,0,0,0,0,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9,13,13,13,13,13,13,13,13,13,13,14,14,14,14,14,14,14,14,14,14,15,15,15,15,15,15,15,15,15,15,16,16,16,16,16,16,16,16,16,16,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,1,2,3,4,5,10,11,12,17,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
def oneRow (i : Fin 20) := List.ofFn (x i)
def X2P := rows2P.map oneRow
def INP2P : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x88 60) 0x220882208822088) 60) 0x220882200000000) 60) 0x3ff00000) 60) 0xffc00003ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x111 60) 0x445114451144511) 60) 0x445114440000000) 60) 0x0) 60) 0xfffff0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffe22 60) 0x88a2288a2288a22) 60) 0x88a228880000000) 60) 0x3ff) 60) 0xffc00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44 60) 0x110441104411044) 60) 0x11044113fffffff) 60) 0xfffffffc00ffc00) 60) 0x3ff00000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18 60) 0x60180601806018) 60) 0x60180600000000) 60) 0x0) 60) 0x3ffffc00),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60 60) 0x180601806018060) 60) 0x180601800000000) 60) 0x0) 60) 0x3ffffc0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80 60) 0x200802008020080) 60) 0x200802000000000) 60) 0xfffff) 60) 0xffc000000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffff00 60) 0xc0300c0300c0300) 60) 0xc0300c03fffffff) 60) 0xffffffffff00000) 60) 0x0)]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 8 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 8).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map y) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok : (ROOTS).all (fun l => !nopt 9 l) = true := by decide +kernel
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 9 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : ∀ i, C.eval (List.ofFn (x i)) = y i) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 8
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildP C.gates hF 8 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 9 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 9 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (9 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 9) (fits : ∀ i, f (x i) = y i) : False := by
  obtain ⟨C, basis, hs, hv⟩ := sz
  apply refute_core C (fun g hg => ⟨(basis g hg).1, (basis g hg).2, by simp [NT]⟩) hs
  exact fun i => (hv (x i)).trans (fits i)
end PEqualNP.Outside.V_meta_124607__k13.RootSSSI

namespace PEqualNP.Outside.V_meta_124607__k13.RootSSS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 20) (j : Fin 9) : Bool := (![17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 68, 72, 129, 130, 132, 136, 257, 258, 260, 264] : Fin 20 → Nat) i |>.testBit j.val
def y (i : Fin 20) : Bool := (647964 : Nat).testBit i.val
def perm : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 8, 5, 6, 7]
def ss : Fin 16 → Fin 20 := ![0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSSS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootSSSS.y i := by decide +kernel
def ii : Fin 20 → Fin 20 := ![4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSSI.x i) (x (ii i) 5) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootSSSI.y i := by decide +kernel
theorem impossible (f : (Fin 9 → Bool) → Bool) (sz : HasCircuitSize 9 f 9) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 9 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 9 F 9 := Wires.relabel_size perm f 9 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSSS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootSSSS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 9 → Bool, F (Function.update v (Fin.last 8) (!v (Fin.last 8))) ≠ F v
  · have nc : ∃ a z : Fin 8 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootSSSS.x 2, PEqualNP.Outside.V_meta_124607__k13.RootSSSS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 8 F false 9 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootSSSS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 9 → Fin 8 := Fin.snoc id (0 : Fin 8)
    have sz' := Wires.relabel_size pick F 9 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootSSSI.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootSSSI.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSSI.x i) (x (ii i) 5)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootSSS

namespace PEqualNP.Outside.V_meta_124607__k13.RootSSIS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 20) (j : Fin 8) : Bool := (![8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 132] : Fin 20 → Nat) i |>.testBit j.val
def y (i : Fin 20) : Bool := (710184 : Nat).testBit i.val
open PEqualNP.Outside.V_meta_124607__k13.Engine
def rows2P : List (Fin 20) := [3,3,3,3,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5,5,5,5,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10,10,12,12,12,12,12,12,12,12,12,12,12,14,14,14,14,14,14,14,14,14,14,14,15,15,15,15,15,15,15,15,15,15,15,17,17,17,17,17,17,17,17,17,17,17,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,0,1,2,4,6,7,8,11,13,16,18,0,1,2,4,6,7,8,11,13,16,18,0,1,2,4,6,7,8,11,13,16,18,0,1,2,4,6,7,8,11,13,16,18,0,1,2,4,6,7,8,11,13,16,18,0,1,2,4,6,7,8,11,13,16,18,0,1,2,4,6,7,8,11,13,16,18,0,1,2,4,6,7,8,11,13,16,18,0,1,2,4,6,7,8,11,13,16,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
def oneRow (i : Fin 20) := List.ofFn (x i)
def X2P := rows2P.map oneRow
def INP2P : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x881102204408811) 60) 0x22044080000000) 60) 0xffe0000) 60) 0x1fffff800),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffff05 60) 0x20a4148290520a4) 60) 0x148290500000000) 60) 0x3f) 60) 0xf800ffe00000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28 60) 0x500a0140280500) 60) 0xa0140283fffffff) 60) 0xffffffff001ffc0) 60) 0x7ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xc0380700e01c038) 60) 0x700e01c0000000) 60) 0x0) 60) 0x7ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe 60) 0x1c0380700e01c0) 60) 0x380700e00000000) 60) 0x0) 60) 0x3ff800),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30 60) 0x600c0180300600) 60) 0xc01803000000000) 60) 0x0) 60) 0xfffffc00000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x80100200400801) 60) 0x2004000000000) 60) 0x1ffff) 60) 0xffff00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffff80 60) 0x300600c01803006) 60) 0xc01803fffffff) 60) 0xffffffffffe0000) 60) 0x0)]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 8 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 8).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map y) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok_len : (ROOTS).length ≤ 6 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_1 : (((ROOTS).drop (0 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_2 : (((ROOTS).drop (1 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_3 : (((ROOTS).drop (2 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_4 : (((ROOTS).drop (3 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_5 : (((ROOTS).drop (4 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_6 : (((ROOTS).drop (5 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
lemma roots_ok : (ROOTS).all (fun l => !nopt 9 l) = true := by
  refine all_of_chunks (ROOTS) _ 1 6 (by omega) (fun i hi => ?_) roots_ok_len
  match i, hi with
  | 0, _ => exact part_1
  | 1, _ => exact part_2
  | 2, _ => exact part_3
  | 3, _ => exact part_4
  | 4, _ => exact part_5
  | 5, _ => exact part_6
  | j + 6, h => exact absurd h (by omega)
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 9 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : ∀ i, C.eval (List.ofFn (x i)) = y i) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 8
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildP C.gates hF 8 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 9 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 9 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (9 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 9) (fits : ∀ i, f (x i) = y i) : False := by
  obtain ⟨C, basis, hs, hv⟩ := sz
  apply refute_core C (fun g hg => ⟨(basis g hg).1, (basis g hg).2, by simp [NT]⟩) hs
  exact fun i => (hv (x i)).trans (fits i)
end PEqualNP.Outside.V_meta_124607__k13.RootSSIS

namespace PEqualNP.Outside.V_meta_124607__k13.RootSSII
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 21) (j : Fin 8) : Bool := (![8, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 132] : Fin 21 → Nat) i |>.testBit j.val
def y (i : Fin 21) : Bool := (1420370 : Nat).testBit i.val
theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  have eqv : x 0 = x 1 := by decide +kernel
  have h := (fits 0).symm.trans ((congrArg f eqv).trans (fits 1))
  exact (by decide : y 0 ≠ y 1) h
end PEqualNP.Outside.V_meta_124607__k13.RootSSII

namespace PEqualNP.Outside.V_meta_124607__k13.RootSSI
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 25) (j : Fin 9) : Bool := (![16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 64, 65, 66, 68, 72, 128, 129, 130, 132, 136, 256, 257, 258, 260, 264] : Fin 25 → Nat) i |>.testBit j.val
def y (i : Fin 25) : Bool := (19830872 : Nat).testBit i.val
def perm : Fin 9 → Fin 9 := ![0, 1, 8, 2, 3, 4, 5, 6, 7]
def ss : Fin 20 → Fin 25 := ![0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSIS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootSSIS.y i := by decide +kernel
def ii : Fin 21 → Fin 25 := ![0, 3, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSII.x i) (x (ii i) 2) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootSSII.y i := by decide +kernel
theorem impossible (f : (Fin 9 → Bool) → Bool) (sz : HasCircuitSize 9 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 9 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 9 F 10 := Wires.relabel_size perm f 10 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSIS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootSSIS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 9 → Bool, F (Function.update v (Fin.last 8) (!v (Fin.last 8))) ≠ F v
  · have nc : ∃ a z : Fin 8 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootSSIS.x 3, PEqualNP.Outside.V_meta_124607__k13.RootSSIS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 8 F false 10 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootSSIS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 9 → Fin 8 := Fin.snoc id (0 : Fin 8)
    have sz' := Wires.relabel_size pick F 10 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootSSII.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootSSII.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSII.x i) (x (ii i) 2)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootSSI

namespace PEqualNP.Outside.V_meta_124607__k13.RootSS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 25) (j : Fin 10) : Bool := (![33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 516, 520, 528] : Fin 25 → Nat) i |>.testBit j.val
def y (i : Fin 25) : Bool := (10423340 : Nat).testBit i.val
def perm : Fin 10 → Fin 10 := ![0, 1, 2, 3, 9, 4, 5, 6, 7, 8]
def ss : Fin 20 → Fin 25 := ![0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootSSS.y i := by decide +kernel
def ii : Fin 25 → Fin 25 := ![4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSI.x i) (x (ii i) 4) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootSSI.y i := by decide +kernel
theorem impossible (f : (Fin 10 → Bool) → Bool) (sz : HasCircuitSize 10 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 10 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 10 F 10 := Wires.relabel_size perm f 10 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootSSS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 10 → Bool, F (Function.update v (Fin.last 9) (!v (Fin.last 9))) ≠ F v
  · have nc : ∃ a z : Fin 9 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootSSS.x 2, PEqualNP.Outside.V_meta_124607__k13.RootSSS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 9 F false 10 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootSSS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 10 → Fin 9 := Fin.snoc id (0 : Fin 9)
    have sz' := Wires.relabel_size pick F 10 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootSSI.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootSSI.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSSI.x i) (x (ii i) 4)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootSS

namespace PEqualNP.Outside.V_meta_124607__k13.RootSISS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 20) (j : Fin 8) : Bool := (![1, 2, 4, 8, 16, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144] : Fin 20 → Nat) i |>.testBit j.val
def y (i : Fin 20) : Bool := (326018 : Nat).testBit i.val
open PEqualNP.Outside.V_meta_124607__k13.Engine
def rows2P : List (Fin 20) := [1,1,1,1,1,1,1,1,1,1,1,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,8,11,11,11,11,11,11,11,11,11,11,11,12,12,12,12,12,12,12,12,12,12,12,13,13,13,13,13,13,13,13,13,13,13,14,14,14,14,14,14,14,14,14,14,14,15,15,15,15,15,15,15,15,15,15,15,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,0,2,3,4,5,6,9,10,16,17,19,0,2,3,4,5,6,9,10,16,17,19,0,2,3,4,5,6,9,10,16,17,19,0,2,3,4,5,6,9,10,16,17,19,0,2,3,4,5,6,9,10,16,17,19,0,2,3,4,5,6,9,10,16,17,19,0,2,3,4,5,6,9,10,16,17,19,0,2,3,4,5,6,9,10,16,17,19,0,2,3,4,5,6,9,10,16,17,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19]
def oneRow (i : Fin 20) := List.ofFn (x i)
def X2P := rows2P.map oneRow
def INP2P : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24 60) 0x448891122244488) 60) 0x911222440000000) 60) 0xffe0000) 60) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48 60) 0x90120240480901) 60) 0x202404800000000) 60) 0x0) 60) 0xffe000007ff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80 60) 0x901202404809012) 60) 0x24048080000000) 60) 0x0) 60) 0x7ff000003ff800),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x2004008010020) 60) 0x4008013fffffff) 60) 0xffffffff000003f) 60) 0xf800001ffc00000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffff12 60) 0x224448891122244) 60) 0x488911200000000) 60) 0x1ffc0) 60) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c 60) 0x380700e01c0380) 60) 0x700e01c00000000) 60) 0x0) 60) 0x1fffff800),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20 60) 0x40080100200400) 60) 0x801002000000000) 60) 0x1ffff) 60) 0xffffffe00000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffc0 60) 0x380700e01c03807) 60) 0xe01c03fffffff) 60) 0xffffffffffe0000) 60) 0x0)]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 8 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 8).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map y) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok : (ROOTS).all (fun l => !nopt 9 l) = true := by decide +kernel
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 9 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : ∀ i, C.eval (List.ofFn (x i)) = y i) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 8
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildP C.gates hF 8 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 9 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 9 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (9 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 9) (fits : ∀ i, f (x i) = y i) : False := by
  obtain ⟨C, basis, hs, hv⟩ := sz
  apply refute_core C (fun g hg => ⟨(basis g hg).1, (basis g hg).2, by simp [NT]⟩) hs
  exact fun i => (hv (x i)).trans (fits i)
end PEqualNP.Outside.V_meta_124607__k13.RootSISS

namespace PEqualNP.Outside.V_meta_124607__k13.RootSISI
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 21) (j : Fin 8) : Bool := (![1, 1, 2, 4, 8, 16, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144] : Fin 21 → Nat) i |>.testBit j.val
def y (i : Fin 21) : Bool := (652038 : Nat).testBit i.val
theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  have eqv : x 0 = x 1 := by decide +kernel
  have h := (fits 0).symm.trans ((congrArg f eqv).trans (fits 1))
  exact (by decide : y 0 ≠ y 1) h
end PEqualNP.Outside.V_meta_124607__k13.RootSISI

namespace PEqualNP.Outside.V_meta_124607__k13.RootSIS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 25) (j : Fin 9) : Bool := (![1, 2, 4, 8, 16, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272] : Fin 25 → Nat) i |>.testBit j.val
def y (i : Fin 25) : Bool := (10423682 : Nat).testBit i.val
def perm : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 5, 8, 6, 7]
def ss : Fin 20 → Fin 25 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSISS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootSISS.y i := by decide +kernel
def ii : Fin 21 → Fin 25 := ![0, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSISI.x i) (x (ii i) 6) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootSISI.y i := by decide +kernel
theorem impossible (f : (Fin 9 → Bool) → Bool) (sz : HasCircuitSize 9 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 9 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 9 F 10 := Wires.relabel_size perm f 10 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSISS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootSISS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 9 → Bool, F (Function.update v (Fin.last 8) (!v (Fin.last 8))) ≠ F v
  · have nc : ∃ a z : Fin 8 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootSISS.x 1, PEqualNP.Outside.V_meta_124607__k13.RootSISS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 8 F false 10 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootSISS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 9 → Fin 8 := Fin.snoc id (0 : Fin 8)
    have sz' := Wires.relabel_size pick F 10 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootSISI.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootSISI.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSISI.x i) (x (ii i) 6)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootSIS

namespace PEqualNP.Outside.V_meta_124607__k13.RootSII
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 27) (j : Fin 9) : Bool := (![1, 1, 2, 2, 4, 8, 16, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272] : Fin 27 → Nat) i |>.testBit j.val
def y (i : Fin 27) : Bool := (41694730 : Nat).testBit i.val
theorem impossible (f : (Fin 9 → Bool) → Bool) (sz : HasCircuitSize 9 f 11) (fits : ∀ i, f (x i) = y i) : False := by
  have eqv : x 0 = x 1 := by decide +kernel
  have h := (fits 0).symm.trans ((congrArg f eqv).trans (fits 1))
  exact (by decide : y 0 ≠ y 1) h
end PEqualNP.Outside.V_meta_124607__k13.RootSII

namespace PEqualNP.Outside.V_meta_124607__k13.RootSI
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 30) (j : Fin 10) : Bool := (![1, 2, 4, 8, 16, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 516, 520, 528] : Fin 30 → Nat) i |>.testBit j.val
def y (i : Fin 30) : Bool := (333546882 : Nat).testBit i.val
def perm : Fin 10 → Fin 10 := ![0, 1, 2, 3, 4, 5, 9, 6, 7, 8]
def ss : Fin 25 → Fin 30 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSIS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootSIS.y i := by decide +kernel
def ii : Fin 27 → Fin 30 := ![0, 10, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSII.x i) (x (ii i) 6) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootSII.y i := by decide +kernel
theorem impossible (f : (Fin 10 → Bool) → Bool) (sz : HasCircuitSize 10 f 11) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 10 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 10 F 11 := Wires.relabel_size perm f 11 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSIS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootSIS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 10 → Bool, F (Function.update v (Fin.last 9) (!v (Fin.last 9))) ≠ F v
  · have nc : ∃ a z : Fin 9 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootSIS.x 1, PEqualNP.Outside.V_meta_124607__k13.RootSIS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 9 F false 11 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootSIS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 10 → Fin 9 := Fin.snoc id (0 : Fin 9)
    have sz' := Wires.relabel_size pick F 11 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootSII.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootSII.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSII.x i) (x (ii i) 6)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootSI

namespace PEqualNP.Outside.V_meta_124607__k13.RootS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 30) (j : Fin 11) : Bool := (![33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 516, 520, 528, 1025, 1026, 1028, 1032, 1040] : Fin 30 → Nat) i |>.testBit j.val
def y (i : Fin 30) : Bool := (333546882 : Nat).testBit i.val
def perm : Fin 11 → Fin 11 := ![0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9]
def ss : Fin 25 → Fin 30 := ![5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootSS.y i := by decide +kernel
def ii : Fin 30 → Fin 30 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSI.x i) (x (ii i) 5) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootSI.y i := by decide +kernel
theorem impossible (f : (Fin 11 → Bool) → Bool) (sz : HasCircuitSize 11 f 11) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 11 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 11 F 11 := Wires.relabel_size perm f 11 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootSS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 11 → Bool, F (Function.update v (Fin.last 10) (!v (Fin.last 10))) ≠ F v
  · have nc : ∃ a z : Fin 10 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootSS.x 2, PEqualNP.Outside.V_meta_124607__k13.RootSS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 10 F false 11 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootSS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 11 → Fin 10 := Fin.snoc id (0 : Fin 10)
    have sz' := Wires.relabel_size pick F 11 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootSI.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootSI.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootSI.x i) (x (ii i) 5)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootS

namespace PEqualNP.Outside.V_meta_124607__k13.RootISSS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 20) (j : Fin 8) : Bool := (![16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 64, 65, 66, 68, 72, 128, 129, 130, 132, 136] : Fin 20 → Nat) i |>.testBit j.val
def y (i : Fin 20) : Bool := (292940 : Nat).testBit i.val
open PEqualNP.Outside.V_meta_124607__k13.Engine
def rows2P : List (Fin 20) := [2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6,6,6,6,6,6,6,6,6,11,11,11,11,11,11,11,11,11,11,11,11,12,12,12,12,12,12,12,12,12,12,12,12,13,13,13,13,13,13,13,13,13,13,13,13,14,14,14,14,14,14,14,14,14,14,14,14,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,0,1,4,5,7,8,9,10,15,16,17,19,0,1,4,5,7,8,9,10,15,16,17,19,0,1,4,5,7,8,9,10,15,16,17,19,0,1,4,5,7,8,9,10,15,16,17,19,0,1,4,5,7,8,9,10,15,16,17,19,0,1,4,5,7,8,9,10,15,16,17,19,0,1,4,5,7,8,9,10,15,16,17,19,0,1,4,5,7,8,9,10,15,16,17,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19]
def oneRow (i : Fin 20) := List.ofFn (x i)
def X2P := rows2P.map oneRow
def INP2P : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8 60) 0x88088088088088) 60) 0x88088080000000) 60) 0x0) 60) 0xffffff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10 60) 0x410410410410410) 60) 0x410410400000000) 60) 0x0) 60) 0xfff000000000fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800800800800800 60) 0x80080083fffffff) 60) 0xfffffffff000fff) 60) 0xfff000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffe1 60) 0x121121121121121) 60) 0x121121100000000) 60) 0xfff000) 60) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c01c01c01c01c0 60) 0x1c01c01c0000000) 60) 0x0) 60) 0xffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xe01e01e01e01e01) 60) 0xe01e01e00000000) 60) 0x0) 60) 0xfff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 60) 0x2002002002002) 60) 0x2002000000000) 60) 0xffffff) 60) 0xffffff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffc 60) 0x3c03c03c03c03c) 60) 0x3c03c03fffffff) 60) 0xfffffffff000000) 60) 0x0)]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 8 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 8).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map y) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok_len : (ROOTS).length ≤ 5 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_1_open : (((ROOTS).drop (0 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_2_len : (expand 8 (((ROOTS).drop (0 * 1)).take 1)).length ≤ 51 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_3 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (0 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_4 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (1 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_5 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (2 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_6 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (3 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_7 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (4 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_8 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (5 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_9 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (6 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_10 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (7 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_11 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (8 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_12 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (9 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_13 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (10 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_14 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (11 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_15 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (12 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_16 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (13 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_17 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (14 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_18 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (15 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_19 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (16 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_20 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (17 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_21 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (18 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_22 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (19 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_23 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (20 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_24 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (21 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_25 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (22 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_26 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (23 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_27 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (24 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_28 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (25 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_29 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (26 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_30 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (27 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_31 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (28 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_32 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (29 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_33 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (30 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_34 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (31 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_35 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (32 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_36 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (33 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_37 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (34 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_38 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (35 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_39 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (36 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_40 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (37 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_41 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (38 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_42 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (39 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_43 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (40 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_44 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (41 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_45 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (42 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_46 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (43 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_47 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (44 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_48 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (45 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_49 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (46 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_50 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (47 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_51 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (48 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_52_open : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_53_len : (expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).length ≤ 10 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_54 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_55 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_56 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_57 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_58 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (4 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_59 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (5 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_60 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (6 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_61 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (7 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_62 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (8 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_63 : (((expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).drop (9 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_53 : (expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1)) _ 4 10 (by omega) (fun i hi => ?_) part_53_len
  match i, hi with
  | 0, _ => exact part_54
  | 1, _ => exact part_55
  | 2, _ => exact part_56
  | 3, _ => exact part_57
  | 4, _ => exact part_58
  | 5, _ => exact part_59
  | 6, _ => exact part_60
  | 7, _ => exact part_61
  | 8, _ => exact part_62
  | 9, _ => exact part_63
  | j + 10, h => exact absurd h (by omega)
lemma part_52 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (49 * 1)).take 1) part_52_open part_53
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_66 : (((expand 8 (((ROOTS).drop (0 * 1)).take 1)).drop (50 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
lemma part_2 : (expand 8 (((ROOTS).drop (0 * 1)).take 1)).all (fun l => !nopt 8 l) = true := by
  refine all_of_chunks (expand 8 (((ROOTS).drop (0 * 1)).take 1)) _ 1 51 (by omega) (fun i hi => ?_) part_2_len
  match i, hi with
  | 0, _ => exact part_3
  | 1, _ => exact part_4
  | 2, _ => exact part_5
  | 3, _ => exact part_6
  | 4, _ => exact part_7
  | 5, _ => exact part_8
  | 6, _ => exact part_9
  | 7, _ => exact part_10
  | 8, _ => exact part_11
  | 9, _ => exact part_12
  | 10, _ => exact part_13
  | 11, _ => exact part_14
  | 12, _ => exact part_15
  | 13, _ => exact part_16
  | 14, _ => exact part_17
  | 15, _ => exact part_18
  | 16, _ => exact part_19
  | 17, _ => exact part_20
  | 18, _ => exact part_21
  | 19, _ => exact part_22
  | 20, _ => exact part_23
  | 21, _ => exact part_24
  | 22, _ => exact part_25
  | 23, _ => exact part_26
  | 24, _ => exact part_27
  | 25, _ => exact part_28
  | 26, _ => exact part_29
  | 27, _ => exact part_30
  | 28, _ => exact part_31
  | 29, _ => exact part_32
  | 30, _ => exact part_33
  | 31, _ => exact part_34
  | 32, _ => exact part_35
  | 33, _ => exact part_36
  | 34, _ => exact part_37
  | 35, _ => exact part_38
  | 36, _ => exact part_39
  | 37, _ => exact part_40
  | 38, _ => exact part_41
  | 39, _ => exact part_42
  | 40, _ => exact part_43
  | 41, _ => exact part_44
  | 42, _ => exact part_45
  | 43, _ => exact part_46
  | 44, _ => exact part_47
  | 45, _ => exact part_48
  | 46, _ => exact part_49
  | 47, _ => exact part_50
  | 48, _ => exact part_51
  | 49, _ => exact part_52
  | 50, _ => exact part_66
  | j + 51, h => exact absurd h (by omega)
lemma part_1 : (((ROOTS).drop (0 * 1)).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 (((ROOTS).drop (0 * 1)).take 1) part_1_open part_2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_69 : (((ROOTS).drop (1 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_70 : (((ROOTS).drop (2 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_71 : (((ROOTS).drop (3 * 1)).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_72_open : (((ROOTS).drop (4 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_73_len : (expand 8 (((ROOTS).drop (4 * 1)).take 1)).length ≤ 117 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_74 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (0 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_75 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (1 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_76_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_77_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).length ≤ 10 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_78 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_79 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_80 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_81 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_82 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (4 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_83 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (5 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_84 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (6 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_85 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (7 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_86 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (8 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_87 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).drop (9 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_77 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1)) _ 4 10 (by omega) (fun i hi => ?_) part_77_len
  match i, hi with
  | 0, _ => exact part_78
  | 1, _ => exact part_79
  | 2, _ => exact part_80
  | 3, _ => exact part_81
  | 4, _ => exact part_82
  | 5, _ => exact part_83
  | 6, _ => exact part_84
  | 7, _ => exact part_85
  | 8, _ => exact part_86
  | 9, _ => exact part_87
  | j + 10, h => exact absurd h (by omega)
lemma part_76 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (2 * 1)).take 1) part_76_open part_77
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_90 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (3 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_91 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (4 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_92 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (5 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_93 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (6 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_94_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_95_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).length ≤ 80 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_96 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (0 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_97 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (1 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_98 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (2 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_99 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (3 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_100 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (4 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_101 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (5 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_102 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (6 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_103 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (7 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_104 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (8 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_105 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (9 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_106 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (10 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_107 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (11 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_108 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (12 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_109 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (13 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_110 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (14 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_111 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (15 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_112 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (16 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_113 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (17 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_114 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (18 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_115 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (19 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_116 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (20 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_117 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (21 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_118 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (22 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_119 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (23 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_120 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (24 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_121 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (25 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_122 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (26 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_123 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (27 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_124 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (28 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_125 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (29 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_126 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (30 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_127 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (31 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_128 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (32 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_129 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (33 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_130 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (34 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_131 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (35 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_132 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (36 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_133 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (37 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_134 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (38 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_135 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (39 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_136 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (40 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_137 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (41 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_138 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (42 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_139 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (43 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_140_open : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (44 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_141_len : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (44 * 1)).take 1)).length ≤ 2 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_142 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (44 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_143 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (44 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel
lemma part_141 : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (44 * 1)).take 1)).all (fun l => !nopt 6 l) = true := by
  refine all_of_chunks (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (44 * 1)).take 1)) _ 16 2 (by omega) (fun i hi => ?_) part_141_len
  match i, hi with
  | 0, _ => exact part_142
  | 1, _ => exact part_143
  | j + 2, h => exact absurd h (by omega)
lemma part_140 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (44 * 1)).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (44 * 1)).take 1) part_140_open part_141
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_146 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (45 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_147 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (46 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_148 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (47 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_149 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (48 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_150 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (49 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_151 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (50 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_152 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (51 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_153 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (52 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_154 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (53 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_155 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (54 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_156 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (55 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_157 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (56 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_158 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (57 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_159 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (58 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_160 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (59 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_161 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (60 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_162 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (61 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_163 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (62 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_164 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (63 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_165 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (64 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_166 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (65 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_167 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (66 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_168 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (67 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_169 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (68 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_170 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (69 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_171 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (70 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_172 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (71 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_173 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (72 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_174 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (73 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_175 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (74 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_176 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (75 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_177 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (76 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_178 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (77 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_179 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (78 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_180 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).drop (79 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_95 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1)) _ 1 80 (by omega) (fun i hi => ?_) part_95_len
  match i, hi with
  | 0, _ => exact part_96
  | 1, _ => exact part_97
  | 2, _ => exact part_98
  | 3, _ => exact part_99
  | 4, _ => exact part_100
  | 5, _ => exact part_101
  | 6, _ => exact part_102
  | 7, _ => exact part_103
  | 8, _ => exact part_104
  | 9, _ => exact part_105
  | 10, _ => exact part_106
  | 11, _ => exact part_107
  | 12, _ => exact part_108
  | 13, _ => exact part_109
  | 14, _ => exact part_110
  | 15, _ => exact part_111
  | 16, _ => exact part_112
  | 17, _ => exact part_113
  | 18, _ => exact part_114
  | 19, _ => exact part_115
  | 20, _ => exact part_116
  | 21, _ => exact part_117
  | 22, _ => exact part_118
  | 23, _ => exact part_119
  | 24, _ => exact part_120
  | 25, _ => exact part_121
  | 26, _ => exact part_122
  | 27, _ => exact part_123
  | 28, _ => exact part_124
  | 29, _ => exact part_125
  | 30, _ => exact part_126
  | 31, _ => exact part_127
  | 32, _ => exact part_128
  | 33, _ => exact part_129
  | 34, _ => exact part_130
  | 35, _ => exact part_131
  | 36, _ => exact part_132
  | 37, _ => exact part_133
  | 38, _ => exact part_134
  | 39, _ => exact part_135
  | 40, _ => exact part_136
  | 41, _ => exact part_137
  | 42, _ => exact part_138
  | 43, _ => exact part_139
  | 44, _ => exact part_140
  | 45, _ => exact part_146
  | 46, _ => exact part_147
  | 47, _ => exact part_148
  | 48, _ => exact part_149
  | 49, _ => exact part_150
  | 50, _ => exact part_151
  | 51, _ => exact part_152
  | 52, _ => exact part_153
  | 53, _ => exact part_154
  | 54, _ => exact part_155
  | 55, _ => exact part_156
  | 56, _ => exact part_157
  | 57, _ => exact part_158
  | 58, _ => exact part_159
  | 59, _ => exact part_160
  | 60, _ => exact part_161
  | 61, _ => exact part_162
  | 62, _ => exact part_163
  | 63, _ => exact part_164
  | 64, _ => exact part_165
  | 65, _ => exact part_166
  | 66, _ => exact part_167
  | 67, _ => exact part_168
  | 68, _ => exact part_169
  | 69, _ => exact part_170
  | 70, _ => exact part_171
  | 71, _ => exact part_172
  | 72, _ => exact part_173
  | 73, _ => exact part_174
  | 74, _ => exact part_175
  | 75, _ => exact part_176
  | 76, _ => exact part_177
  | 77, _ => exact part_178
  | 78, _ => exact part_179
  | 79, _ => exact part_180
  | j + 80, h => exact absurd h (by omega)
lemma part_94 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (7 * 1)).take 1) part_94_open part_95
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_183_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_184_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).length ≤ 11 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_185 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_186 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_187 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_188 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_189 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (4 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_190 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (5 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_191 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (6 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_192 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (7 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_193 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (8 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_194 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (9 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_195 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).drop (10 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_184 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1)) _ 4 11 (by omega) (fun i hi => ?_) part_184_len
  match i, hi with
  | 0, _ => exact part_185
  | 1, _ => exact part_186
  | 2, _ => exact part_187
  | 3, _ => exact part_188
  | 4, _ => exact part_189
  | 5, _ => exact part_190
  | 6, _ => exact part_191
  | 7, _ => exact part_192
  | 8, _ => exact part_193
  | 9, _ => exact part_194
  | 10, _ => exact part_195
  | j + 11, h => exact absurd h (by omega)
lemma part_183 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (8 * 1)).take 1) part_183_open part_184
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_198_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_199_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_200 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_201 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_202 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_199 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_199_len
  match i, hi with
  | 0, _ => exact part_200
  | 1, _ => exact part_201
  | 2, _ => exact part_202
  | j + 3, h => exact absurd h (by omega)
lemma part_198 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (9 * 1)).take 1) part_198_open part_199
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_205 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (10 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_206_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_207_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).length ≤ 43 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_208 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (0 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_209 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (1 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_210 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (2 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_211 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (3 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_212 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (4 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_213 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (5 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_214 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (6 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_215 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (7 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_216 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (8 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_217 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (9 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_218 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (10 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_219 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (11 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_220 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (12 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_221 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (13 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_222 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (14 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_223 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (15 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_224 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (16 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_225 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (17 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_226 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (18 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_227 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (19 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_228 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (20 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_229 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (21 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_230 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (22 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_231 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (23 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_232 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (24 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_233 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (25 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_234 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (26 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_235 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (27 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_236 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (28 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_237 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (29 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_238 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (30 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_239 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (31 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_240_open : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_241_len : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1)).length ≤ 4 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_242 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_243 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_244 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_245 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
lemma part_241 : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1)).all (fun l => !nopt 6 l) = true := by
  refine all_of_chunks (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1)) _ 4 4 (by omega) (fun i hi => ?_) part_241_len
  match i, hi with
  | 0, _ => exact part_242
  | 1, _ => exact part_243
  | 2, _ => exact part_244
  | 3, _ => exact part_245
  | j + 4, h => exact absurd h (by omega)
lemma part_240 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (32 * 1)).take 1) part_240_open part_241
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_248 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (33 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_249 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (34 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_250 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (35 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_251 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (36 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_252 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (37 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_253 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (38 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_254 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (39 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_255 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (40 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_256 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (41 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_257 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).drop (42 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_207 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1)) _ 1 43 (by omega) (fun i hi => ?_) part_207_len
  match i, hi with
  | 0, _ => exact part_208
  | 1, _ => exact part_209
  | 2, _ => exact part_210
  | 3, _ => exact part_211
  | 4, _ => exact part_212
  | 5, _ => exact part_213
  | 6, _ => exact part_214
  | 7, _ => exact part_215
  | 8, _ => exact part_216
  | 9, _ => exact part_217
  | 10, _ => exact part_218
  | 11, _ => exact part_219
  | 12, _ => exact part_220
  | 13, _ => exact part_221
  | 14, _ => exact part_222
  | 15, _ => exact part_223
  | 16, _ => exact part_224
  | 17, _ => exact part_225
  | 18, _ => exact part_226
  | 19, _ => exact part_227
  | 20, _ => exact part_228
  | 21, _ => exact part_229
  | 22, _ => exact part_230
  | 23, _ => exact part_231
  | 24, _ => exact part_232
  | 25, _ => exact part_233
  | 26, _ => exact part_234
  | 27, _ => exact part_235
  | 28, _ => exact part_236
  | 29, _ => exact part_237
  | 30, _ => exact part_238
  | 31, _ => exact part_239
  | 32, _ => exact part_240
  | 33, _ => exact part_248
  | 34, _ => exact part_249
  | 35, _ => exact part_250
  | 36, _ => exact part_251
  | 37, _ => exact part_252
  | 38, _ => exact part_253
  | 39, _ => exact part_254
  | 40, _ => exact part_255
  | 41, _ => exact part_256
  | 42, _ => exact part_257
  | j + 43, h => exact absurd h (by omega)
lemma part_206 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (11 * 1)).take 1) part_206_open part_207
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_260 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (12 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_261 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (13 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_262 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (14 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_263 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (15 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_264 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (16 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_265 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (17 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_266 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (18 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_267 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (19 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_268_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_269_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1)).length ≤ 5 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_270 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_271 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_272 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_273 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1)).drop (3 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_274 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1)).drop (4 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_269 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1)) _ 16 5 (by omega) (fun i hi => ?_) part_269_len
  match i, hi with
  | 0, _ => exact part_270
  | 1, _ => exact part_271
  | 2, _ => exact part_272
  | 3, _ => exact part_273
  | 4, _ => exact part_274
  | j + 5, h => exact absurd h (by omega)
lemma part_268 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (20 * 1)).take 1) part_268_open part_269
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_277_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_278_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_279 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_280 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_281 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_278 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_278_len
  match i, hi with
  | 0, _ => exact part_279
  | 1, _ => exact part_280
  | 2, _ => exact part_281
  | j + 3, h => exact absurd h (by omega)
lemma part_277 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (21 * 1)).take 1) part_277_open part_278
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_284 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (22 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_285 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (23 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_286 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (24 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_287_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_288_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).length ≤ 43 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_289 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (0 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_290 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (1 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_291 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (2 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_292 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (3 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_293 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (4 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_294 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (5 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_295 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (6 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_296 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (7 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_297 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (8 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_298 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (9 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_299_open : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (10 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_300_len : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (10 * 1)).take 1)).length ≤ 2 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_301 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (10 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_302 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (10 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel
lemma part_300 : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (10 * 1)).take 1)).all (fun l => !nopt 6 l) = true := by
  refine all_of_chunks (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (10 * 1)).take 1)) _ 16 2 (by omega) (fun i hi => ?_) part_300_len
  match i, hi with
  | 0, _ => exact part_301
  | 1, _ => exact part_302
  | j + 2, h => exact absurd h (by omega)
lemma part_299 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (10 * 1)).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (10 * 1)).take 1) part_299_open part_300
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_305 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (11 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_306 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (12 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_307 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (13 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_308 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (14 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_309 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (15 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_310 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (16 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_311 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (17 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_312 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (18 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_313 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (19 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_314 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (20 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_315 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (21 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_316 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (22 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_317 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (23 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_318 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (24 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_319 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (25 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_320 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (26 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_321 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (27 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_322 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (28 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_323 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (29 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_324 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (30 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_325 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (31 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_326 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (32 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_327 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (33 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_328 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (34 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_329 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (35 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_330 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (36 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_331 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (37 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_332 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (38 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_333 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (39 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_334 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (40 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_335 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (41 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_336 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).drop (42 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_288 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1)) _ 1 43 (by omega) (fun i hi => ?_) part_288_len
  match i, hi with
  | 0, _ => exact part_289
  | 1, _ => exact part_290
  | 2, _ => exact part_291
  | 3, _ => exact part_292
  | 4, _ => exact part_293
  | 5, _ => exact part_294
  | 6, _ => exact part_295
  | 7, _ => exact part_296
  | 8, _ => exact part_297
  | 9, _ => exact part_298
  | 10, _ => exact part_299
  | 11, _ => exact part_305
  | 12, _ => exact part_306
  | 13, _ => exact part_307
  | 14, _ => exact part_308
  | 15, _ => exact part_309
  | 16, _ => exact part_310
  | 17, _ => exact part_311
  | 18, _ => exact part_312
  | 19, _ => exact part_313
  | 20, _ => exact part_314
  | 21, _ => exact part_315
  | 22, _ => exact part_316
  | 23, _ => exact part_317
  | 24, _ => exact part_318
  | 25, _ => exact part_319
  | 26, _ => exact part_320
  | 27, _ => exact part_321
  | 28, _ => exact part_322
  | 29, _ => exact part_323
  | 30, _ => exact part_324
  | 31, _ => exact part_325
  | 32, _ => exact part_326
  | 33, _ => exact part_327
  | 34, _ => exact part_328
  | 35, _ => exact part_329
  | 36, _ => exact part_330
  | 37, _ => exact part_331
  | 38, _ => exact part_332
  | 39, _ => exact part_333
  | 40, _ => exact part_334
  | 41, _ => exact part_335
  | 42, _ => exact part_336
  | j + 43, h => exact absurd h (by omega)
lemma part_287 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (25 * 1)).take 1) part_287_open part_288
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_339 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (26 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_340_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_341_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_342 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_343 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_344 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_341 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_341_len
  match i, hi with
  | 0, _ => exact part_342
  | 1, _ => exact part_343
  | 2, _ => exact part_344
  | j + 3, h => exact absurd h (by omega)
lemma part_340 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (27 * 1)).take 1) part_340_open part_341
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_347 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (28 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_348 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (29 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_349 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (30 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_350 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (31 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_351 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (32 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_352 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (33 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_353_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_354_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).length ≤ 19 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_355 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_356 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_357 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_358 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_359 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (4 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_360 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (5 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_361 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (6 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_362 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (7 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_363 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (8 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_364 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (9 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_365 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (10 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_366 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (11 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_367 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (12 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_368 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (13 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_369 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (14 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_370 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (15 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_371 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (16 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_372 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (17 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_373 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).drop (18 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_354 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1)) _ 4 19 (by omega) (fun i hi => ?_) part_354_len
  match i, hi with
  | 0, _ => exact part_355
  | 1, _ => exact part_356
  | 2, _ => exact part_357
  | 3, _ => exact part_358
  | 4, _ => exact part_359
  | 5, _ => exact part_360
  | 6, _ => exact part_361
  | 7, _ => exact part_362
  | 8, _ => exact part_363
  | 9, _ => exact part_364
  | 10, _ => exact part_365
  | 11, _ => exact part_366
  | 12, _ => exact part_367
  | 13, _ => exact part_368
  | 14, _ => exact part_369
  | 15, _ => exact part_370
  | 16, _ => exact part_371
  | 17, _ => exact part_372
  | 18, _ => exact part_373
  | j + 19, h => exact absurd h (by omega)
lemma part_353 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (34 * 1)).take 1) part_353_open part_354
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_376_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_377_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_378 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_379 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_380 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_377 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_377_len
  match i, hi with
  | 0, _ => exact part_378
  | 1, _ => exact part_379
  | 2, _ => exact part_380
  | j + 3, h => exact absurd h (by omega)
lemma part_376 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (35 * 1)).take 1) part_376_open part_377
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_383 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (36 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_384 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (37 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_385 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (38 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_386 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (39 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_387 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (40 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_388 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (41 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_389 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (42 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_390 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (43 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_391 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (44 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_392 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (45 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_393 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (46 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_394_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_395_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_396 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_397 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_398 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_395 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_395_len
  match i, hi with
  | 0, _ => exact part_396
  | 1, _ => exact part_397
  | 2, _ => exact part_398
  | j + 3, h => exact absurd h (by omega)
lemma part_394 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (47 * 1)).take 1) part_394_open part_395
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_401 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (48 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_402 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (49 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_403 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (50 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_404 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (51 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_405 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (52 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_406 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (53 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_407_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_408_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).length ≤ 20 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_409 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_410 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_411 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_412 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_413 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (4 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_414 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (5 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_415 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (6 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_416 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (7 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_417 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (8 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_418 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (9 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_419 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (10 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_420 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (11 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_421 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (12 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_422 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (13 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_423 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (14 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_424 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (15 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_425 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (16 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_426 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (17 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_427 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (18 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_428 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).drop (19 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_408 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1)) _ 4 20 (by omega) (fun i hi => ?_) part_408_len
  match i, hi with
  | 0, _ => exact part_409
  | 1, _ => exact part_410
  | 2, _ => exact part_411
  | 3, _ => exact part_412
  | 4, _ => exact part_413
  | 5, _ => exact part_414
  | 6, _ => exact part_415
  | 7, _ => exact part_416
  | 8, _ => exact part_417
  | 9, _ => exact part_418
  | 10, _ => exact part_419
  | 11, _ => exact part_420
  | 12, _ => exact part_421
  | 13, _ => exact part_422
  | 14, _ => exact part_423
  | 15, _ => exact part_424
  | 16, _ => exact part_425
  | 17, _ => exact part_426
  | 18, _ => exact part_427
  | 19, _ => exact part_428
  | j + 20, h => exact absurd h (by omega)
lemma part_407 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (54 * 1)).take 1) part_407_open part_408
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_431_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_432_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).length ≤ 12 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_433 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_434 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_435 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_436 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_437 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (4 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_438 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (5 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_439 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (6 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_440 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (7 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_441 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (8 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_442 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (9 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_443 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (10 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_444 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).drop (11 * 4)).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_432 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1)) _ 4 12 (by omega) (fun i hi => ?_) part_432_len
  match i, hi with
  | 0, _ => exact part_433
  | 1, _ => exact part_434
  | 2, _ => exact part_435
  | 3, _ => exact part_436
  | 4, _ => exact part_437
  | 5, _ => exact part_438
  | 6, _ => exact part_439
  | 7, _ => exact part_440
  | 8, _ => exact part_441
  | 9, _ => exact part_442
  | 10, _ => exact part_443
  | 11, _ => exact part_444
  | j + 12, h => exact absurd h (by omega)
lemma part_431 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (55 * 1)).take 1) part_431_open part_432
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_447 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (56 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_448 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (57 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_449 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (58 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_450 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (59 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_451 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (60 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_452 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (61 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_453_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_454_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).length ≤ 41 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_455 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (0 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_456 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (1 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_457 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (2 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_458 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (3 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_459 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (4 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_460 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (5 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_461 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (6 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_462 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (7 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_463 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (8 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_464 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (9 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_465 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (10 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_466 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (11 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_467 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (12 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_468 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (13 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_469 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (14 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_470 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (15 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_471_open : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (16 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_472_len : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (16 * 1)).take 1)).length ≤ 2 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_473 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (16 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_474 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (16 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel
lemma part_472 : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (16 * 1)).take 1)).all (fun l => !nopt 6 l) = true := by
  refine all_of_chunks (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (16 * 1)).take 1)) _ 16 2 (by omega) (fun i hi => ?_) part_472_len
  match i, hi with
  | 0, _ => exact part_473
  | 1, _ => exact part_474
  | j + 2, h => exact absurd h (by omega)
lemma part_471 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (16 * 1)).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (16 * 1)).take 1) part_471_open part_472
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_477 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (17 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_478 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (18 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_479 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (19 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_480 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (20 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_481 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (21 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_482 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (22 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_483 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (23 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_484_open : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (24 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_485_len : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (24 * 1)).take 1)).length ≤ 2 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_486 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (24 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_487 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (24 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel
lemma part_485 : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (24 * 1)).take 1)).all (fun l => !nopt 6 l) = true := by
  refine all_of_chunks (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (24 * 1)).take 1)) _ 16 2 (by omega) (fun i hi => ?_) part_485_len
  match i, hi with
  | 0, _ => exact part_486
  | 1, _ => exact part_487
  | j + 2, h => exact absurd h (by omega)
lemma part_484 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (24 * 1)).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (24 * 1)).take 1) part_484_open part_485
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_490 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (25 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_491 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (26 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_492_open : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_493_len : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1)).length ≤ 4 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_494 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_495 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_496 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_497 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
lemma part_493 : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1)).all (fun l => !nopt 6 l) = true := by
  refine all_of_chunks (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1)) _ 4 4 (by omega) (fun i hi => ?_) part_493_len
  match i, hi with
  | 0, _ => exact part_494
  | 1, _ => exact part_495
  | 2, _ => exact part_496
  | 3, _ => exact part_497
  | j + 4, h => exact absurd h (by omega)
lemma part_492 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (27 * 1)).take 1) part_492_open part_493
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_500 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (28 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_501 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (29 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_502 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (30 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_503 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (31 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_504 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (32 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_505 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (33 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_506 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (34 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_507 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (35 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_508 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (36 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_509 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (37 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_510_open : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_511_len : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1)).length ≤ 4 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_512 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_513 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_514 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_515 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
lemma part_511 : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1)).all (fun l => !nopt 6 l) = true := by
  refine all_of_chunks (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1)) _ 4 4 (by omega) (fun i hi => ?_) part_511_len
  match i, hi with
  | 0, _ => exact part_512
  | 1, _ => exact part_513
  | 2, _ => exact part_514
  | 3, _ => exact part_515
  | j + 4, h => exact absurd h (by omega)
lemma part_510 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (38 * 1)).take 1) part_510_open part_511
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_518 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (39 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_519 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).drop (40 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_454 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1)) _ 1 41 (by omega) (fun i hi => ?_) part_454_len
  match i, hi with
  | 0, _ => exact part_455
  | 1, _ => exact part_456
  | 2, _ => exact part_457
  | 3, _ => exact part_458
  | 4, _ => exact part_459
  | 5, _ => exact part_460
  | 6, _ => exact part_461
  | 7, _ => exact part_462
  | 8, _ => exact part_463
  | 9, _ => exact part_464
  | 10, _ => exact part_465
  | 11, _ => exact part_466
  | 12, _ => exact part_467
  | 13, _ => exact part_468
  | 14, _ => exact part_469
  | 15, _ => exact part_470
  | 16, _ => exact part_471
  | 17, _ => exact part_477
  | 18, _ => exact part_478
  | 19, _ => exact part_479
  | 20, _ => exact part_480
  | 21, _ => exact part_481
  | 22, _ => exact part_482
  | 23, _ => exact part_483
  | 24, _ => exact part_484
  | 25, _ => exact part_490
  | 26, _ => exact part_491
  | 27, _ => exact part_492
  | 28, _ => exact part_500
  | 29, _ => exact part_501
  | 30, _ => exact part_502
  | 31, _ => exact part_503
  | 32, _ => exact part_504
  | 33, _ => exact part_505
  | 34, _ => exact part_506
  | 35, _ => exact part_507
  | 36, _ => exact part_508
  | 37, _ => exact part_509
  | 38, _ => exact part_510
  | 39, _ => exact part_518
  | 40, _ => exact part_519
  | j + 41, h => exact absurd h (by omega)
lemma part_453 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (62 * 1)).take 1) part_453_open part_454
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_522 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (63 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_523 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (64 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_524 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (65 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_525 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (66 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_526_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_527_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1)).length ≤ 5 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_528 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_529 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_530 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_531 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1)).drop (3 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_532 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1)).drop (4 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_527 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1)) _ 16 5 (by omega) (fun i hi => ?_) part_527_len
  match i, hi with
  | 0, _ => exact part_528
  | 1, _ => exact part_529
  | 2, _ => exact part_530
  | 3, _ => exact part_531
  | 4, _ => exact part_532
  | j + 5, h => exact absurd h (by omega)
lemma part_526 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (67 * 1)).take 1) part_526_open part_527
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_535 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (68 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_536_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_537_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_538 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_539 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_540 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_537 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_537_len
  match i, hi with
  | 0, _ => exact part_538
  | 1, _ => exact part_539
  | 2, _ => exact part_540
  | j + 3, h => exact absurd h (by omega)
lemma part_536 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (69 * 1)).take 1) part_536_open part_537
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_543 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (70 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_544 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (71 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_545 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (72 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_546 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (73 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_547 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (74 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_548 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (75 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_549 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (76 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_550 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (77 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_551_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_552_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).length ≤ 40 * 1 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_553 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (0 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_554 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (1 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_555 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (2 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_556 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (3 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_557 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (4 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_558 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (5 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_559 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (6 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_560 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (7 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_561 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (8 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_562 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (9 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_563 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (10 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_564 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (11 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_565 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (12 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_566 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (13 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_567 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (14 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_568 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (15 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_569 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (16 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_570 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (17 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_571 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (18 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_572 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (19 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_573 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (20 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_574 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (21 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_575 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (22 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_576 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (23 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_577 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (24 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_578 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (25 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_579 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (26 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_580 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (27 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_581 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (28 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_582 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (29 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_583 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (30 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_584 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (31 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_585 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (32 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_586 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (33 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_587 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (34 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_588 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (35 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_589 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (36 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_590 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (37 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_591_open : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_592_len : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1)).length ≤ 4 * 4 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_593 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1)).drop (0 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_594 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1)).drop (1 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_595 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1)).drop (2 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_596 : (((expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1)).drop (3 * 4)).take 4).all (fun l => !nopt 6 l) = true := by decide +kernel
lemma part_592 : (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1)).all (fun l => !nopt 6 l) = true := by
  refine all_of_chunks (expand 6 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1)) _ 4 4 (by omega) (fun i hi => ?_) part_592_len
  match i, hi with
  | 0, _ => exact part_593
  | 1, _ => exact part_594
  | 2, _ => exact part_595
  | 3, _ => exact part_596
  | j + 4, h => exact absurd h (by omega)
lemma part_591 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (38 * 1)).take 1) part_591_open part_592
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_599 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).drop (39 * 1)).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_552 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1)) _ 1 40 (by omega) (fun i hi => ?_) part_552_len
  match i, hi with
  | 0, _ => exact part_553
  | 1, _ => exact part_554
  | 2, _ => exact part_555
  | 3, _ => exact part_556
  | 4, _ => exact part_557
  | 5, _ => exact part_558
  | 6, _ => exact part_559
  | 7, _ => exact part_560
  | 8, _ => exact part_561
  | 9, _ => exact part_562
  | 10, _ => exact part_563
  | 11, _ => exact part_564
  | 12, _ => exact part_565
  | 13, _ => exact part_566
  | 14, _ => exact part_567
  | 15, _ => exact part_568
  | 16, _ => exact part_569
  | 17, _ => exact part_570
  | 18, _ => exact part_571
  | 19, _ => exact part_572
  | 20, _ => exact part_573
  | 21, _ => exact part_574
  | 22, _ => exact part_575
  | 23, _ => exact part_576
  | 24, _ => exact part_577
  | 25, _ => exact part_578
  | 26, _ => exact part_579
  | 27, _ => exact part_580
  | 28, _ => exact part_581
  | 29, _ => exact part_582
  | 30, _ => exact part_583
  | 31, _ => exact part_584
  | 32, _ => exact part_585
  | 33, _ => exact part_586
  | 34, _ => exact part_587
  | 35, _ => exact part_588
  | 36, _ => exact part_589
  | 37, _ => exact part_590
  | 38, _ => exact part_591
  | 39, _ => exact part_599
  | j + 40, h => exact absurd h (by omega)
lemma part_551 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (78 * 1)).take 1) part_551_open part_552
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_602 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (79 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_603 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (80 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_604 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (81 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_605 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (82 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_606_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_607_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1)).length ≤ 5 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_608 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_609 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_610 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_611 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1)).drop (3 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_612 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1)).drop (4 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_607 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1)) _ 16 5 (by omega) (fun i hi => ?_) part_607_len
  match i, hi with
  | 0, _ => exact part_608
  | 1, _ => exact part_609
  | 2, _ => exact part_610
  | 3, _ => exact part_611
  | 4, _ => exact part_612
  | j + 5, h => exact absurd h (by omega)
lemma part_606 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (83 * 1)).take 1) part_606_open part_607
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_615 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (84 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_616 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (85 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_617 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (86 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_618 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (87 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_619 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (88 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_620_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_621_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_622 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_623 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_624 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_621 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_621_len
  match i, hi with
  | 0, _ => exact part_622
  | 1, _ => exact part_623
  | 2, _ => exact part_624
  | j + 3, h => exact absurd h (by omega)
lemma part_620 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (89 * 1)).take 1) part_620_open part_621
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_627 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (90 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_628_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_629_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_630 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_631 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_632 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_629 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_629_len
  match i, hi with
  | 0, _ => exact part_630
  | 1, _ => exact part_631
  | 2, _ => exact part_632
  | j + 3, h => exact absurd h (by omega)
lemma part_628 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (91 * 1)).take 1) part_628_open part_629
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_635 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (92 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_636 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (93 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_637 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (94 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_638_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_639_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_640 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_641 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_642 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_639 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_639_len
  match i, hi with
  | 0, _ => exact part_640
  | 1, _ => exact part_641
  | 2, _ => exact part_642
  | j + 3, h => exact absurd h (by omega)
lemma part_638 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (95 * 1)).take 1) part_638_open part_639
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_645 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (96 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_646 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (97 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_647_open : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_648_len : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1)).length ≤ 3 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_649 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1)).drop (0 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_650 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1)).drop (1 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_651 : (((expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1)).drop (2 * 16)).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel
lemma part_648 : (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1)).all (fun l => !nopt 7 l) = true := by
  refine all_of_chunks (expand 7 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1)) _ 16 3 (by omega) (fun i hi => ?_) part_648_len
  match i, hi with
  | 0, _ => exact part_649
  | 1, _ => exact part_650
  | 2, _ => exact part_651
  | j + 3, h => exact absurd h (by omega)
lemma part_647 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (98 * 1)).take 1) part_647_open part_648
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_654 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (99 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_655 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (100 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_656 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (101 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_657 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (102 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_658 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (103 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_659 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (104 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_660 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (105 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_661 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (106 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_662 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (107 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_663 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (108 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_664 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (109 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_665 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (110 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_666 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (111 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_667 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (112 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_668 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (113 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_669 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (114 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_670 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (115 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_671 : (((expand 8 (((ROOTS).drop (4 * 1)).take 1)).drop (116 * 1)).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
lemma part_73 : (expand 8 (((ROOTS).drop (4 * 1)).take 1)).all (fun l => !nopt 8 l) = true := by
  refine all_of_chunks (expand 8 (((ROOTS).drop (4 * 1)).take 1)) _ 1 117 (by omega) (fun i hi => ?_) part_73_len
  match i, hi with
  | 0, _ => exact part_74
  | 1, _ => exact part_75
  | 2, _ => exact part_76
  | 3, _ => exact part_90
  | 4, _ => exact part_91
  | 5, _ => exact part_92
  | 6, _ => exact part_93
  | 7, _ => exact part_94
  | 8, _ => exact part_183
  | 9, _ => exact part_198
  | 10, _ => exact part_205
  | 11, _ => exact part_206
  | 12, _ => exact part_260
  | 13, _ => exact part_261
  | 14, _ => exact part_262
  | 15, _ => exact part_263
  | 16, _ => exact part_264
  | 17, _ => exact part_265
  | 18, _ => exact part_266
  | 19, _ => exact part_267
  | 20, _ => exact part_268
  | 21, _ => exact part_277
  | 22, _ => exact part_284
  | 23, _ => exact part_285
  | 24, _ => exact part_286
  | 25, _ => exact part_287
  | 26, _ => exact part_339
  | 27, _ => exact part_340
  | 28, _ => exact part_347
  | 29, _ => exact part_348
  | 30, _ => exact part_349
  | 31, _ => exact part_350
  | 32, _ => exact part_351
  | 33, _ => exact part_352
  | 34, _ => exact part_353
  | 35, _ => exact part_376
  | 36, _ => exact part_383
  | 37, _ => exact part_384
  | 38, _ => exact part_385
  | 39, _ => exact part_386
  | 40, _ => exact part_387
  | 41, _ => exact part_388
  | 42, _ => exact part_389
  | 43, _ => exact part_390
  | 44, _ => exact part_391
  | 45, _ => exact part_392
  | 46, _ => exact part_393
  | 47, _ => exact part_394
  | 48, _ => exact part_401
  | 49, _ => exact part_402
  | 50, _ => exact part_403
  | 51, _ => exact part_404
  | 52, _ => exact part_405
  | 53, _ => exact part_406
  | 54, _ => exact part_407
  | 55, _ => exact part_431
  | 56, _ => exact part_447
  | 57, _ => exact part_448
  | 58, _ => exact part_449
  | 59, _ => exact part_450
  | 60, _ => exact part_451
  | 61, _ => exact part_452
  | 62, _ => exact part_453
  | 63, _ => exact part_522
  | 64, _ => exact part_523
  | 65, _ => exact part_524
  | 66, _ => exact part_525
  | 67, _ => exact part_526
  | 68, _ => exact part_535
  | 69, _ => exact part_536
  | 70, _ => exact part_543
  | 71, _ => exact part_544
  | 72, _ => exact part_545
  | 73, _ => exact part_546
  | 74, _ => exact part_547
  | 75, _ => exact part_548
  | 76, _ => exact part_549
  | 77, _ => exact part_550
  | 78, _ => exact part_551
  | 79, _ => exact part_602
  | 80, _ => exact part_603
  | 81, _ => exact part_604
  | 82, _ => exact part_605
  | 83, _ => exact part_606
  | 84, _ => exact part_615
  | 85, _ => exact part_616
  | 86, _ => exact part_617
  | 87, _ => exact part_618
  | 88, _ => exact part_619
  | 89, _ => exact part_620
  | 90, _ => exact part_627
  | 91, _ => exact part_628
  | 92, _ => exact part_635
  | 93, _ => exact part_636
  | 94, _ => exact part_637
  | 95, _ => exact part_638
  | 96, _ => exact part_645
  | 97, _ => exact part_646
  | 98, _ => exact part_647
  | 99, _ => exact part_654
  | 100, _ => exact part_655
  | 101, _ => exact part_656
  | 102, _ => exact part_657
  | 103, _ => exact part_658
  | 104, _ => exact part_659
  | 105, _ => exact part_660
  | 106, _ => exact part_661
  | 107, _ => exact part_662
  | 108, _ => exact part_663
  | 109, _ => exact part_664
  | 110, _ => exact part_665
  | 111, _ => exact part_666
  | 112, _ => exact part_667
  | 113, _ => exact part_668
  | 114, _ => exact part_669
  | 115, _ => exact part_670
  | 116, _ => exact part_671
  | j + 117, h => exact absurd h (by omega)
lemma part_72 : (((ROOTS).drop (4 * 1)).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 (((ROOTS).drop (4 * 1)).take 1) part_72_open part_73
lemma roots_ok : (ROOTS).all (fun l => !nopt 9 l) = true := by
  refine all_of_chunks (ROOTS) _ 1 5 (by omega) (fun i hi => ?_) roots_ok_len
  match i, hi with
  | 0, _ => exact part_1
  | 1, _ => exact part_69
  | 2, _ => exact part_70
  | 3, _ => exact part_71
  | 4, _ => exact part_72
  | j + 5, h => exact absurd h (by omega)
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 9 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : ∀ i, C.eval (List.ofFn (x i)) = y i) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 8
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildP C.gates hF 8 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 9 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 9 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (9 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 9) (fits : ∀ i, f (x i) = y i) : False := by
  obtain ⟨C, basis, hs, hv⟩ := sz
  apply refute_core C (fun g hg => ⟨(basis g hg).1, (basis g hg).2, by simp [NT]⟩) hs
  exact fun i => (hv (x i)).trans (fits i)
end PEqualNP.Outside.V_meta_124607__k13.RootISSS

namespace PEqualNP.Outside.V_meta_124607__k13.RootISSI
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 22) (j : Fin 8) : Bool := (![16, 17, 18, 20, 24, 32, 32, 33, 34, 36, 40, 64, 65, 66, 68, 72, 128, 128, 129, 130, 132, 136] : Fin 22 → Nat) i |>.testBit j.val
def y (i : Fin 22) : Bool := (1241292 : Nat).testBit i.val
theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  have eqv : x 5 = x 6 := by decide +kernel
  have h := (fits 5).symm.trans ((congrArg f eqv).trans (fits 6))
  exact (by decide : y 5 ≠ y 6) h
end PEqualNP.Outside.V_meta_124607__k13.RootISSI

namespace PEqualNP.Outside.V_meta_124607__k13.RootISS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 24) (j : Fin 9) : Bool := (![32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 128, 129, 130, 132, 136, 144, 256, 257, 258, 260, 264, 272] : Fin 24 → Nat) i |>.testBit j.val
def y (i : Fin 24) : Bool := (4964760 : Nat).testBit i.val
def perm : Fin 9 → Fin 9 := ![8, 0, 1, 2, 3, 4, 5, 6, 7]
def ss : Fin 20 → Fin 24 := ![0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISSS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootISSS.y i := by decide +kernel
def ii : Fin 22 → Fin 24 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISSI.x i) (x (ii i) 0) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootISSI.y i := by decide +kernel
theorem impossible (f : (Fin 9 → Bool) → Bool) (sz : HasCircuitSize 9 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 9 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 9 F 10 := Wires.relabel_size perm f 10 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISSS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootISSS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 9 → Bool, F (Function.update v (Fin.last 8) (!v (Fin.last 8))) ≠ F v
  · have nc : ∃ a z : Fin 8 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootISSS.x 2, PEqualNP.Outside.V_meta_124607__k13.RootISSS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 8 F false 10 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootISSS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 9 → Fin 8 := Fin.snoc id (0 : Fin 8)
    have sz' := Wires.relabel_size pick F 10 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootISSI.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootISSI.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISSI.x i) (x (ii i) 0)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootISS

namespace PEqualNP.Outside.V_meta_124607__k13.RootISIS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 25) (j : Fin 8) : Bool := (![0, 1, 2, 4, 8, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 64, 65, 66, 68, 72, 128, 129, 130, 132, 136] : Fin 25 → Nat) i |>.testBit j.val
def y (i : Fin 25) : Bool := (19798786 : Nat).testBit i.val
open PEqualNP.Outside.V_meta_124607__k13.Engine
def rows2P : List (Fin 25) := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23,0,2,3,4,5,6,7,10,13,14,15,16,20,22,23]
def oneRow (i : Fin 25) := List.ofFn (x i)
def X2P := rows2P.map oneRow
def INP2P : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x104020804100820 60) 0x104020804100820) 60) 0x104020800007fff) 60) 0x0) 60) 0xfffe00000007fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408481090212042 60) 0x408481090212042) 60) 0x408481080000000) 60) 0x3fffffff) 60) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820904120824104 60) 0x820904120824104) 60) 0x820904100000000) 60) 0x1fffc0000000) 60) 0x3fff8000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41008201040208 60) 0x41008201040208) 60) 0x4100823fff8000) 60) 0xfffe00000000000) 60) 0x1fffc0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe001c00380070 60) 0xe001c00380070) 60) 0xe001c00000000) 60) 0x0) 60) 0x1fffffff8000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7000e001c00380 60) 0x7000e001c00380) 60) 0x7000e000000000) 60) 0x7fff) 60) 0xfffe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180030006000c00 60) 0x180030006000c00) 60) 0x180030000000000) 60) 0xfffffffffff8000) 60) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe001c0038007000 60) 0xe001c0038007000) 60) 0xe001c003fffffff) 60) 0x0) 60) 0x0)]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 8 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 8).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map y) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok_open : (ROOTS).all (fun ws => !(ws == [M60])) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_1_len : (expand 9 (ROOTS)).length ≤ 4 * 16 := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_2 : (((expand 9 (ROOTS)).drop (0 * 16)).take 16).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_3 : (((expand 9 (ROOTS)).drop (1 * 16)).take 16).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_4 : (((expand 9 (ROOTS)).drop (2 * 16)).take 16).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma part_5 : (((expand 9 (ROOTS)).drop (3 * 16)).take 16).all (fun l => !nopt 9 l) = true := by decide +kernel
lemma part_1 : (expand 9 (ROOTS)).all (fun l => !nopt 9 l) = true := by
  refine all_of_chunks (expand 9 (ROOTS)) _ 16 4 (by omega) (fun i hi => ?_) part_1_len
  match i, hi with
  | 0, _ => exact part_2
  | 1, _ => exact part_3
  | 2, _ => exact part_4
  | 3, _ => exact part_5
  | j + 4, h => exact absurd h (by omega)
lemma roots_ok : (ROOTS).all (fun l => !nopt 10 l) = true := expand_refute 8 (ROOTS) roots_ok_open part_1
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 10 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : ∀ i, C.eval (List.ofFn (x i)) = y i) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 8
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildP C.gates hF 8 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 10 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (10 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  obtain ⟨C, basis, hs, hv⟩ := sz
  apply refute_core C (fun g hg => ⟨(basis g hg).1, (basis g hg).2, by simp [NT]⟩) hs
  exact fun i => (hv (x i)).trans (fits i)
end PEqualNP.Outside.V_meta_124607__k13.RootISIS

namespace PEqualNP.Outside.V_meta_124607__k13.RootISII
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 26) (j : Fin 8) : Bool := (![0, 1, 2, 4, 8, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 64, 64, 65, 66, 68, 72, 128, 129, 130, 132, 136] : Fin 26 → Nat) i |>.testBit j.val
def y (i : Fin 26) : Bool := (39656194 : Nat).testBit i.val
theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 11) (fits : ∀ i, f (x i) = y i) : False := by
  have eqv : x 15 = x 16 := by decide +kernel
  have h := (fits 15).symm.trans ((congrArg f eqv).trans (fits 16))
  exact (by decide : y 15 ≠ y 16) h
end PEqualNP.Outside.V_meta_124607__k13.RootISII

namespace PEqualNP.Outside.V_meta_124607__k13.RootISI
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 30) (j : Fin 9) : Bool := (![0, 1, 2, 4, 8, 16, 32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 128, 129, 130, 132, 136, 144, 256, 257, 258, 260, 264, 272] : Fin 30 → Nat) i |>.testBit j.val
def y (i : Fin 30) : Bool := (317744642 : Nat).testBit i.val
def perm : Fin 9 → Fin 9 := ![0, 1, 2, 3, 8, 4, 5, 6, 7]
def ss : Fin 25 → Fin 30 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISIS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootISIS.y i := by decide +kernel
def ii : Fin 26 → Fin 30 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 23, 19, 20, 21, 22, 24, 25, 26, 27, 28]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISII.x i) (x (ii i) 4) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootISII.y i := by decide +kernel
theorem impossible (f : (Fin 9 → Bool) → Bool) (sz : HasCircuitSize 9 f 11) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 9 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 9 F 11 := Wires.relabel_size perm f 11 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISIS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootISIS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 9 → Bool, F (Function.update v (Fin.last 8) (!v (Fin.last 8))) ≠ F v
  · have nc : ∃ a z : Fin 8 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootISIS.x 1, PEqualNP.Outside.V_meta_124607__k13.RootISIS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 8 F false 11 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootISIS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 9 → Fin 8 := Fin.snoc id (0 : Fin 8)
    have sz' := Wires.relabel_size pick F 11 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootISII.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootISII.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISII.x i) (x (ii i) 4)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootISI

namespace PEqualNP.Outside.V_meta_124607__k13.RootIS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 30) (j : Fin 10) : Bool := (![32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 128, 129, 130, 132, 136, 144, 256, 257, 258, 260, 264, 272, 512, 513, 514, 516, 520, 528] : Fin 30 → Nat) i |>.testBit j.val
def y (i : Fin 30) : Bool := (317743256 : Nat).testBit i.val
def perm : Fin 10 → Fin 10 := ![0, 1, 2, 3, 4, 5, 9, 6, 7, 8]
def ss : Fin 24 → Fin 30 := ![0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootISS.y i := by decide +kernel
def ii : Fin 30 → Fin 30 := ![6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISI.x i) (x (ii i) 6) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootISI.y i := by decide +kernel
theorem impossible (f : (Fin 10 → Bool) → Bool) (sz : HasCircuitSize 10 f 11) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 10 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 10 F 11 := Wires.relabel_size perm f 11 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootISS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 10 → Bool, F (Function.update v (Fin.last 9) (!v (Fin.last 9))) ≠ F v
  · have nc : ∃ a z : Fin 9 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootISS.x 3, PEqualNP.Outside.V_meta_124607__k13.RootISS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 9 F false 11 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootISS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 10 → Fin 9 := Fin.snoc id (0 : Fin 9)
    have sz' := Wires.relabel_size pick F 11 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootISI.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootISI.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootISI.x i) (x (ii i) 6)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootIS

namespace PEqualNP.Outside.V_meta_124607__k13.RootIISS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 24) (j : Fin 8) : Bool := (![0, 1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 132] : Fin 24 → Nat) i |>.testBit j.val
def y (i : Fin 24) : Bool := (11297412 : Nat).testBit i.val
open PEqualNP.Outside.V_meta_124607__k13.Engine
def rows2P : List (Fin 24) := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,0,1,3,4,5,6,8,10,11,12,15,16,17,20,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22]
def oneRow (i : Fin 24) := List.ofFn (x i)
def X2P := rows2P.map oneRow
def INP2P : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40488091012 60) 0x202440488091012) 60) 0x202440480000000) 60) 0xfffe00000000000) 60) 0xfffffffc0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff028205040a0 60) 0x8141028205040a0) 60) 0x814102800000000) 60) 0x3fffffff) 60) 0x7fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14102820504 60) 0xa0814102820504) 60) 0xa081413fffffff) 60) 0x1fffc0000000) 60) 0x3fff8000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe001c0038 60) 0x7000e001c0038) 60) 0x7000e00000000) 60) 0x0) 60) 0x3fff8000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7000e001c0 60) 0x38007000e001c0) 60) 0x38007000000000) 60) 0x0) 60) 0x1fffc0000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18003000600 60) 0xc0018003000600) 60) 0xc0018000000000) 60) 0x7fff) 60) 0xfffe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6000c001800 60) 0x30006000c001800) 60) 0x300060000000000) 60) 0x1fffffff8000) 60) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff80030006000 60) 0xc00180030006000) 60) 0xc0018003fffffff) 60) 0xfffe00000000000) 60) 0x0)]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 8 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 8).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map y) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok : (ROOTS).all (fun l => !nopt 10 l) = true := by decide +kernel
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 10 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : ∀ i, C.eval (List.ofFn (x i)) = y i) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 8
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildP C.gates hF 8 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 10 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (10 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 10) (fits : ∀ i, f (x i) = y i) : False := by
  obtain ⟨C, basis, hs, hv⟩ := sz
  apply refute_core C (fun g hg => ⟨(basis g hg).1, (basis g hg).2, by simp [NT]⟩) hs
  exact fun i => (hv (x i)).trans (fits i)
end PEqualNP.Outside.V_meta_124607__k13.RootIISS

namespace PEqualNP.Outside.V_meta_124607__k13.RootIISI
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 26) (j : Fin 8) : Bool := (![0, 1, 2, 4, 8, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 64, 65, 66, 68, 128, 129, 130, 132] : Fin 26 → Nat) i |>.testBit j.val
def y (i : Fin 26) : Bool := (45401380 : Nat).testBit i.val
theorem impossible (f : (Fin 8 → Bool) → Bool) (sz : HasCircuitSize 8 f 11) (fits : ∀ i, f (x i) = y i) : False := by
  have eqv : x 4 = x 5 := by decide +kernel
  have h := (fits 4).symm.trans ((congrArg f eqv).trans (fits 5))
  exact (by decide : y 4 ≠ y 5) h
end PEqualNP.Outside.V_meta_124607__k13.RootIISI

namespace PEqualNP.Outside.V_meta_124607__k13.RootIIS
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 30) (j : Fin 9) : Bool := (![0, 1, 2, 4, 8, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 64, 65, 66, 68, 72, 128, 129, 130, 132, 136, 256, 257, 258, 260, 264] : Fin 30 → Nat) i |>.testBit j.val
def y (i : Fin 30) : Bool := (633539332 : Nat).testBit i.val
def perm : Fin 9 → Fin 9 := ![0, 1, 8, 2, 3, 4, 5, 6, 7]
def ss : Fin 24 → Fin 30 := ![0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIISS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootIISS.y i := by decide +kernel
def ii : Fin 26 → Fin 30 := ![0, 1, 2, 4, 5, 8, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 23, 21, 22, 24, 25, 26, 27, 29]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIISI.x i) (x (ii i) 2) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootIISI.y i := by decide +kernel
theorem impossible (f : (Fin 9 → Bool) → Bool) (sz : HasCircuitSize 9 f 11) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 9 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 9 F 11 := Wires.relabel_size perm f 11 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIISS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootIISS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 9 → Bool, F (Function.update v (Fin.last 8) (!v (Fin.last 8))) ≠ F v
  · have nc : ∃ a z : Fin 8 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootIISS.x 2, PEqualNP.Outside.V_meta_124607__k13.RootIISS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 8 F false 11 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootIISS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 9 → Fin 8 := Fin.snoc id (0 : Fin 8)
    have sz' := Wires.relabel_size pick F 11 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootIISI.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootIISI.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIISI.x i) (x (ii i) 2)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootIIS

namespace PEqualNP.Outside.V_meta_124607__k13.RootIII
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 31) (j : Fin 9) : Bool := (![0, 1, 2, 4, 8, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 64, 65, 66, 68, 72, 128, 128, 129, 130, 132, 136, 256, 257, 258, 260, 264] : Fin 31 → Nat) i |>.testBit j.val
def y (i : Fin 31) : Bool := (1268976388 : Nat).testBit i.val
theorem impossible (f : (Fin 9 → Bool) → Bool) (sz : HasCircuitSize 9 f 12) (fits : ∀ i, f (x i) = y i) : False := by
  have eqv : x 20 = x 21 := by decide +kernel
  have h := (fits 20).symm.trans ((congrArg f eqv).trans (fits 21))
  exact (by decide : y 20 ≠ y 21) h
end PEqualNP.Outside.V_meta_124607__k13.RootIII

namespace PEqualNP.Outside.V_meta_124607__k13.RootII
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 36) (j : Fin 10) : Bool := (![0, 1, 2, 4, 8, 16, 32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 128, 129, 130, 132, 136, 144, 256, 257, 258, 260, 264, 272, 512, 513, 514, 516, 520, 528] : Fin 36 → Nat) i |>.testBit j.val
def y (i : Fin 36) : Bool := (20335568388 : Nat).testBit i.val
def perm : Fin 10 → Fin 10 := ![0, 1, 2, 3, 9, 4, 5, 6, 7, 8]
def ss : Fin 30 → Fin 36 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIIS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootIIS.y i := by decide +kernel
def ii : Fin 31 → Fin 36 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 29, 25, 26, 27, 28, 30, 31, 32, 33, 34]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIII.x i) (x (ii i) 4) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootIII.y i := by decide +kernel
theorem impossible (f : (Fin 10 → Bool) → Bool) (sz : HasCircuitSize 10 f 12) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 10 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 10 F 12 := Wires.relabel_size perm f 12 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIIS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootIIS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 10 → Bool, F (Function.update v (Fin.last 9) (!v (Fin.last 9))) ≠ F v
  · have nc : ∃ a z : Fin 9 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootIIS.x 2, PEqualNP.Outside.V_meta_124607__k13.RootIIS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 9 F false 12 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootIIS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 10 → Fin 9 := Fin.snoc id (0 : Fin 9)
    have sz' := Wires.relabel_size pick F 12 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootIII.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootIII.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIII.x i) (x (ii i) 4)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootII

namespace PEqualNP.Outside.V_meta_124607__k13.RootI
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 36) (j : Fin 11) : Bool := (![32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 128, 129, 130, 132, 136, 144, 256, 257, 258, 260, 264, 272, 512, 513, 514, 516, 520, 528, 1024, 1025, 1026, 1028, 1032, 1040] : Fin 36 → Nat) i |>.testBit j.val
def y (i : Fin 36) : Bool := (20335568388 : Nat).testBit i.val
def perm : Fin 11 → Fin 11 := ![0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9]
def ss : Fin 30 → Fin 36 := ![6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootIS.y i := by decide +kernel
def ii : Fin 36 → Fin 36 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootII.x i) (x (ii i) 5) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootII.y i := by decide +kernel
theorem impossible (f : (Fin 11 → Bool) → Bool) (sz : HasCircuitSize 11 f 12) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 11 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 11 F 12 := Wires.relabel_size perm f 12 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootIS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootIS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 11 → Bool, F (Function.update v (Fin.last 10) (!v (Fin.last 10))) ≠ F v
  · have nc : ∃ a z : Fin 10 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootIS.x 3, PEqualNP.Outside.V_meta_124607__k13.RootIS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 10 F false 12 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootIS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 11 → Fin 10 := Fin.snoc id (0 : Fin 10)
    have sz' := Wires.relabel_size pick F 12 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootII.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootII.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootII.x i) (x (ii i) 5)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.RootI

namespace PEqualNP.Outside.V_meta_124607__k13.Root
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 36) (j : Fin 12) : Bool := (![65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 257, 258, 260, 264, 272, 288, 513, 514, 516, 520, 528, 544, 1025, 1026, 1028, 1032, 1040, 1056, 2049, 2050, 2052, 2056, 2064, 2080] : Fin 36 → Nat) i |>.testBit j.val
def y (i : Fin 36) : Bool := (10167784194 : Nat).testBit i.val
def perm : Fin 12 → Fin 12 := ![0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 9, 10]
def ss : Fin 30 → Fin 36 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34]
theorem sseq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootS.x i) false ∘ perm = x (ss i) := by decide +kernel
theorem ssy : ∀ i, y (ss i) = PEqualNP.Outside.V_meta_124607__k13.RootS.y i := by decide +kernel
def ii : Fin 36 → Fin 36 := ![5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 29, 24, 25, 26, 27, 28, 35, 30, 31, 32, 33, 34]
theorem iieq : ∀ i, Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootI.x i) (x (ii i) 5) ∘ perm = x (ii i) := by decide +kernel
theorem iiy : ∀ i, y (ii i) = PEqualNP.Outside.V_meta_124607__k13.RootI.y i := by decide +kernel
theorem impossible (f : (Fin 12 → Bool) → Bool) (sz : HasCircuitSize 12 f 12) (fits : ∀ i, f (x i) = y i) : False := by
  let F : (Fin 12 → Bool) → Bool := fun v => f (v ∘ perm)
  have sizeF : HasCircuitSize 12 F 12 := Wires.relabel_size perm f 12 sz
  have hh (i) : F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootS.x i) false) = PEqualNP.Outside.V_meta_124607__k13.RootS.y i := by
    change f _ = _
    rw [sseq, fits, ssy]
  by_cases dep : ∃ v : Fin 12 → Bool, F (Function.update v (Fin.last 11) (!v (Fin.last 11))) ≠ F v
  · have nc : ∃ a z : Fin 11 → Bool, F (Fin.snoc a false) ≠ F (Fin.snoc z false) := by
      refine ⟨PEqualNP.Outside.V_meta_124607__k13.RootS.x 1, PEqualNP.Outside.V_meta_124607__k13.RootS.x 0, ?_⟩
      rw [hh, hh]
      decide
    obtain ⟨t, ht, C, hb, hs, eqC⟩ := Wires.gate_elim_one 11 F false 12 dep nc sizeF
    exact PEqualNP.Outside.V_meta_124607__k13.RootS.impossible _ ⟨C, hb, by omega, eqC⟩ hh
  · let pick : Fin 12 → Fin 11 := Fin.snoc id (0 : Fin 11)
    have sz' := Wires.relabel_size pick F 12 sizeF
    apply PEqualNP.Outside.V_meta_124607__k13.RootI.impossible (fun v => F (v ∘ pick)) sz'
    intro i
    have same : F (PEqualNP.Outside.V_meta_124607__k13.RootI.x i ∘ pick) = F (Fin.snoc (PEqualNP.Outside.V_meta_124607__k13.RootI.x i) (x (ii i) 5)) := by
      apply ignoreLast dep
      intro j
      simp [pick, Function.comp_def]
    rw [same]
    change f _ = _
    rw [iieq, fits, iiy]
end PEqualNP.Outside.V_meta_124607__k13.Root

namespace PEqualNP.Outside.V_meta_124607__k13.Finish
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Represents
def row : Fin 36 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5]
def col : Fin 36 → Fin 6 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5]
theorem xb : ∀ i, List.ofFn (Root.x i) = oneEach (row i) (col i) := by decide +kernel
theorem yb : ∀ i, Nat.testBit 281618028 (6 * (row i).val + (col i).val) = Root.y i := by decide +kernel
theorem lower (C : Circuit) (hb : FanInTwo C)
  (hr : Represents (fun (i j : Fin 6) => Nat.testBit 281618028 (6 * i.val+j.val)) C) : 13 ≤ C.size := by
  by_contra! hn
  apply Root.impossible (fun u => C.eval (List.ofFn u)) ⟨C, hb, by omega, fun _ => rfl⟩
  intro i
  change C.eval (List.ofFn (Root.x i)) = _
  rw [xb, hr]
  exact yb i
end PEqualNP.Outside.V_meta_124607__k13.Finish
namespace PEqualNP.Outside.V_meta_124607__k13
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [9, 3]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [10, 19]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [21, 20]⟩, ⟨.and, [22, 23]⟩], 24⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124607__k13

open PEqualNP.Outside.V_meta_124607__k13 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124607__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 281618028 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 281618028 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb _ _ hr => Finish.lower C hb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
