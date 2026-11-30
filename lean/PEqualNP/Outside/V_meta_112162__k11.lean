import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112162__k11

def packedWords (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc limb => Nat.lor (Nat.shiftLeft acc 64) limb) 0

end PEqualNP.Outside.V_meta_112162__k11

namespace PEqualNP.Outside.V_meta_112162__k11.Minor

namespace Leaf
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

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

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

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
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

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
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

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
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

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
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

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori} {pool : Nat → Nat → List Nat} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori (pool s i) s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := PT s j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  HT s (hk zs)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs : List ℕ) (pool : Nat → Nat → List Nat)
    (NN : Nat → Nat) (HT PT : Nat → Nat → Nat)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen HT) id (pool s i) s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def target : BFn 6 := fun x => (18446744009233463296 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows : List Nat := [2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10, 16, 16, 17, 17, 17, 20, 20, 20, 20, 24, 24, 24, 25, 25, 25, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 20, 20, 20, 20, 20, 20, 25, 25, 25, 25, 25, 25, 25, 35, 35, 35, 35, 35, 35, 35, 18, 11, 19, 12, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 40, 11, 13, 41, 11, 14, 26, 42, 18, 48, 19, 21, 49, 21, 22, 28, 52, 26, 28, 56, 27, 29, 57, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 43, 51, 11, 12, 18, 21, 36, 40, 48, 12, 18, 21, 36, 40, 48, 11, 12, 18, 36, 40, 48, 11, 12, 18, 21, 36, 40, 48, 11, 12, 18, 21, 36, 40, 48]
def roots : List Nat := [(PEqualNP.Outside.V_meta_112162__k11.packedWords [0x48904413c, 0x71c0f079c737ffe0, 0x1ff8e380e0738e6]), (PEqualNP.Outside.V_meta_112162__k11.packedWords [0x2851420bf, 0x804917c9f83ff000, 0x7ffff00000783f07]), (PEqualNP.Outside.V_meta_112162__k11.packedWords [0xd1a28d344, 0x9297a093ffc0001f, 0x81fc0000f0003ff8]), (PEqualNP.Outside.V_meta_112162__k11.packedWords [0x11a34d1469, 0x25fa03fe49500fe0, 0x7e00003f007fc000]), (PEqualNP.Outside.V_meta_112162__k11.packedWords [0x264c926992, 0x49fffd0092280fff, 0x8000003fff800000]), (PEqualNP.Outside.V_meta_112162__k11.packedWords [0x3870e38e1f, 0xff244a252487f000, 0x3ffc000000000])]

def count : Nat → Nat
  | 9 => 1
  | 8 => 51
  | 7 => 903
  | 6 => 975
  | 5 => 69
  | 4 => 3
  | _ => 0

def parents_8_word (i : Nat) : Nat :=
  (if i < 5 then (if i < 2 then (if i < 1 then 1099810825135205955 else 815401280692301395) else (if i < 3 then 1018165420742613841 else (if i < 4 then 360305841613771781 else 1090404507186115844))) else (if i < 8 then (if i < 6 then 1099710842604114946 else (if i < 7 then 72339134864297729 else 72128234174565889)) else (if i < 9 then 1032701106194615890 else (if i < 10 then 1104477083237822288 else 1025))))

def parents_8 (i : Nat) : Nat :=
  fld (parents_8_word (i / 5)) 12 (i % 5)

def parents_7_word (i : Nat) : Nat :=
  (if i < 150 then (if i < 75 then (if i < 37 then (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 2269403678158676 else 5528426752860705) else (if i < 3 then 6955525658173700 else 5529549674003296)) else (if i < 6 then (if i < 5 then 11388763678833232 else 13708758958735360) else (if i < 7 then 9834108993669696 else (if i < 8 then 4240145328149765 else 2903099795650054)))) else (if i < 13 then (if i < 11 then (if i < 10 then 281515108898052 else 6392655160339040) else (if i < 12 then 7989172217095428 else 2780814111166722)) else (if i < 15 then (if i < 14 then 1706834366446384 else 9839749086881024) else (if i < 16 then 2005648795597601 else (if i < 17 then 7582377828178691 else 8552077630942980))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 1302099866605060 else 481689575686402) else (if i < 21 then 13427253246762497 else 4802970612927024)) else (if i < 24 then (if i < 23 then 13429445705072900 else 3219658555796320) else (if i < 25 then 480581834262291 else (if i < 26 then 299297623261184 else 8831502142260998)))) else (if i < 32 then (if i < 29 then (if i < 28 then 8923679275427073 else 2797319930015506) else (if i < 30 then 8923731263941474 else (if i < 31 then 11382402559680356 else 3078812141360914))) else (if i < 34 then (if i < 33 then 580755680998917 else 2603892845080404) else (if i < 35 then 6016737074342480 else (if i < 36 then 12092806445428993 else 13898239359941456)))))) else (if i < 56 then (if i < 46 then (if i < 41 then (if i < 39 then (if i < 38 then 6952291748577542 else 11224191202232928) else (if i < 40 then 299206078657298 else 2779708202721536)) else (if i < 43 then (if i < 42 then 1143777645851411 else 6937924813762822) else (if i < 44 then 4873321418104595 else (if i < 45 then 2093678042883072 else 580622608093440)))) else (if i < 51 then (if i < 48 then (if i < 47 then 13053695445042721 else 759782198826757) else (if i < 49 then 2170439242161985 else (if i < 50 then 743280552527634 else 3084341039930962))) else (if i < 53 then (if i < 52 then 2094620867636818 else 3365895766407776) else (if i < 54 then 8644510810140418 else (if i < 55 then 5031585394538246 else 7796739721676293))))) else (if i < 65 then (if i < 60 then (if i < 58 then (if i < 57 then 1425252623335683 else 1530738558914131) else (if i < 59 then 3082115843504962 else 1706608074206997)) else (if i < 62 then (if i < 61 then 5052408469679634 else 5333906681261648) else (if i < 63 then 11224092204243536 else (if i < 64 then 11452826258010112 else 2251822833142576)))) else (if i < 70 then (if i < 67 then (if i < 66 then 13781635451340548 else 8624713359236866) else (if i < 68 then 5453883087032320 else (if i < 69 then 8763192180390752 else 2550874438383107))) else (if i < 72 then (if i < 71 then 1759435500369410 else 12226851628691456) else (if i < 73 then 8907217852728112 else (if i < 74 then 5318356266407776 else 8007000369734659))))))) else (if i < 112 then (if i < 93 then (if i < 84 then (if i < 79 then (if i < 77 then (if i < 76 then 5753032659460353 else 5312910675322371) else (if i < 78 then 5313116544534275 else 3435991085434628)) else (if i < 81 then (if i < 80 then 12772288987719457 else 13130370761433349) else (if i < 82 then 1988142463309316 else (if i < 83 then 1957269680312865 else 3377704687447890)))) else (if i < 88 then (if i < 86 then (if i < 85 then 2380461956169988 else 1460446675348240) else (if i < 87 then 9024810655002416 else 11241788824654082)) else (if i < 90 then (if i < 89 then 9816582687633670 else 1042435417640788) else (if i < 91 then 5754026877329219 else (if i < 92 then 9113099592851456 else 1326089676178182))))) else (if i < 102 then (if i < 97 then (if i < 95 then (if i < 94 then 758674700946240 else 462966806617874) else (if i < 96 then 11740605500097328 else 2885511904245252)) else (if i < 99 then (if i < 98 then 6931567952063280 else 5052332031635714) else (if i < 100 then 5333830094328836 else (if i < 101 then 1940932183246625 else 200119774113617)))) else (if i < 107 then (if i < 104 then (if i < 103 then 3083177111669601 else 5471524464114433) else (if i < 105 then 6674036327463505 else (if i < 106 then 2780885091478049 else 10033225829613059))) else (if i < 109 then (if i < 108 then 11223898930558726 else 4119894363513090) else (if i < 110 then 125424727011587 else (if i < 111 then 8268555142830913 else 3576731592863282)))))) else (if i < 131 then (if i < 121 then (if i < 116 then (if i < 114 then (if i < 113 then 5928996193809923 else 1023736996732754) else (if i < 115 then 4785126907194881 else 1935391385805062)) else (if i < 118 then (if i < 117 then 5031659413996352 else 7800051922656033) else (if i < 119 then 6087018108312097 else (if i < 120 then 9834191319527683 else 9816653366064659)))) else (if i < 126 then (if i < 123 then (if i < 122 then 1939625094487888 else 404972147653377) else (if i < 124 then 3676779836205632 else (if i < 125 then 481587637164609 else 9834406132146432))) else (if i < 128 then (if i < 127 then 6773451659976275 else 3066768474101253) else (if i < 129 then 2603654143336707 else (if i < 130 then 1024858334998277 else 3062501802022144))))) else (if i < 140 then (if i < 135 then (if i < 133 then (if i < 132 then 4239866024500754 else 7705810075984130) else (if i < 134 then 2801774889011792 else 967934164377348)) else (if i < 137 then (if i < 136 then 11382431010422532 else 5365801897712389) else (if i < 138 then 5154537423311876 else (if i < 139 then 12437973434402656 else 8743336815170816)))) else (if i < 145 then (if i < 142 then (if i < 141 then 3858205898889809 else 12848978849445382) else (if i < 143 then 11927857429770067 else (if i < 144 then 4802775930220800 else 5084229701268995))) else (if i < 147 then (if i < 146 then 5318551892936195 else 5312989322878513) else (if i < 148 then 3296356139965264 else (if i < 149 then 8363030871041026 else 12438042083164675)))))))) else (if i < 225 then (if i < 187 then (if i < 168 then (if i < 159 then (if i < 154 then (if i < 152 then (if i < 151 then 1326045786702595 else 5053540864622853) else (if i < 153 then 5753970975200771 else 7587973416632576)) else (if i < 156 then (if i < 155 then 3133702628460293 else 299166014193923) else (if i < 157 then 5928801784232529 else (if i < 158 then 3395296897867521 else 7585636887650563)))) else (if i < 163 then (if i < 161 then (if i < 160 then 580825009182467 else 8148772798347873) else (if i < 162 then 5036001248524035 else 5471473595056384)) else (if i < 165 then (if i < 164 then 8906066067730691 else 3061324586497794) else (if i < 166 then 2451915633150560 else (if i < 167 then 5037161402077440 else 5336020820500305))))) else (if i < 177 then (if i < 172 then (if i < 170 then (if i < 169 then 2798553848653589 else 5647254610331141) else (if i < 171 then 9113191217375824 else 1143839662583572)) else (if i < 174 then (if i < 173 then 2603808890976005 else 13528396840584980) else (if i < 175 then 6035544891019522 else (if i < 176 then 5335048858217985 else 12772141149797201)))) else (if i < 182 then (if i < 179 then (if i < 178 then 6954411809896195 else 6491739385778947) else (if i < 180 then 6093505185982241 else (if i < 181 then 3277688656366436 else 11452742229302114))) else (if i < 184 then (if i < 183 then 3274441949785665 else 3648525016309313) else (if i < 185 then 7054694644480514 else (if i < 186 then 6773250466029061 else 1233934306701568)))))) else (if i < 206 then (if i < 196 then (if i < 191 then (if i < 189 then (if i < 188 then 1530797958158082 else 7336103053119749) else (if i < 190 then 7565880934833667 else 5330503985847088)) else (if i < 193 then (if i < 192 then 4345683747539792 else 8081517523778401) else (if i < 194 then 12300244499735043 else (if i < 195 then 8131193498403664 else 12578692329949777)))) else (if i < 201 then (if i < 198 then (if i < 197 then 11241639502770432 else 11241480661083141) else (if i < 199 then 11839568119266128 else (if i < 200 then 8180670329603588 else 967873297140580))) else (if i < 203 then (if i < 202 then 126466789737232 else 2076039710952197) else (if i < 204 then 6298330498654464 else (if i < 205 then 8150913839797761 else 7568015177562913))))) else (if i < 215 then (if i < 210 then (if i < 208 then (if i < 207 then 7617666806274912 else 4702645660020995) else (if i < 209 then 8270618495926531 else 7987242299633492)) else (if i < 212 then (if i < 211 then 7587879060614736 else 4855582331528453) else (if i < 213 then 5137076568492864 else (if i < 214 then 1603295873786371 else 8180622128374576)))) else (if i < 220 then (if i < 217 then (if i < 216 then 1603370033178371 else 17749979955457) else (if i < 218 then 9834268626352944 else (if i < 219 then 9306367492123474 else 5472421172244274))) else (if i < 222 then (if i < 221 then 9185390627947344 else 299414652719364) else (if i < 223 then 11458031825286945 else (if i < 224 then 7570365661184259 else 195713824830980))))))) else (if i < 263 then (if i < 244 then (if i < 234 then (if i < 229 then (if i < 227 then (if i < 226 then 2094715014645584 else 3560220866689857) else (if i < 228 then 475063850639622 else 194616847555392)) else (if i < 231 then (if i < 230 then 404902556217605 else 1759319603292720) else (if i < 232 then 7586882159270496 else (if i < 233 then 1466766446432512 else 3838416970905092)))) else (if i < 239 then (if i < 236 then (if i < 235 then 2165079735089665 else 388338125525248) else (if i < 237 then 6935732988166402 else (if i < 238 then 2165173477739363 else 2152891482647136))) else (if i < 241 then (if i < 240 then 7987095079938640 else 1759571556281921) else (if i < 242 then 13357990863080032 else (if i < 243 then 1251459463159555 else 2728062564281937))))) else (if i < 253 then (if i < 248 then (if i < 246 then (if i < 245 then 2450842699811361 else 1532830744616770) else (if i < 247 then 4136462489258544 else 9640736685698865)) else (if i < 250 then (if i < 249 then 6034281278545410 else 9587857560445744) else (if i < 251 then 8414806114121234 else (if i < 252 then 7218331291786756 else 1425408848843009)))) else (if i < 258 then (if i < 255 then (if i < 254 then 3204052997949280 else 1706658829440515) else (if i < 256 then 1706731646285318 else (if i < 257 then 7569042026346243 else 10150842435237409))) else (if i < 260 then (if i < 259 then 12683971977837059 else 1161301443763040) else (if i < 261 then 950340905110320 else (if i < 262 then 13569094154766896 else 580589069561604)))))) else (if i < 282 then (if i < 272 then (if i < 267 then (if i < 265 then (if i < 264 then 7234799878168834 else 2783008147163952) else (if i < 266 then 6315877117352800 else 3577820114612048)) else (if i < 269 then (if i < 268 then 11229465489491792 else 5527337698104321) else (if i < 270 then 2093637048997380 else (if i < 271 then 2885219049043733 else 9820978205054497)))) else (if i < 277 then (if i < 274 then (if i < 273 then 9869231017460576 else 8080407858375216) else (if i < 275 then 11245916824590928 else (if i < 276 then 9839635745412612 else 11276616433068547))) else (if i < 279 then (if i < 278 then 7586646023209222 else 9816722275594501) else (if i < 280 then 2379351820148483 else (if i < 281 then 1395563791992578 else 299517006618178))))) else (if i < 291 then (if i < 286 then (if i < 284 then (if i < 283 then 2551220305683716 else 196830524911106) else (if i < 285 then 2832641212827429 else 2832697429353731)) else (if i < 288 then (if i < 287 then 1957242249720069 else 7494352189268226) else (if i < 289 then 7567975993604688 else (if i < 290 then 5548247230738002 else 5330720822296322)))) else (if i < 296 then (if i < 293 then (if i < 292 then 862441940465410 else 13709843450391105) else (if i < 294 then 1326168796966465 else (if i < 295 then 7705723442341122 else 6104561975579397))) else (if i < 298 then (if i < 297 then 4703721415409458 else 12004480905463568) else (if i < 299 then 3677124507517186 else (if i < 300 then 405969662132486 else 862022444054277)))))))))

def parents_7 (i : Nat) : Nat :=
  fld (parents_7_word (i / 3)) 18 (i % 3)

def parents_6_word (i : Nat) : Nat :=
  (if i < 244 then (if i < 122 then (if i < 61 then (if i < 30 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 51539612420 else (if i < 2 then 5226309415172 else 10636499968545)) else (if i < 5 then (if i < 4 then 5277853545314 else 13455328342277) else (if i < 6 then 158051404625 else 9734618914816))) else (if i < 11 then (if i < 9 then (if i < 8 then 1719072338784 else 7270319603969) else (if i < 10 then 8318295855361 else 4897345024833)) else (if i < 13 then (if i < 12 then 1687058408290 else 6617489685313) else (if i < 14 then 6102098719568 else 8573844392708)))) else (if i < 22 then (if i < 18 then (if i < 16 then 2923888077632 else (if i < 17 then 1704183640913 else 3894797631745)) else (if i < 20 then (if i < 19 then 8583697822514 else 1978987324240) else (if i < 21 then 3799990727520 else 704375559941))) else (if i < 26 then (if i < 24 then (if i < 23 then 1309228155140 else 6205491180352) else (if i < 25 then 6617493160197 else 13505537437696)) else (if i < 28 then (if i < 27 then 1256430863109 else 6737754109712) else (if i < 29 then 52621753152 else 2820860371204))))) else (if i < 45 then (if i < 37 then (if i < 33 then (if i < 31 then 6394470196032 else (if i < 32 then 14193997127936 else 5979677950724)) else (if i < 35 then (if i < 34 then 5979685261312 else 3540131916289) else (if i < 36 then 2700479410947 else 10464701170465))) else (if i < 41 then (if i < 39 then (if i < 38 then 3731342902021 else 3765704975184) else (if i < 40 then 9538187817809 else 1377749678929)) else (if i < 43 then (if i < 42 then 8128247218962 else 12474755572576) else (if i < 44 then 1077370561298 else 1515125559296)))) else (if i < 53 then (if i < 49 then (if i < 47 then (if i < 46 then 705462899203 else 7802970773264) else (if i < 48 then 1256286515458 else 3403775107873)) else (if i < 51 then (if i < 50 then 4161152352804 else 12749623042306) else (if i < 52 then 4262772511524 else 8499070755332))) else (if i < 57 then (if i < 55 then (if i < 54 then 9244943209296 else 9864490302288) else (if i < 56 then 8918640112149 else 1117780144929)) else (if i < 59 then (if i < 58 then 1893024416000 else 12269984133938) else (if i < 60 then 7802974588928 else 3199081185540)))))) else (if i < 91 then (if i < 76 then (if i < 68 then (if i < 64 then (if i < 62 then 1875832882016 else (if i < 63 then 9244935520514 else 3841856094977)) else (if i < 66 then (if i < 65 then 3540147937810 else 2011119493636) else (if i < 67 then 14261464277537 else 2113125238530))) else (if i < 72 then (if i < 70 then (if i < 69 then 586402291968 else 7339428151811) else (if i < 71 then 6840834782017 else 3507998593280)) else (if i < 74 then (if i < 73 then 8593360781872 else 3403783209793) else (if i < 75 then 3883745317122 else 1461369006883)))) else (if i < 83 then (if i < 79 then (if i < 77 then 3508003296049 else (if i < 78 then 3800112431365 else 7147905061409)) else (if i < 81 then (if i < 80 then 2069168689670 else 2752408466209) else (if i < 82 then 1307966546437 else 5500858466821))) else (if i < 87 then (if i < 85 then (if i < 84 then 8765290959652 else 4227342799106) else (if i < 86 then 4234032972548 else 1240377718276)) else (if i < 89 then (if i < 88 then 5671517643268 else 621781013328) else (if i < 90 then 3180443402496 else 7939265663237))))) else (if i < 106 then (if i < 98 then (if i < 94 then (if i < 92 then 1669683749122 else (if i < 93 then 14140107919617 else 7442123277074)) else (if i < 96 then (if i < 95 then 3387735625986 else 9632946541316) else (if i < 97 then 4160838781729 else 9948219933444))) else (if i < 102 then (if i < 100 then (if i < 99 then 6359780208896 else 12802299462420) else (if i < 101 then 1806047769381 else 1445394921280)) else (if i < 104 then (if i < 103 then 5449575821570 else 10998673883954) else (if i < 105 then 1479643802451 else 1051403854672)))) else (if i < 114 then (if i < 110 then (if i < 108 then (if i < 107 then 3147155129124 else 6066658595329) else (if i < 109 then 4742728657697 else 1755648918352)) else (if i < 112 then (if i < 111 then 8473308754784 else 1719073632774) else (if i < 113 then 8937089913093 else 1754705888096))) else (if i < 118 then (if i < 116 then (if i < 115 then 13888945988100 else 9959292846625) else (if i < 117 then 8584902230016 else 20608553476)) else (if i < 120 then (if i < 119 then 13455394378499 else 8952880734736) else (if i < 121 then 6307177308705 else 3387668861184))))))) else (if i < 183 then (if i < 152 then (if i < 137 then (if i < 129 then (if i < 125 then (if i < 123 then 4065193579268 else (if i < 124 then 484265956112 else 3711925977346)) else (if i < 127 then (if i < 126 then 2114206630404 else 519021585157) else (if i < 128 then 8995822187011 else 1755581698853))) else (if i < 133 then (if i < 131 then (if i < 130 then 5243169927425 else 1515058209585) else (if i < 132 then 9175126197089 else 6257096389379)) else (if i < 135 then (if i < 134 then 4054450426660 else 4088810632965) else (if i < 136 then 1910526616352 else 4123170383621)))) else (if i < 144 then (if i < 140 then (if i < 138 then 1996226605314 else (if i < 139 then 13660166922755 else 4226248208929)) else (if i < 142 then (if i < 141 then 4727825326597 else 5979670622997) else (if i < 143 then 11041629102337 else 2082004361477))) else (if i < 148 then (if i < 146 then (if i < 145 then 3368335569728 else 11110087713569) else (if i < 147 then 10103924552468 else 11350873772290)) else (if i < 150 then (if i < 149 then 3199013282050 else 7767471424260) else (if i < 151 then 3591675257680 else 3711940774740))))) else (if i < 167 then (if i < 159 then (if i < 155 then (if i < 153 then 4227325796608 else (if i < 154 then 4367183553376 else 8232652505936)) else (if i < 157 then (if i < 156 then 3059099758849 else 3076279952132) else (if i < 158 then 12905504760578 else 7732018443072))) else (if i < 163 then (if i < 161 then (if i < 160 then 4951039157072 else 261121352452) else (if i < 162 then 4452820026115 else 15344862822656)) else (if i < 165 then (if i < 164 then 4089896157441 else 4124257784324) else (if i < 166 then 11220616585729 else 3368341341009)))) else (if i < 175 then (if i < 171 then (if i < 169 then (if i < 168 then 24789344514 else 4813603238404) else (if i < 170 then 8849864279829 else 11015930290691)) else (if i < 173 then (if i < 172 then 10068483068768 else 10068487500548) else (if i < 174 then 10550788899072 else 930952434512))) else (if i < 179 then (if i < 177 then (if i < 176 then 10207007420674 else 11119007687445) else (if i < 178 then 878459388678 else 7147908395553)) else (if i < 181 then (if i < 180 then 9606909866771 else 2321569161473) else (if i < 182 then 6650776060418 else 7725710861089)))))) else (if i < 213 then (if i < 198 then (if i < 190 then (if i < 186 then (if i < 184 then 4434567111488 else (if i < 185 then 7939272241953 else 10431421416240)) else (if i < 188 then (if i < 187 then 3843258663172 else 861154492675) else (if i < 189 then 4089892848132 else 6222347059745))) else (if i < 194 then (if i < 192 then (if i < 191 then 10998741139714 else 11359127610177) else (if i < 193 then 2613626409761 else 3937815478804)) else (if i < 196 then (if i < 195 then 12647746143040 else 7732025102594) else (if i < 197 then 3765701546772 else 23784006450)))) else (if i < 205 then (if i < 201 then (if i < 199 then 13025567564577 else (if i < 200 then 9004413370886 else 9055956406788)) else (if i < 203 then (if i < 202 then 6737747346242 else 123752964929) else (if i < 204 then 2167023116544 else 15018444850000))) else (if i < 209 then (if i < 207 then (if i < 206 then 6600296296706 else 8196960313604) else (if i < 208 then 14312993743109 else 4742731133184)) else (if i < 211 then (if i < 210 then 11236725613349 else 4847012279120) else (if i < 212 then 11236730568962 else 5996857647649))))) else (if i < 228 then (if i < 220 then (if i < 216 then (if i < 214 then 6840828641538 else (if i < 215 then 4367248212739 else 7305069933089)) else (if i < 218 then (if i < 217 then 741963419904 else 7147902853952) else (if i < 219 then 9571341271589 else 4160770710018))) else (if i < 224 then (if i < 222 then (if i < 221 then 3894737793872 else 7545589669712) else (if i < 223 then 5207789615968 else 6257032565252)) else (if i < 226 then (if i < 225 then 13730339850005 else 10705224176148) else (if i < 227 then 6066777477637 else 9366591705876)))) else (if i < 236 then (if i < 232 then (if i < 230 then (if i < 229 then 7888795218784 else 12957044634117) else (if i < 231 then 6307173262082 else 4022261072387)) else (if i < 234 then (if i < 233 then 8986167780176 else 5449645326851) else (if i < 235 then 8541704397360 else 5910953484803))) else (if i < 240 then (if i < 238 then (if i < 237 then 7115960943425 else 5996855140609) else (if i < 239 then 5741310802496 else 5638621037334)) else (if i < 242 then (if i < 241 then 8043603403556 else 621776565011) else (if i < 243 then 14967290098179 else 52627771648)))))))) else (if i < 366 then (if i < 305 then (if i < 274 then (if i < 259 then (if i < 251 then (if i < 247 then (if i < 245 then 6050541518676 else (if i < 246 then 484333282050 else 172885369377)) else (if i < 249 then (if i < 248 then 9211636581184 else 8937156571651) else (if i < 250 then 5741316744981 else 3661601026308))) else (if i < 255 then (if i < 253 then (if i < 252 then 1686853706273 else 12559581020934) else (if i < 254 then 10809762657028 else 931009737219)) else (if i < 257 then (if i < 256 then 3799987340035 else 11668625537554) else (if i < 258 then 8593173422597 else 11702986371330)))) else (if i < 266 then (if i < 262 then (if i < 260 then 808542233347 else (if i < 261 then 12269917880578 else 7554176852800)) else (if i < 264 then (if i < 263 then 312729678085 else 11015674945794) else (if i < 265 then 6360046547747 else 10068499886337))) else (if i < 270 then (if i < 268 then (if i < 267 then 7714854359812 else 139615207939) else (if i < 269 then 7732027535876 else 11118751793952)) else (if i < 272 then (if i < 271 then 3403900260612 else 9999758332674) else (if i < 273 then 13231861871456 else 139606106643))))) else (if i < 289 then (if i < 281 then (if i < 277 then (if i < 275 then 2123868422675 else (if i < 276 then 3374926004769 else 808530211072)) else (if i < 279 then (if i < 278 then 8992726336289 else 7476667351299) else (if i < 280 then 13900676502352 else 4554826287938))) else (if i < 285 then (if i < 283 then (if i < 282 then 6324353688338 else 183686009347) else (if i < 284 then 1549637727025 else 1461378581040)) else (if i < 287 then (if i < 286 then 8318303273729 else 551981110096) else (if i < 288 then 6445684946704 else 3378333803013)))) else (if i < 297 then (if i < 293 then (if i < 291 then (if i < 290 then 1221935612676 else 3068830545700) else (if i < 292 then 7012695966213 else 7714847998209)) else (if i < 295 then (if i < 294 then 7751612846596 else 1824303284482) else (if i < 296 then 14019869664081 else 1669690126852))) else (if i < 301 then (if i < 299 then (if i < 298 then 10979033002756 else 493268702048) else (if i < 300 then 3008642110273 else 8781136613635)) else (if i < 303 then (if i < 302 then 682238439986 else 5191743537411) else (if i < 304 then 5123092886275 else 8865895133443)))))) else (if i < 335 then (if i < 320 then (if i < 312 then (if i < 308 then (if i < 306 then 3723000369697 else (if i < 307 then 278185136386 else 5757481308961)) else (if i < 310 then (if i < 309 then 8986158363489 else 12851616086802) else (if i < 311 then 13798857775954 else 2923883012610))) else (if i < 316 then (if i < 314 then (if i < 313 then 1496805880368 else 1077383553795) else (if i < 315 then 11049889923600 else 1128852763142)) else (if i < 318 then (if i < 317 then 1549490314017 else 345886298917) else (if i < 319 then 4109286069088 else 278190261040)))) else (if i < 327 then (if i < 323 then (if i < 321 then 4099555398177 else (if i < 322 then 4133914571283 else 8573833828129)) else (if i < 325 then (if i < 324 then 5573951455746 else 2733885563744) else (if i < 326 then 4332555027233 else 8609400365574))) else (if i < 331 then (if i < 329 then (if i < 328 then 52615183184 else 2563292230177) else (if i < 330 then 4573206008064 else 8883072690977)) else (if i < 333 then (if i < 332 then 776525755142 else 622106460949) else (if i < 334 then 1067374891856 else 11339790508822))))) else (if i < 350 then (if i < 342 then (if i < 338 then (if i < 336 then 1729946049360 else (if i < 337 then 7972534239762 else 7511028785667)) else (if i < 340 then (if i < 339 then 15275068135939 else 9932250546692) else (if i < 341 then 9485515162465 else 5990684103216))) else (if i < 346 then (if i < 344 then (if i < 343 then 9948222972675 else 9999776428288) else (if i < 345 then 3008650453761 else 2073471214082)) else (if i < 348 then (if i < 347 then 9314978771204 else 9864479048480) else (if i < 349 then 3368347763475 else 172891099681)))) else (if i < 358 then (if i < 354 then (if i < 352 then (if i < 351 then 172894860036 else 1153400568657) else (if i < 353 then 20427116803 else 2218489234177)) else (if i < 356 then (if i < 355 then 345749279248 else 3711930356528) else (if i < 357 then 7680475325204 else 12834446422864))) else (if i < 362 then (if i < 360 then (if i < 359 then 2338748179280 else 11616828857152) else (if i < 361 then 11359132500224 else 3379340468482)) else (if i < 364 then (if i < 363 then 13694520914179 else 9001195413762) else (if i < 365 then 6324356821824 else 12682368303364))))))) else (if i < 427 then (if i < 396 then (if i < 381 then (if i < 373 then (if i < 369 then (if i < 367 then 705467539715 else (if i < 368 then 705470038548 else 162151985412)) else (if i < 371 then (if i < 370 then 1101671887109 else 13384213660193) else (if i < 372 then 3843130126595 else 13522723453441))) else (if i < 377 then (if i < 375 then (if i < 374 then 6845198236225 else 11548111741473) else (if i < 376 then 9435172561426 else 4416318296880)) else (if i < 379 then (if i < 378 then 1755906413408 else 2020859250468) else (if i < 380 then 3087352242948 else 36520774465)))) else (if i < 388 then (if i < 384 then (if i < 382 then 2082388071184 else (if i < 383 then 12682235564803 else 13541099516736)) else (if i < 386 then (if i < 385 then 4332891083616 else 2510426272003) else (if i < 387 then 8937024737796 else 4742741734208))) else (if i < 392 then (if i < 390 then (if i < 389 then 5990742672192 else 1461363503620) else (if i < 391 then 4897353584900 else 20602769669)) else (if i < 394 then (if i < 393 then 10259621843462 else 1034154312544) else (if i < 395 then 9399611933441 else 9263190708480))))) else (if i < 411 then (if i < 403 then (if i < 399 then (if i < 397 then 1719082041604 else (if i < 398 then 13043015424786 else 3894802221907)) else (if i < 401 then (if i < 400 then 8507272610608 else 13043148788485) else (if i < 402 then 793697381122 else 3877626575697))) else (if i < 407 then (if i < 405 then (if i < 404 then 11271072187137 else 2011136183123) else (if i < 406 then 5226241893217 else 4416300378960)) else (if i < 409 then (if i < 408 then 2011139637780 else 2062679507204) else (if i < 410 then 6908476836689 else 4022249573216)))) else (if i < 419 then (if i < 415 then (if i < 413 then (if i < 412 then 2114219127044 else 10990085516112) else (if i < 414 then 4782670017360 else 5979672932611)) else (if i < 417 then (if i < 416 then 6461798282080 else 11685935444228) else (if i < 418 then 312862579491 else 4452945879872))) else (if i < 423 then (if i < 421 then (if i < 420 then 14261458920273 else 14030597595651) else (if i < 422 then 8494598357537 else 3147150861060)) else (if i < 425 then (if i < 424 then 1290653315328 else 10293100401472) else (if i < 426 then 5225905947168 else 3893596057857)))))) else (if i < 457 then (if i < 442 then (if i < 434 then (if i < 430 then (if i < 428 then 621785709330 else (if i < 429 then 4178197930849 else 12749687048995)) else (if i < 432 then (if i < 431 then 12440512074593 else 8580423803397) else (if i < 433 then 484274354706 else 4753607533345))) else (if i < 438 then (if i < 436 then (if i < 435 then 12851630540565 else 14486119580437) else (if i < 437 then 3336519670611 else 11253891003140)) else (if i < 440 then (if i < 439 then 8786518556928 else 3439532441411) else (if i < 441 then 243743732560 else 3059107246341)))) else (if i < 449 then (if i < 445 then (if i < 443 then 3059112161539 else (if i < 444 then 172877361412 else 2752004497925)) else (if i < 447 then (if i < 446 then 9744225972480 else 8318356046386) else (if i < 448 then 9538074477057 else 1204751421972))) else (if i < 453 then (if i < 451 then (if i < 450 then 1531232088865 else 36527214851) else (if i < 452 then 8351577293061 else 3368339349760)) else (if i < 455 then (if i < 454 then 3379078193939 else 5990753775873) else (if i < 456 then 6394208154387 else 11650300900116))))) else (if i < 472 then (if i < 464 then (if i < 460 then (if i < 458 then 12579288683313 else (if i < 459 then 3731257876739 else 11685868658948)) else (if i < 462 then (if i < 461 then 5191563546884 else 3591687463700) else (if i < 463 then 3711933969172 else 3711945241409))) else (if i < 468 then (if i < 466 then (if i < 465 then 4229738279428 else 1790128964450) else (if i < 467 then 4332955300097 else 3866557804804)) else (if i < 470 then (if i < 469 then 3832193884419 else 3866562126689) else (if i < 471 then 8283046682884 else 3883727254368)))) else (if i < 480 then (if i < 476 then (if i < 474 then (if i < 473 then 7972537676342 else 793635451138) else (if i < 475 then 4055531270976 else 1117787165473)) else (if i < 478 then (if i < 477 then 3937426088752 else 13333866959621) else (if i < 479 then 2082006414160 else 14451495420690))) else (if i < 484 then (if i < 482 then (if i < 481 then 4416305324292 else 6016314904837) else (if i < 483 then 4485038276867 else 638005336912)) else (if i < 486 then (if i < 485 then 1549557321989 else 4227321738081) else (if i < 487 then 6884107240212 else 348418)))))))))

def parents_6 (i : Nat) : Nat :=
  fld (parents_6_word (i / 2)) 22 (i % 2)

def parents_5_word (i : Nat) : Nat :=
  (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 982747767617 else 1858731389717) else (if i < 3 then 15602547602196 else 3301842920210)) else (if i < 6 then (if i < 5 then 3525245989682 else 775389025074) else (if i < 7 then 931073250113 else 12852776252163))) else (if i < 12 then (if i < 10 then (if i < 9 then 1685858333185 else 948252541745) else (if i < 11 then 4384427057953 else 5243087000336)) else (if i < 14 then (if i < 13 then 638885204801 else 3816219537921) else (if i < 15 then 6033691943761 else (if i < 16 then 1462575100693 else 810817073665))))) else (if i < 26 then (if i < 21 then (if i < 19 then (if i < 18 then 2374065570593 else 1051348112129) else (if i < 20 then 3748571960097 else 3592879457042)) else (if i < 23 then (if i < 22 then 14640474215186 else 16410066067984) else (if i < 24 then 12423209964289 else (if i < 25 then 2338616951632 else 3576712077829)))) else (if i < 30 then (if i < 28 then (if i < 27 then 14846905348611 else 8026359239505) else (if i < 29 then 8232519733761 else 380187439632)) else (if i < 32 then (if i < 31 then 3765888295713 else 13575460012865) else (if i < 33 then 4040578687745 else (if i < 34 then 20671869714 else 1250113))))))

def parents_5 (i : Nat) : Nat :=
  fld (parents_5_word (i / 2)) 22 (i % 2)

def parents_4_word (i : Nat) : Nat :=
  1209539672400403

def parents_4 (i : Nat) : Nat :=
  fld (parents_4_word (i / 3)) 17 (i % 3)

def parents : Nat → Nat → Nat
  | 8 => parents_8
  | 7 => parents_7
  | 6 => parents_6
  | 5 => parents_5
  | 4 => parents_4
  | _ => fun _ => 0

def displacements_9_word (i : Nat) : Nat :=
  0

def displacements_9 (i : Nat) : Nat :=
  fld (displacements_9_word (i / 64)) 1 (i % 64)

def displacements_8_word (i : Nat) : Nat :=
  (if i < 1 then 6053405596431532085 else 7)

def displacements_8 (i : Nat) : Nat :=
  fld (displacements_8_word (i / 16)) 4 (i % 16)

def displacements_7_word (i : Nat) : Nat :=
  (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 198756726336393224 else (if i < 2 then 72695516991606854 else 285890203635715)) else (if i < 5 then (if i < 4 then 217298824845328896 else 54073989373108736) else (if i < 6 then 61790622584834 else 56295133855109510))) else (if i < 11 then (if i < 9 then (if i < 8 then 72062268137034115 else 108394259917881539) else (if i < 10 then 144991157394886658 else 217668255469555712)) else (if i < 13 then (if i < 12 then 56576951473152192 else 18305701446156359) else (if i < 14 then 126954025621914177 else 54637620160631107)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 39407527599026176 else 200142043244679234) else (if i < 18 then 306592712580165889 else 36055322737615367)) else (if i < 21 then (if i < 20 then 181274769453498368 else 5638570589569798) else (if i < 22 then 238697240990319115 else 7749359026872323))) else (if i < 27 then (if i < 25 then (if i < 24 then 1790153310339265 else 92627738757755462) else (if i < 26 then 90076402505762260 else 253050403318927828)) else (if i < 29 then (if i < 28 then 59162659160854605 else 200160266841505796) else (if i < 30 then 90931032199827456 else 10)))))

def displacements_7 (i : Nat) : Nat :=
  fld (displacements_7_word (i / 10)) 6 (i % 10)

def displacements_6_word (i : Nat) : Nat :=
  (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 307934123053313 else 18301993817247808) else (if i < 3 then 54065603480129733 else 54074395380441235)) else (if i < 6 then (if i < 5 then 181028341715066948 else 325385078480580609) else (if i < 7 then 18309074086003201 else 162138382728958017))) else (if i < 12 then (if i < 10 then (if i < 9 then 4400193994752 else 845524711264392) else (if i < 11 then 109502565321801792 else 252206735427117312)) else (if i < 14 then (if i < 13 then 18023267717627972 else 1698126994079747) else (if i < 15 then 5067306572832768 else 141985616384)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 2201239560 else 24512170847178817) else (if i < 19 then 37718540366659919 else 1144041868443732)) else (if i < 22 then (if i < 21 then 275894106978004993 else 18014398895472645) else (if i < 23 then 17663155770497 else 36055257239785473))) else (if i < 28 then (if i < 26 then (if i < 25 then 20147456539132481 else 76381021936554114) else (if i < 27 then 92135089804984986 else 90072206679748673)) else (if i < 30 then (if i < 29 then 421382337125683200 else 55463903064499649) else (if i < 31 then 72902295255323531 else (if i < 32 then 9447007400280065 else 184624448))))))

def displacements_6 (i : Nat) : Nat :=
  fld (displacements_6_word (i / 10)) 6 (i % 10)

def displacements_5_word (i : Nat) : Nat :=
  (if i < 1 then 115975388300087425 else 13681327237939565)

def displacements_5 (i : Nat) : Nat :=
  fld (displacements_5_word (i / 12)) 5 (i % 12)

def displacements_4_word (i : Nat) : Nat :=
  2

def displacements_4 (i : Nat) : Nat :=
  fld (displacements_4_word (i / 32)) 2 (i % 32)

def displacements : Nat → Nat → Nat
  | 9 => displacements_9
  | 8 => displacements_8
  | 7 => displacements_7
  | 6 => displacements_6
  | 5 => displacements_5
  | 4 => displacements_4
  | _ => fun _ => 0

def slots_9_word (i : Nat) : Nat :=
  0

def slots_9 (i : Nat) : Nat :=
  fld (slots_9_word (i / 64)) 1 (i % 64)

def slots_8_word (i : Nat) : Nat :=
  (if i < 3 then (if i < 1 then 100706475466702883 else (if i < 2 then 259987564717510657 else 228293839391864858)) else (if i < 5 then (if i < 4 then 733913939852437648 else 2254637713338509) else (if i < 6 then 873166188006469661 else 3208597471265)))

def slots_8 (i : Nat) : Nat :=
  fld (slots_8_word (i / 10)) 6 (i % 10)

def slots_7_word (i : Nat) : Nat :=
  (if i < 98 then (if i < 49 then (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 305333783502128128 else (if i < 2 then 126691872264192 else 746889763120994)) else (if i < 4 then 18143349156652076 else (if i < 5 then 319072332294146048 else 543267794528813941))) else (if i < 9 then (if i < 7 then 877607092364718080 else (if i < 8 then 757900719476344832 else 51897875500916736)) else (if i < 10 then 850287314604130689 else (if i < 11 then 262987670618112 else 338900187873544)))) else (if i < 18 then (if i < 15 then (if i < 13 then 67507732644 else (if i < 14 then 772778334600031264 else 789449795589120)) else (if i < 16 then 917582643953 else (if i < 17 then 34038681352274233 else 197489234374656))) else (if i < 21 then (if i < 19 then 65596864480719872 else (if i < 20 then 816549578408731 else 697550552085175934)) else (if i < 22 then 973664682030372177 else (if i < 23 then 658232532252229828 else 569546648452087374))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 100159711286859 else (if i < 26 then 381531367765836 else 841681519829068)) else (if i < 28 then 195995767099102208 else (if i < 29 then 602356903280000000 else 171136952540848624))) else (if i < 33 then (if i < 31 then 576234305247772672 else (if i < 32 then 58547406807337984 else 624633069903672425)) else (if i < 34 then 959716272901297 else (if i < 35 then 73014925465 else 846003312849004544)))) else (if i < 42 then (if i < 39 then (if i < 37 then 966530303118071372 else (if i < 38 then 405802716809123100 else 650498656256)) else (if i < 40 then 473395958431259648 else (if i < 41 then 481594586633 else 506655244990546629))) else (if i < 45 then (if i < 43 then 696639572726223069 else (if i < 44 then 669134190053385522 else 955062265750487682)) else (if i < 47 then (if i < 46 then 218257750491670 else 871446831048950491) else (if i < 48 then 628252889787438367 else 333266487588180480)))))) else (if i < 73 then (if i < 61 then (if i < 55 then (if i < 52 then (if i < 50 then 649389159902871829 else (if i < 51 then 980494379594599444 else 682295789149487104)) else (if i < 53 then 359899119957324800 else (if i < 54 then 752280358166994689 else 231791389136581632))) else (if i < 58 then (if i < 56 then 802766739558076416 else (if i < 57 then 991062398456561991 else 401946773601174975)) else (if i < 59 then 911014331796221952 else (if i < 60 then 340106924962553713 else 404052038180204395)))) else (if i < 67 then (if i < 64 then (if i < 62 then 759690166272 else (if i < 63 then 404198952735129036 else 672163035733646893)) else (if i < 65 then 556377576151532372 else (if i < 66 then 53832089647947335 else 774181530363447296))) else (if i < 70 then (if i < 68 then 898541796249830031 else (if i < 69 then 14292152217977856 else 727229399701)) else (if i < 71 then 756605439794748805 else (if i < 72 then 351972866008990448 else 860237071162))))) else (if i < 85 then (if i < 79 then (if i < 76 then (if i < 74 then 802792286208 else (if i < 75 then 409828405995612995 else 282009342068808253)) else (if i < 77 then 604173269067628544 else (if i < 78 then 194612687430752256 else 328370634985580888))) else (if i < 82 then (if i < 80 then 534521374263993150 else (if i < 81 then 194962574832638455 else 74926536221201871)) else (if i < 83 then 710442841783680000 else (if i < 84 then 683868387847835648 else 802262462264713)))) else (if i < 91 then (if i < 88 then (if i < 86 then 644858193226236179 else (if i < 87 then 844424949911089384 else 223766933143594)) else (if i < 89 then 136615096159493120 else (if i < 90 then 224581156627889309 else 805019025363122176))) else (if i < 94 then (if i < 92 then 253327768950369313 else (if i < 93 then 29274360443841754 else 992304473047742)) else (if i < 96 then (if i < 95 then 314126298666500096 else 784752558622460164) else (if i < 97 then 418357140132987433 else 178596836982915309))))))) else (if i < 147 then (if i < 122 then (if i < 110 then (if i < 104 then (if i < 101 then (if i < 99 then 284333707316167391 else (if i < 100 then 2116755579207680 else 278198432896364555)) else (if i < 102 then 934262175310021116 else (if i < 103 then 250612981757378834 else 414181083590950999))) else (if i < 107 then (if i < 105 then 468854847828042752 else (if i < 106 then 105069931460035187 else 203788036003764362)) else (if i < 108 then 62875572434530619 else (if i < 109 then 763061208159232 else 720072961054363648)))) else (if i < 116 then (if i < 113 then (if i < 111 then 890230584963711329 else (if i < 112 then 491367785937259610 else 92324573158432768)) else (if i < 114 then 508583704412152449 else (if i < 115 then 34902897970905746 else 824343810539976))) else (if i < 119 then (if i < 117 then 104454243026987 else (if i < 118 then 772650296640 else 114841858990931968)) else (if i < 120 then 964557607525010764 else (if i < 121 then 557751062013935831 else 336117406076365824))))) else (if i < 134 then (if i < 128 then (if i < 125 then (if i < 123 then 193266802401611640 else (if i < 124 then 941252903496056992 else 151144393284327971)) else (if i < 126 then 797890299509604662 else (if i < 127 then 8775700737711425 else 676666322626936200))) else (if i < 131 then (if i < 129 then 124213828971555384 else (if i < 130 then 606026756518327169 else 840466082943245)) else (if i < 132 then 551691611772800581 else (if i < 133 then 170365575608926773 else 505875070257307068)))) else (if i < 140 then (if i < 137 then (if i < 135 then 867224600814027193 else (if i < 136 then 11249382567016 else 228064108557684453)) else (if i < 138 then 60983937841401856 else (if i < 139 then 287867403239664 else 618210607049342132))) else (if i < 143 then (if i < 141 then 388435467995318272 else (if i < 142 then 564958534183735296 else 659808132281124298)) else (if i < 145 then (if i < 144 then 165720390772823720 else 487083651619184) else (if i < 146 then 111905414298669398 else 774206938124530)))))) else (if i < 171 then (if i < 159 then (if i < 153 then (if i < 150 then (if i < 148 then 727782139587724000 else (if i < 149 then 616640266757375 else 913171894900084012)) else (if i < 151 then 699898352708241 else (if i < 152 then 430936387340841765 else 211986077591568384))) else (if i < 156 then (if i < 154 then 124975855641297640 else (if i < 155 then 290044333717628426 else 996013911592705048)) else (if i < 157 then 780853825949312309 else (if i < 158 then 750009738624793 else 375286807873454700)))) else (if i < 165 then (if i < 162 then (if i < 160 then 701474131875463168 else (if i < 161 then 672267426483889 else 820368715371772663)) else (if i < 163 then 255363775130206911 else (if i < 164 then 1007483717901353440 else 94600153917541))) else (if i < 168 then (if i < 166 then 135899637424652055 else (if i < 167 then 356940417295279104 else 685803885798352896)) else (if i < 169 then 276529442641893376 else (if i < 170 then 88463430438815744 else 674619892573405474))))) else (if i < 183 then (if i < 177 then (if i < 174 then (if i < 172 then 925489723425102848 else (if i < 173 then 830914131754861090 else 731834939887867665)) else (if i < 175 then 713618866190505035 else (if i < 176 then 928376289962057425 else 21940134327125477))) else (if i < 180 then (if i < 178 then 392564139391714056 else (if i < 179 then 16530383799184094 else 271808070502318819)) else (if i < 181 then 344344140883792260 else (if i < 182 then 9510482098546 else 953720474627627)))) else (if i < 189 then (if i < 186 then (if i < 184 then 10133099161842855 else (if i < 185 then 796046985328854 else 371627760814129694)) else (if i < 187 then 671736878524793694 else (if i < 188 then 159389979570416465 else 488641347036966912))) else (if i < 192 then (if i < 190 then 73733288735883314 else (if i < 191 then 300166884098889 else 19254208335183981)) else (if i < 194 then (if i < 193 then 594475531050458201 else 497647759223246202) else (if i < 195 then 924538660606857997 else 642597106812))))))))

def slots_7 (i : Nat) : Nat :=
  fld (slots_7_word (i / 6)) 10 (i % 6)

def slots_6_word (i : Nat) : Nat :=
  (if i < 106 then (if i < 53 then (if i < 26 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then 802256609163558113 else (if i < 2 then 38334979709053952 else 976155219232555234)) else (if i < 4 then 981785498596758255 else (if i < 5 then 895424873969614321 else 398227303237157124))) else (if i < 9 then (if i < 7 then 413976824474593280 else (if i < 8 then 365165418802839782 else 385058233571639303)) else (if i < 11 then (if i < 10 then 922864410706313402 else 649707442682130349) else (if i < 12 then 788399243951922979 else 154391920463053460)))) else (if i < 19 then (if i < 16 then (if i < 14 then 310554922519806166 else (if i < 15 then 478195199548526067 else 219153209370949865)) else (if i < 17 then 575684497427577988 else (if i < 18 then 837124559535116 else 557356737843720192))) else (if i < 22 then (if i < 20 then 527462160408226 else (if i < 21 then 389227116628553 else 969190842903507731)) else (if i < 24 then (if i < 23 then 116801121026526312 else 293860614131696861) else (if i < 25 then 972290435861276016 else 746866082210))))) else (if i < 39 then (if i < 32 then (if i < 29 then (if i < 27 then 610554382824448 else (if i < 28 then 267181325671661 else 451485985140638045)) else (if i < 30 then 445644800 else (if i < 31 then 565760538143896966 else 223493278410849))) else (if i < 35 then (if i < 33 then 703468639711396091 else (if i < 34 then 431037479911519 else 1046875921169802240)) else (if i < 37 then (if i < 36 then 157152097446395904 else 541654417867957710) else (if i < 38 then 456154464177506497 else 409827566091250688)))) else (if i < 46 then (if i < 42 then (if i < 40 then 462894544191598 else (if i < 41 then 103953138943263412 else 687447174284230)) else (if i < 44 then (if i < 43 then 302692938841475559 else 1022201666878706863) else (if i < 45 then 1011707929431802499 else 447429461453832384))) else (if i < 49 then (if i < 47 then 662794834080889898 else (if i < 48 then 496061173286555233 else 1062850356021365062)) else (if i < 51 then (if i < 50 then 1041891341430821668 else 1002273568389277) else (if i < 52 then 1044414039251223477 else 205230453132257280)))))) else (if i < 79 then (if i < 66 then (if i < 59 then (if i < 56 then (if i < 54 then 947123715116029155 else (if i < 55 then 465949599594375168 else 40706200620413)) else (if i < 57 then 801312837992448884 else (if i < 58 then 964271977530117 else 593458615202347941))) else (if i < 62 then (if i < 60 then 850482975744 else (if i < 61 then 211609809282493125 else 391404149715428428)) else (if i < 64 then (if i < 63 then 195011845390783961 else 189151184349578487) else (if i < 65 then 707808024262082560 else 499807032360)))) else (if i < 72 then (if i < 69 then (if i < 67 then 864249125739229333 else (if i < 68 then 586214161754040320 else 175122641162478592)) else (if i < 70 then 764486704016916645 else (if i < 71 then 43315938675909932 else 692965984729300))) else (if i < 75 then (if i < 73 then 395773061119112362 else (if i < 74 then 1023443247410237200 else 893605527531520)) else (if i < 77 then (if i < 76 then 234701416130230 else 932427642598064843) else (if i < 78 then 261430641778620745 else 1015568612422844585))))) else (if i < 92 then (if i < 85 then (if i < 82 then (if i < 80 then 645040440085163907 else (if i < 81 then 355149983577538767 else 397750416341298)) else (if i < 83 then 344148055240862 else (if i < 84 then 1089883702906847771 else 716256083440231424))) else (if i < 88 then (if i < 86 then 472332603916026279 else (if i < 87 then 939440449218853 else 88050087494392)) else (if i < 90 then (if i < 89 then 242068553092702957 else 24003438346733380) else (if i < 91 then 467249417272951274 else 464491985806759877)))) else (if i < 99 then (if i < 95 then (if i < 93 then 604608849217848017 else (if i < 94 then 1067691047838578250 else 283812484809228288)) else (if i < 97 then (if i < 96 then 655600082649359360 else 1088762802122129924) else (if i < 98 then 776330505077809916 else 5629499534612311))) else (if i < 102 then (if i < 100 then 820781032797110474 else (if i < 101 then 1008748043381431776 else 300660128508127)) else (if i < 104 then (if i < 103 then 762234560501689573 else 172181769482012545) else (if i < 105 then 1017482973618255872 else 1052987799334962365))))))) else (if i < 159 then (if i < 132 then (if i < 119 then (if i < 112 then (if i < 109 then (if i < 107 then 800437057955209592 else (if i < 108 then 1003981883201958232 else 618533901532538)) else (if i < 110 then 180271560671628524 else (if i < 111 then 602356707930057807 else 1025307660882841147))) else (if i < 115 then (if i < 113 then 121814311859689472 else (if i < 114 then 223531574385016832 else 291258431798164302)) else (if i < 117 then (if i < 116 then 409377553928114625 else 347675711429935104) else (if i < 118 then 264037213961851818 else 603482350732204084)))) else (if i < 125 then (if i < 122 then (if i < 120 then 101955989063926993 else (if i < 121 then 157939348577670659 else 844429729803950614)) else (if i < 123 then 183296 else (if i < 124 then 576650623039046086 else 95880713005136699))) else (if i < 128 then (if i < 126 then 461331765932614519 else (if i < 127 then 334915640204615806 else 382750548724678656)) else (if i < 130 then (if i < 129 then 677792058054803640 else 600823469117752) else (if i < 131 then 656400428333971793 else 70583585923651))))) else (if i < 145 then (if i < 138 then (if i < 135 then (if i < 133 then 94576525369242304 else (if i < 134 then 598603491449924769 else 1005202338351475406)) else (if i < 136 then 355262457185184 else (if i < 137 then 198859160024568 else 556837602085739))) else (if i < 141 then (if i < 139 then 416771034196214148 else (if i < 140 then 977178644017747 else 645140647118466381)) else (if i < 143 then (if i < 142 then 350154871904410624 else 786384195294155919) else (if i < 144 then 159355921401643028 else 49947514715642572)))) else (if i < 152 then (if i < 148 then (if i < 146 then 260821339501 else (if i < 147 then 271897285891361685 else 340495218997083175)) else (if i < 150 then (if i < 149 then 868964689634155886 else 110861053747353600) else (if i < 151 then 881579627616665600 else 912126324924526592))) else (if i < 155 then (if i < 153 then 21759192465408 else (if i < 154 then 519364213555069807 else 297831058739840)) else (if i < 157 then (if i < 156 then 872322302866386944 else 173268842732952052) else (if i < 158 then 545552381560092477 else 209214270817174158)))))) else (if i < 185 then (if i < 172 then (if i < 165 then (if i < 162 then (if i < 160 then 708518695869929129 else (if i < 161 then 401946267263560437 else 431637608760068835)) else (if i < 163 then 490129500177894400 else (if i < 164 then 482170353848831257 else 994666107992720))) else (if i < 168 then (if i < 166 then 425511762523441 else (if i < 167 then 856519855661998 else 1065589495336696443)) else (if i < 170 then (if i < 169 then 865280 else 916066643636644864) else (if i < 171 then 179018490614644736 else 838796132086710824)))) else (if i < 178 then (if i < 175 then (if i < 173 then 384863339064577 else (if i < 174 then 926916966355042894 else 327569361545986048)) else (if i < 176 then 780984209142448284 else (if i < 177 then 702522884124719 else 662498705531))) else (if i < 181 then (if i < 179 then 885266118918054 else (if i < 180 then 489638481140328 else 794570032158720)) else (if i < 183 then (if i < 182 then 925964712664584343 else 323328986380890403) else (if i < 184 then 27979381847622052 else 577587258457063424))))) else (if i < 198 then (if i < 191 then (if i < 188 then (if i < 186 then 507724352446952162 else (if i < 187 then 149070552090117 else 479377492825)) else (if i < 189 then 472480762902313 else (if i < 190 then 127943124656981387 else 235978910968))) else (if i < 194 then (if i < 192 then 269090077887719544 else (if i < 193 then 454703519627712955 else 59815260662305)) else (if i < 196 then (if i < 195 then 367236884478616 else 1051322095587197) else (if i < 197 then 56439589541676078 else 445857295118029578)))) else (if i < 205 then (if i < 201 then (if i < 199 then 967367483385280874 else (if i < 200 then 894576954703785984 else 793759960376804165)) else (if i < 203 then (if i < 202 then 760654030420192 else 690160140938) else (if i < 204 then 731748173050781496 else 60395137552875520))) else (if i < 208 then (if i < 206 then 873699272603126330 else (if i < 207 then 935623415096673009 else 954556549439)) else (if i < 210 then (if i < 209 then 751804860580495465 else 930616747151860643) else (if i < 211 then 961978452733952 else 582656))))))))

def slots_6 (i : Nat) : Nat :=
  fld (slots_6_word (i / 6)) 10 (i % 6)

def slots_5_word (i : Nat) : Nat :=
  (if i < 5 then (if i < 2 then (if i < 1 then 2882502432209011840 else 432347144781946297) else (if i < 3 then 4772392364638276012 else (if i < 4 then 589481984 else 1534141203388927535))) else (if i < 7 then (if i < 6 then 307432943385575579 else 884981623139991552) else (if i < 8 then 4924397617973040055 else (if i < 9 then 4547101598765531201 else 3832788625331077120))))

def slots_5 (i : Nat) : Nat :=
  fld (slots_5_word (i / 9)) 7 (i % 9)

def slots_4_word (i : Nat) : Nat :=
  96

def slots_4 (i : Nat) : Nat :=
  fld (slots_4_word (i / 32)) 2 (i % 32)

def slots : Nat → Nat → Nat
  | 9 => slots_9
  | 8 => slots_8
  | 7 => slots_7
  | 6 => slots_6
  | 5 => slots_5
  | 4 => slots_4
  | _ => fun _ => 0

def lookup (s hash : Nat) : Nat :=
  let (b, m) : Nat × Nat := match s with
    | 9 => (1, 2)
    | 8 => (17, 67)
    | 7 => (301, 1174)
    | 6 => (325, 1268)
    | 5 => (23, 90)
    | 4 => (1, 4)
    | _ => (1, 1)
  let q := hash / b
  slots s ((q + displacements s (hash % b) * (1 + q / m % 13)) % m)

def scoreChoice_9_word (i : Nat) : Nat :=
  0

def scoreChoice_9 (i : Nat) : Nat :=
  fld (scoreChoice_9_word (i / 64)) 1 (i % 64)

def scoreChoice_8_word (i : Nat) : Nat :=
  (if i < 2 then (if i < 1 then 216178314169059361 else 49575914156401927) else (if i < 3 then 648530014207705549 else (if i < 4 then 965751734386299530 else 30619)))

def scoreChoice_8 (i : Nat) : Nat :=
  fld (scoreChoice_8_word (i / 12)) 5 (i % 12)

def scoreChoice_7_word (i : Nat) : Nat :=
  (if i < 50 then (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 2325133983673225118 else (if i < 2 then 2686539195191152803 else 2616170313834582816)) else (if i < 4 then 2971409292013868064 else (if i < 5 then 2972534095366067490 else 2324615015874712100))) else (if i < 9 then (if i < 7 then 3333936176569569325 else (if i < 8 then 2306002962454941856 else 3693735693754455600)) else (if i < 10 then 3693133114200659105 else (if i < 11 then 2396620141242404660 else 2552561332828864801)))) else (if i < 18 then (if i < 15 then (if i < 13 then 2398308653410619558 else (if i < 14 then 2979277398822375457 else 2324566639012024481)) else (if i < 16 then 2180526833131871268 else (if i < 17 then 3984706158172115105 else 2324567536083423265))) else (if i < 21 then (if i < 19 then 2470406173202354340 else (if i < 20 then 18737782779072572 else 2398299877716545825)) else (if i < 23 then (if i < 22 then 2629135931372294180 else 35625943584739489) else (if i < 24 then 2181010042521145632 else 2989414929327493441))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then 2468677428181469952 else (if i < 27 then 4920747844958638368 else 2307678137139876019)) else (if i < 29 then 2612800312843015330 else (if i < 30 then 2397908459361685537 else 5064343041451114665))) else (if i < 34 then (if i < 32 then 5206729664871605158 else (if i < 33 then 2468681794596704288 else 2613359962046896550)) else (if i < 35 then 2810392553456812065 else (if i < 36 then 2406752833724649633 else 2180454721505464353)))) else (if i < 43 then (if i < 40 then (if i < 38 then 2473941892540338507 else (if i < 39 then 2396483526651831713 else 2468681825251449984)) else (if i < 41 then 2615611761661333665 else (if i < 42 then 2396056781383536806 else 3695354278559900196))) else (if i < 46 then (if i < 44 then 2421957072171606175 else (if i < 45 then 2324645964055564416 else 2325129585706373025)) else (if i < 48 then (if i < 47 then 2325125806659113254 else 24349347314667812) else (if i < 49 then 2420268402963649696 else 742331472637563044)))))) else (if i < 75 then (if i < 62 then (if i < 56 then (if i < 53 then (if i < 51 then 2396703395691450433 else (if i < 52 then 2398313079649226916 else 2468681799122309278)) else (if i < 54 then 2416321980592050336 else (if i < 55 then 5980923353666949280 else 2396624224420397508))) else (if i < 59 then (if i < 57 then 2785618251169730615 else (if i < 58 then 2327451720162627780 else 2324566670102269217)) else (if i < 60 then 2618989453127454764 else (if i < 61 then 32234563116208164 else 2398519822462046753)))) else (if i < 68 then (if i < 65 then (if i < 63 then 18727991287795872 else (if i < 64 then 2614507853129994294 else 2617247800717028132)) else (if i < 66 then 2379735737886649395 else (if i < 67 then 3694474836599902513 else 2322873354556087425))) else (if i < 71 then (if i < 69 then 2396056884196507680 else (if i < 70 then 234367511623553186 else 2399434581501038625)) else (if i < 73 then (if i < 72 then 2828965671974015233 else 2396624265211826337) else (if i < 74 then 2396623096942972961 else 2612493546685534497))))) else (if i < 88 then (if i < 81 then (if i < 78 then (if i < 76 then 2399438945456246949 else (if i < 77 then 2396057053847720115 else 2324020297917304615)) else (if i < 79 then 5494573044603621537 else (if i < 80 then 2178776628665585795 else 4849489501451999521))) else (if i < 84 then (if i < 82 then 19281147986415777 else (if i < 83 then 3693098010092253088 else 2612946650970194050)) else (if i < 86 then (if i < 85 then 18155145192312610 else 2432090111471521828) else (if i < 87 then 2612875123596268324 else 2756353615045513504)))) else (if i < 94 then (if i < 91 then (if i < 89 then 4200879552356733098 else (if i < 90 then 2649463525663731872 else 2323880541829005353)) else (if i < 92 then 2396703391658692776 else (if i < 93 then 2396624266019278886 else 2397268647348900130))) else (if i < 97 then (if i < 95 then 2407056379197542561 else (if i < 96 then 2413512728651518113 else 2396061245735735462)) else (if i < 99 then (if i < 98 then 6864197436052099616 else 7018447750456082468) else (if i < 100 then 2409607263349706913 else 528324)))))))

def scoreChoice_7 (i : Nat) : Nat :=
  fld (scoreChoice_7_word (i / 9)) 7 (i % 9)

def scoreChoice_6_word (i : Nat) : Nat :=
  (if i < 54 then (if i < 27 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then 2377901737194831914 else (if i < 2 then 2396624496067876001 else 2396702252156327073)) else (if i < 4 then 5404465797018442017 else (if i < 5 then 1142730985472 else 2396624229979672753))) else (if i < 9 then (if i < 7 then 2468117740460707998 else (if i < 8 then 7440510642740024481 else 2378082342985552000)) else (if i < 11 then (if i < 10 then 18723631629090816 else 2324421500476080161) else (if i < 12 then 2401140989461790824 else 18722483998331044)))) else (if i < 20 then (if i < 16 then (if i < 14 then 2396624194883834017 else (if i < 15 then 2396477960841875489 else 2396940924224536609)) else (if i < 18 then (if i < 17 then 18758802310975649 else 2378046881516228769) else (if i < 19 then 2377901745981905057 else 2397187180003501696))) else (if i < 23 then (if i < 21 then 19273657489068193 else (if i < 22 then 2396624507005341985 else 60235645085286441)) else (if i < 25 then (if i < 24 then 2396624221259707298 else 2396816621698748544) else (if i < 26 then 7872437284516135337 else 2400982685283018017))))) else (if i < 40 then (if i < 33 then (if i < 30 then (if i < 28 then 18726893121065198 else (if i < 29 then 2396479060152177833 else 463212292641056)) else (if i < 31 then 28855592017727649 else (if i < 32 then 2397495077617275008 else 23227238235246761))) else (if i < 36 then (if i < 34 then 18728290863436958 else (if i < 35 then 2378045747714561185 else 2396624126969680033)) else (if i < 38 then (if i < 37 then 2396623096108306593 else 2973085001144057889) else (if i < 39 then 2396061245737816361 else 145135697024160)))) else (if i < 47 then (if i < 43 then (if i < 41 then 2396623096177016865 else (if i < 42 then 18723626528821417 else 2377901746052665472)) else (if i < 45 then (if i < 44 then 2756947384878502057 else 2468892930319470720) else (if i < 46 then 2378046881585434914 else 180328566640768))) else (if i < 50 then (if i < 48 then 8070631994687488000 else (if i < 49 then 2396479094515160226 else 2973080609805793056)) else (if i < 52 then (if i < 51 then 2396949961710784673 else 7728886188855541793) else (if i < 53 then 5548585692110018849 else 2396628902242619554)))))) else (if i < 81 then (if i < 67 then (if i < 60 then (if i < 57 then (if i < 55 then 2377900614327205921 else (if i < 56 then 2377901746051240097 else 2396623096194289833)) else (if i < 58 then 2378046881516771745 else (if i < 59 then 2396628905120780449 else 2972526705323307938))) else (if i < 63 then (if i < 61 then 2396623096195072000 else (if i < 62 then 2324566636011503649 else 18578482404102305)) else (if i < 65 then (if i < 64 then 2396479096678273262 else 2401127838803057057) else (if i < 66 then 2401132508239892641 else 1143074345121)))) else (if i < 74 then (if i < 70 then (if i < 68 then 7421932213625176097 else (if i < 69 then 18723626995945600 else 2436029595064504481)) else (if i < 72 then (if i < 71 then 2378045738855694368 else 2437155483895726113) else (if i < 73 then 193522974064673 else 2469247514109284513))) else (if i < 77 then (if i < 75 then 2377901746053218337 else (if i < 76 then 2617300877809549345 else 18723626814034080)) else (if i < 79 then (if i < 78 then 57983854130656160 else 2972940121698996385) else (if i < 80 then 2396659414590837922 else 2324004304530182305))))) else (if i < 95 then (if i < 88 then (if i < 84 then (if i < 82 then 2324421525994229921 else (if i < 83 then 2324553407511138465 else 2180451482226769921)) else (if i < 86 then (if i < 85 then 2977588581641490563 else 2973084982710374561) else (if i < 87 then 2396624230048862368 else 2396479360550326442))) else (if i < 91 then (if i < 89 then 2973084950137950369 else (if i < 90 then 59110879069224992 else 2305843019215540514)) else (if i < 93 then (if i < 92 then 3621603491564779955 else 2973084973493932160) else (if i < 94 then 2401122299100549120 else 2395916143686209697)))) else (if i < 102 then (if i < 98 then (if i < 96 then 4851081654420952226 else (if i < 97 then 2436065926460739584 else 2977584171584589609)) else (if i < 100 then (if i < 99 then 2396623087249391616 else 1164006015008) else (if i < 101 then 18160677112271009 else 2378359134046130337))) else (if i < 105 then (if i < 103 then 2973646798433816704 else (if i < 104 then 18728024841670818 else 2396659379992154273)) else (if i < 107 then (if i < 106 then 2468535554610827392 else 2396479085672415265) else (if i < 108 then 18498194969198592 else 545955)))))))

def scoreChoice_6 (i : Nat) : Nat :=
  fld (scoreChoice_6_word (i / 9)) 7 (i % 9)

def scoreChoice_5_word (i : Nat) : Nat :=
  (if i < 4 then (if i < 2 then (if i < 1 then 8928247808 else 8859172905) else (if i < 3 then 18014398576590954 else 529536)) else (if i < 6 then (if i < 5 then 86659200 else 149533581901824) else (if i < 7 then 85988480 else 86523904)))

def scoreChoice_5 (i : Nat) : Nat :=
  fld (scoreChoice_5_word (i / 9)) 7 (i % 9)

def scoreChoice_4_word (i : Nat) : Nat :=
  0

def scoreChoice_4 (i : Nat) : Nat :=
  fld (scoreChoice_4_word (i / 64)) 1 (i % 64)

def scoreChoice : Nat → Nat → Nat
  | 9 => scoreChoice_9
  | 8 => scoreChoice_8
  | 7 => scoreChoice_7
  | 6 => scoreChoice_6
  | 5 => scoreChoice_5
  | 4 => scoreChoice_4
  | _ => fun _ => 0

def scoreBank : Nat → List Nat
  | 1 => [11327218315820135, 30446584131127422, 20334441176139935]
  | 2 => [11327218315820135, 20334441176139935, 27065644935662757]
  | 3 => [20334441176139935, 7928607471208572]
  | 4 => [30446584131127422, 20334441176139935, 7928607471208572, 7911052854533282]
  | 5 => [30446584131127422, 20334441176139935, 7928607471208572, 7911074347223202]
  | 6 => [11327218315820135, 7928607471208572, 7956132831329442]
  | 7 => [30446584131127422, 7928607471208572, 2320042670852255]
  | 8 => [30446584131127422, 7901136859295844, 7928607471208572, 7911052854533282, 2271664159178911]
  | 9 => [30446584131127422, 7928607471208572, 2320042670852255, 7956132831329442]
  | 10 => [11327218315820135, 20334441176139935, 7901136859295844]
  | 11 => [30446584131127422, 7901136859295844, 7928607471208572, 7956132831329442]
  | 12 => [11327218315820135, 30446584131127422, 7928607471208572, 2271664159178911, 7911074347223202]
  | 13 => [11327218315820135, 20313537589115005, 7956132831329442]
  | 14 => [30446584131127422, 20334441176139935, 27065644935662757, 2320042670852255]
  | 15 => [11327218315820135, 7901136859295844, 2320042670852255, 7956132831329442]
  | 16 => [20334441176139935, 2320042670852255, 2271664159178911, 7956132831329442]
  | 17 => [20334441176139935, 2320042670852255, 20313537589115005]
  | 18 => [11327218315820135, 30446584131127422, 7928607471208572, 7911052854533282, 20313537589115005]
  | 19 => [30446584131127422, 7901136859295844, 7928607471208572, 2271664159178911, 7911074347223202]
  | 20 => [30446584131127422, 7901136859295844, 7928607471208572, 7911052854533282, 20313537589115005]
  | 21 => [20334441176139935, 27065644935662757, 7911052854533282, 2320042670852255, 2271664159178911]
  | 22 => [11327218315820135, 30446584131127422, 2271664159178911]
  | 23 => [11327218315820135, 7928607471208572, 2320042670852255]
  | 24 => [11327218315820135, 30446584131127422, 7928607471208572, 7911052854533282, 2271664159178911]
  | 25 => [30446584131127422, 20334441176139935, 27065644935662757, 7956132831329442]
  | 26 => [11327218315820135, 30446584131127422, 7928607471208572, 7911052854533282]
  | 27 => [11327218315820135, 27065644935662757, 7928607471208572, 2271664159178911]
  | 28 => [20334441176139935, 7911074347223202, 7956132831329442]
  | 29 => [30446584131127422, 7928607471208572, 7911052854533282, 2320042670852255]
  | 30 => [11327218315820135, 27065644935662757]
  | 31 => [11327218315820135, 20334441176139935, 7911052854533282]
  | 32 => [11327218315820135, 30446584131127422]
  | 33 => [11327218315820135]
  | 34 => [30446584131127422]
  | 35 => [11327218315820135, 7911052854533282]
  | 36 => [11327218315820135, 20334441176139935]
  | 37 => [20334441176139935, 27065644935662757]
  | 38 => [30446584131127422, 20334441176139935]
  | 39 => [20334441176139935, 7901136859295844]
  | 40 => [27065644935662757, 20313537589115005]
  | 41 => [20334441176139935]
  | 42 => [11327218315820135, 7911074347223202]
  | 43 => [11327218315820135, 20334441176139935, 7928607471208572]
  | 44 => [11327218315820135, 7956132831329442]
  | 45 => [27065644935662757, 2271664159178911]
  | 46 => [30446584131127422, 27065644935662757, 7901136859295844]
  | 47 => [11327218315820135, 7901136859295844, 7911052854533282]
  | 48 => [7901136859295844, 7928607471208572, 20313537589115005]
  | 49 => [11327218315820135, 7928607471208572]
  | 50 => [20334441176139935, 7911074347223202]
  | 51 => [30446584131127422, 7901136859295844]
  | 52 => [20334441176139935, 27065644935662757, 7901136859295844]
  | 53 => [11327218315820135, 7928607471208572, 20313537589115005]
  | 54 => [30446584131127422, 2271664159178911]
  | 55 => [11327218315820135, 20334441176139935, 7901136859295844, 2320042670852255]
  | 56 => [20334441176139935, 2320042670852255, 2271664159178911]
  | 57 => [20334441176139935, 20313537589115005]
  | 58 => [2320042670852255, 7911074347223202]
  | 59 => [11327218315820135, 20313537589115005]
  | 60 => [30446584131127422, 20334441176139935, 27065644935662757]
  | 61 => [2271664159178911, 7911074347223202]
  | 62 => [30446584131127422, 7928607471208572, 2320042670852255, 7911074347223202]
  | 63 => [7928607471208572, 7956132831329442]
  | 64 => [11327218315820135, 20334441176139935, 2320042670852255, 7911074347223202]
  | 65 => [30446584131127422, 20334441176139935, 7901136859295844]
  | 66 => [27065644935662757, 7901136859295844]
  | 67 => [30446584131127422, 7928607471208572, 7911074347223202]
  | 68 => [20334441176139935, 7911052854533282]
  | 69 => [30446584131127422, 20313537589115005]
  | 70 => [20334441176139935, 7911074347223202, 20313537589115005]
  | 71 => [7901136859295844, 7911052854533282, 2320042670852255]
  | 72 => [11327218315820135, 7901136859295844, 2271664159178911]
  | 73 => [7901136859295844, 7911052854533282]
  | 74 => [7911052854533282, 2320042670852255]
  | 75 => [11327218315820135, 2271664159178911]
  | 76 => [30446584131127422, 7928607471208572, 7911052854533282]
  | 77 => [11327218315820135, 7901136859295844]
  | 78 => [7911052854533282, 2271664159178911]
  | 79 => [11327218315820135, 20334441176139935, 7901136859295844, 7911052854533282]
  | 80 => [20334441176139935, 7901136859295844, 7928607471208572]
  | 81 => [20334441176139935, 2320042670852255]
  | 82 => [11327218315820135, 30446584131127422, 2320042670852255, 7956132831329442]
  | 83 => [7911074347223202, 7956132831329442]
  | 84 => [11327218315820135, 2320042670852255]
  | 85 => [30446584131127422, 20334441176139935, 7911052854533282, 7911074347223202]
  | 86 => [11327218315820135, 7928607471208572, 7911074347223202]
  | 87 => [11327218315820135, 27065644935662757, 7928607471208572, 2320042670852255]
  | 88 => [30446584131127422, 20334441176139935, 7901136859295844, 7928607471208572]
  | 89 => [30446584131127422, 2320042670852255]
  | 90 => [11327218315820135, 20334441176139935, 7901136859295844, 7911052854533282, 7911074347223202]
  | 91 => [20334441176139935, 7901136859295844, 7911052854533282]
  | 92 => [27065644935662757, 2320042670852255]
  | 93 => [20313537589115005, 7956132831329442]
  | 94 => [20334441176139935, 2320042670852255, 2271664159178911, 7911074347223202]
  | 95 => [11327218315820135, 30446584131127422, 20334441176139935, 7901136859295844]
  | 96 => [11327218315820135, 30446584131127422, 20334441176139935, 7911052854533282]
  | 97 => [7901136859295844, 7956132831329442]
  | 98 => [11327218315820135, 7901136859295844, 2320042670852255]
  | 99 => [27065644935662757, 7911074347223202]
  | 100 => [11327218315820135, 30446584131127422, 20334441176139935, 27065644935662757, 7928607471208572]
  | 101 => [30446584131127422, 20334441176139935, 20313537589115005]
  | 102 => [20334441176139935, 27065644935662757, 7928607471208572]
  | 103 => [7901136859295844]
  | 104 => [7911052854533282]
  | 105 => [7956132831329442]
  | 106 => [30446584131127422, 7901136859295844, 7928607471208572]
  | 107 => [2320042670852255]
  | 108 => [2271664159178911]
  | 109 => [11327218315820135, 2271664159178911, 7911074347223202]
  | 110 => [27065644935662757]
  | 111 => [11327218315820135, 20334441176139935, 7911074347223202]
  | 112 => [7901136859295844, 7928607471208572]
  | 113 => [30446584131127422, 27065644935662757]
  | 114 => [30446584131127422, 27065644935662757, 7911074347223202]
  | 115 => [11327218315820135, 30446584131127422, 27065644935662757]
  | _ => []

def localScores (s i : Nat) : List Nat := scoreBank (scoreChoice s i)

def checks (s i : Nat) : Bool := bar 83 (Sgen 83 9 roots parents) count (idxGen lookup) id (localScores s i) s i
lemma entire0 : span (checks 0) 0 0 = true := rfl

lemma entire1 : span (checks 1) 0 0 = true := rfl

lemma entire2 : span (checks 2) 0 0 = true := rfl

lemma entire3 : span (checks 3) 0 0 = true := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block4_0 : span (checks 4) 3 0 = true := by decide +kernel

lemma entire4 : span (checks 4) 3 0 = true := block4_0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_0 : span (checks 5) 16 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_16 : span (checks 5) 16 16 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_32 : span (checks 5) 16 32 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_48 : span (checks 5) 16 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_64 : span (checks 5) 5 64 = true := by decide +kernel

lemma entire5 : span (checks 5) 69 0 = true := (@span_join (checks 5) 32 0 37 (@span_join (checks 5) 16 0 16 block5_0 block5_16) (@span_join (checks 5) 16 32 21 block5_32 (@span_join (checks 5) 16 48 5 block5_48 block5_64)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_0 : span (checks 6) 16 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_16 : span (checks 6) 16 16 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_32 : span (checks 6) 16 32 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_48 : span (checks 6) 16 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_64 : span (checks 6) 16 64 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_80 : span (checks 6) 16 80 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_96 : span (checks 6) 16 96 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_112 : span (checks 6) 16 112 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_128 : span (checks 6) 16 128 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_144 : span (checks 6) 16 144 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_160 : span (checks 6) 16 160 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_176 : span (checks 6) 16 176 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_192 : span (checks 6) 16 192 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_208 : span (checks 6) 16 208 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_224 : span (checks 6) 16 224 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_240 : span (checks 6) 16 240 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_256 : span (checks 6) 16 256 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_272 : span (checks 6) 16 272 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_288 : span (checks 6) 16 288 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_304 : span (checks 6) 16 304 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_320 : span (checks 6) 16 320 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_336 : span (checks 6) 16 336 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_352 : span (checks 6) 16 352 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_368 : span (checks 6) 16 368 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_384 : span (checks 6) 16 384 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_400 : span (checks 6) 16 400 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_416 : span (checks 6) 16 416 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_432 : span (checks 6) 16 432 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_448 : span (checks 6) 16 448 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_464 : span (checks 6) 16 464 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_480 : span (checks 6) 16 480 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_496 : span (checks 6) 16 496 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_512 : span (checks 6) 16 512 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_528 : span (checks 6) 16 528 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_544 : span (checks 6) 16 544 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_560 : span (checks 6) 16 560 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_576 : span (checks 6) 16 576 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_592 : span (checks 6) 16 592 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_608 : span (checks 6) 16 608 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_624 : span (checks 6) 16 624 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_640 : span (checks 6) 16 640 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_656 : span (checks 6) 16 656 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_672 : span (checks 6) 16 672 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_688 : span (checks 6) 16 688 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_704 : span (checks 6) 16 704 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_720 : span (checks 6) 16 720 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_736 : span (checks 6) 16 736 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_752 : span (checks 6) 16 752 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_768 : span (checks 6) 16 768 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_784 : span (checks 6) 16 784 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_800 : span (checks 6) 16 800 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_816 : span (checks 6) 16 816 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_832 : span (checks 6) 16 832 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_848 : span (checks 6) 16 848 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_864 : span (checks 6) 16 864 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_880 : span (checks 6) 16 880 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_896 : span (checks 6) 16 896 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_912 : span (checks 6) 16 912 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_928 : span (checks 6) 16 928 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_944 : span (checks 6) 16 944 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_960 : span (checks 6) 15 960 = true := by decide +kernel

lemma entire6 : span (checks 6) 975 0 = true := (@span_join (checks 6) 480 0 495 (@span_join (checks 6) 240 0 240 (@span_join (checks 6) 112 0 128 (@span_join (checks 6) 48 0 64 (@span_join (checks 6) 16 0 32 block6_0 (@span_join (checks 6) 16 16 16 block6_16 block6_32)) (@span_join (checks 6) 32 48 32 (@span_join (checks 6) 16 48 16 block6_48 block6_64) (@span_join (checks 6) 16 80 16 block6_80 block6_96))) (@span_join (checks 6) 64 112 64 (@span_join (checks 6) 32 112 32 (@span_join (checks 6) 16 112 16 block6_112 block6_128) (@span_join (checks 6) 16 144 16 block6_144 block6_160)) (@span_join (checks 6) 32 176 32 (@span_join (checks 6) 16 176 16 block6_176 block6_192) (@span_join (checks 6) 16 208 16 block6_208 block6_224)))) (@span_join (checks 6) 112 240 128 (@span_join (checks 6) 48 240 64 (@span_join (checks 6) 16 240 32 block6_240 (@span_join (checks 6) 16 256 16 block6_256 block6_272)) (@span_join (checks 6) 32 288 32 (@span_join (checks 6) 16 288 16 block6_288 block6_304) (@span_join (checks 6) 16 320 16 block6_320 block6_336))) (@span_join (checks 6) 64 352 64 (@span_join (checks 6) 32 352 32 (@span_join (checks 6) 16 352 16 block6_352 block6_368) (@span_join (checks 6) 16 384 16 block6_384 block6_400)) (@span_join (checks 6) 32 416 32 (@span_join (checks 6) 16 416 16 block6_416 block6_432) (@span_join (checks 6) 16 448 16 block6_448 block6_464))))) (@span_join (checks 6) 240 480 255 (@span_join (checks 6) 112 480 128 (@span_join (checks 6) 48 480 64 (@span_join (checks 6) 16 480 32 block6_480 (@span_join (checks 6) 16 496 16 block6_496 block6_512)) (@span_join (checks 6) 32 528 32 (@span_join (checks 6) 16 528 16 block6_528 block6_544) (@span_join (checks 6) 16 560 16 block6_560 block6_576))) (@span_join (checks 6) 64 592 64 (@span_join (checks 6) 32 592 32 (@span_join (checks 6) 16 592 16 block6_592 block6_608) (@span_join (checks 6) 16 624 16 block6_624 block6_640)) (@span_join (checks 6) 32 656 32 (@span_join (checks 6) 16 656 16 block6_656 block6_672) (@span_join (checks 6) 16 688 16 block6_688 block6_704)))) (@span_join (checks 6) 128 720 127 (@span_join (checks 6) 64 720 64 (@span_join (checks 6) 32 720 32 (@span_join (checks 6) 16 720 16 block6_720 block6_736) (@span_join (checks 6) 16 752 16 block6_752 block6_768)) (@span_join (checks 6) 32 784 32 (@span_join (checks 6) 16 784 16 block6_784 block6_800) (@span_join (checks 6) 16 816 16 block6_816 block6_832))) (@span_join (checks 6) 64 848 63 (@span_join (checks 6) 32 848 32 (@span_join (checks 6) 16 848 16 block6_848 block6_864) (@span_join (checks 6) 16 880 16 block6_880 block6_896)) (@span_join (checks 6) 32 912 31 (@span_join (checks 6) 16 912 16 block6_912 block6_928) (@span_join (checks 6) 16 944 15 block6_944 block6_960))))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_0 : span (checks 7) 16 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_16 : span (checks 7) 16 16 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_32 : span (checks 7) 16 32 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_48 : span (checks 7) 16 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_64 : span (checks 7) 16 64 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_80 : span (checks 7) 16 80 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_96 : span (checks 7) 16 96 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_112 : span (checks 7) 16 112 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_128 : span (checks 7) 16 128 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_144 : span (checks 7) 16 144 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_160 : span (checks 7) 16 160 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_176 : span (checks 7) 16 176 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_192 : span (checks 7) 16 192 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_208 : span (checks 7) 16 208 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_224 : span (checks 7) 16 224 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_240 : span (checks 7) 16 240 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_256 : span (checks 7) 16 256 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_272 : span (checks 7) 16 272 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_288 : span (checks 7) 16 288 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_304 : span (checks 7) 16 304 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_320 : span (checks 7) 16 320 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_336 : span (checks 7) 16 336 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_352 : span (checks 7) 16 352 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_368 : span (checks 7) 16 368 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_384 : span (checks 7) 16 384 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_400 : span (checks 7) 16 400 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_416 : span (checks 7) 16 416 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_432 : span (checks 7) 16 432 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_448 : span (checks 7) 16 448 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_464 : span (checks 7) 16 464 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_480 : span (checks 7) 16 480 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_496 : span (checks 7) 16 496 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_512 : span (checks 7) 16 512 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_528 : span (checks 7) 16 528 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_544 : span (checks 7) 16 544 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_560 : span (checks 7) 16 560 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_576 : span (checks 7) 16 576 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_592 : span (checks 7) 16 592 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_608 : span (checks 7) 16 608 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_624 : span (checks 7) 16 624 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_640 : span (checks 7) 16 640 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_656 : span (checks 7) 16 656 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_672 : span (checks 7) 16 672 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_688 : span (checks 7) 16 688 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_704 : span (checks 7) 16 704 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_720 : span (checks 7) 16 720 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_736 : span (checks 7) 16 736 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_752 : span (checks 7) 16 752 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_768 : span (checks 7) 16 768 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_784 : span (checks 7) 16 784 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_800 : span (checks 7) 16 800 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_816 : span (checks 7) 16 816 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_832 : span (checks 7) 16 832 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_848 : span (checks 7) 16 848 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_864 : span (checks 7) 16 864 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_880 : span (checks 7) 16 880 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_896 : span (checks 7) 7 896 = true := by decide +kernel

lemma entire7 : span (checks 7) 903 0 = true := (@span_join (checks 7) 448 0 455 (@span_join (checks 7) 224 0 224 (@span_join (checks 7) 112 0 112 (@span_join (checks 7) 48 0 64 (@span_join (checks 7) 16 0 32 block7_0 (@span_join (checks 7) 16 16 16 block7_16 block7_32)) (@span_join (checks 7) 32 48 32 (@span_join (checks 7) 16 48 16 block7_48 block7_64) (@span_join (checks 7) 16 80 16 block7_80 block7_96))) (@span_join (checks 7) 48 112 64 (@span_join (checks 7) 16 112 32 block7_112 (@span_join (checks 7) 16 128 16 block7_128 block7_144)) (@span_join (checks 7) 32 160 32 (@span_join (checks 7) 16 160 16 block7_160 block7_176) (@span_join (checks 7) 16 192 16 block7_192 block7_208)))) (@span_join (checks 7) 112 224 112 (@span_join (checks 7) 48 224 64 (@span_join (checks 7) 16 224 32 block7_224 (@span_join (checks 7) 16 240 16 block7_240 block7_256)) (@span_join (checks 7) 32 272 32 (@span_join (checks 7) 16 272 16 block7_272 block7_288) (@span_join (checks 7) 16 304 16 block7_304 block7_320))) (@span_join (checks 7) 48 336 64 (@span_join (checks 7) 16 336 32 block7_336 (@span_join (checks 7) 16 352 16 block7_352 block7_368)) (@span_join (checks 7) 32 384 32 (@span_join (checks 7) 16 384 16 block7_384 block7_400) (@span_join (checks 7) 16 416 16 block7_416 block7_432))))) (@span_join (checks 7) 224 448 231 (@span_join (checks 7) 112 448 112 (@span_join (checks 7) 48 448 64 (@span_join (checks 7) 16 448 32 block7_448 (@span_join (checks 7) 16 464 16 block7_464 block7_480)) (@span_join (checks 7) 32 496 32 (@span_join (checks 7) 16 496 16 block7_496 block7_512) (@span_join (checks 7) 16 528 16 block7_528 block7_544))) (@span_join (checks 7) 48 560 64 (@span_join (checks 7) 16 560 32 block7_560 (@span_join (checks 7) 16 576 16 block7_576 block7_592)) (@span_join (checks 7) 32 608 32 (@span_join (checks 7) 16 608 16 block7_608 block7_624) (@span_join (checks 7) 16 640 16 block7_640 block7_656)))) (@span_join (checks 7) 112 672 119 (@span_join (checks 7) 48 672 64 (@span_join (checks 7) 16 672 32 block7_672 (@span_join (checks 7) 16 688 16 block7_688 block7_704)) (@span_join (checks 7) 32 720 32 (@span_join (checks 7) 16 720 16 block7_720 block7_736) (@span_join (checks 7) 16 752 16 block7_752 block7_768))) (@span_join (checks 7) 64 784 55 (@span_join (checks 7) 32 784 32 (@span_join (checks 7) 16 784 16 block7_784 block7_800) (@span_join (checks 7) 16 816 16 block7_816 block7_832)) (@span_join (checks 7) 32 848 23 (@span_join (checks 7) 16 848 16 block7_848 block7_864) (@span_join (checks 7) 16 880 7 block7_880 block7_896))))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_0 : span (checks 8) 16 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_16 : span (checks 8) 16 16 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_32 : span (checks 8) 16 32 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_48 : span (checks 8) 3 48 = true := by decide +kernel

lemma entire8 : span (checks 8) 51 0 = true := (@span_join (checks 8) 32 0 19 (@span_join (checks 8) 16 0 16 block8_0 block8_16) (@span_join (checks 8) 16 32 3 block8_32 block8_48))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block9_0 : span (checks 9) 1 0 = true := by decide +kernel

lemma entire9 : span (checks 9) 1 0 = true := block9_0

set_option maxRecDepth 80000 in
set_option maxHeartbeats 2000000 in
theorem lower : ∀ s : Nat, HasCircuitSize 6 target s → 10 ≤ s := by
  refine prove_base 6 83 9 target rows roots localScores count lookup parents
    ⟨pt 6 0, pt 6 11, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok entire0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire9 i (Nat.zero_le i) hi)
end Leaf
end PEqualNP.Outside.V_meta_112162__k11.Minor

namespace PEqualNP.Outside.V_meta_112162__k11.Restriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

end PEqualNP.Outside.V_meta_112162__k11.Restriction
 
namespace PEqualNP.Outside.V_meta_112162__k11

open PEqualNP.MetaComplexity


namespace WordCheck
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

theorem tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem tableIndex_lt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem testBit_tableIndex : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := tableIndex_lt (fun i : Fin n => x i.castSucc)
    rw [tableIndex_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j


def bitsOf (n j : ℕ) : Fin n → Bool := fun i => Nat.testBit j i

theorem tableIndex_bitsOf {n j : ℕ} (h : j < 2 ^ n) : tableIndex (bitsOf n j) = j := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact testBit_tableIndex (bitsOf n j) ⟨i, hi⟩
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex_lt _) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h hp)]

theorem bitsOf_tableIndex {n : ℕ} (x : Fin n → Bool) : bitsOf n (tableIndex x) = x := by
  funext i
  exact testBit_tableIndex x i

theorem ofWords {n : Nat} {P : (Fin n → Bool) → Prop}
    (h : ∀ v : Fin (2 ^ n), P (bitsOf n v.val)) : ∀ x, P x := by
  intro x
  have h' := h ⟨tableIndex x, tableIndex_lt x⟩
  simpa only [bitsOf_tableIndex] using h'

theorem circuitTable {n : Nat} (C : Circuit) (t : Nat)
    (h : ∀ v : Fin (2 ^ n), C.eval (List.ofFn (bitsOf n v.val)) = t.testBit v.val) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = t.testBit (tableIndex x) := by
  intro x
  have h' := h ⟨tableIndex x, tableIndex_lt x⟩
  simpa only [bitsOf_tableIndex] using h'

end WordCheck


def targetFun (x : Fin 7 → Bool) : Bool := ((Nat.lor (Nat.shiftLeft 18446744073709551360 64) 18442520785120657408) : ℕ).testBit (tableIndex x)

def coreFun (x : Fin 6 → Bool) : Bool := (18446744009233463296 : ℕ).testBit (tableIndex x)



def shuffle : Fin 7 → Fin 7
  | 0 => 6
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | _ => 5

def reordered (x : Fin 7 → Bool) : Bool := targetFun (x ∘ shuffle)

def wordBits {n : ℕ} (w : ℕ) (i : Fin n) : Bool := w.testBit i.val


def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [6, 4]⟩,
    ⟨.or, [9, 8]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [7, 6]⟩,
    ⟨.and, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [6, 2]⟩,
    ⟨.and, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem valueUpper : HasCircuitSize 7 targetFun 11 := by
  refine ⟨witness, by simp [witness, FanInTwo], by decide, ?_⟩
  exact WordCheck.circuitTable witness (Nat.lor (Nat.shiftLeft 18446744073709551360 64) 18442520785120657408) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem valueLower (s : ℕ) (h : HasCircuitSize 7 targetFun s) : 11 ≤ s := by
  by_contra! small
  obtain ⟨C, legal, size, spec⟩ := h
  have atMost : HasCircuitSize 7 targetFun 10 := ⟨C, legal, by omega, spec⟩
  have relabelled : HasCircuitSize 7 reordered 10 := Restriction.Rename.relabel_size shuffle targetFun 10 atMost
  have r6 := Restriction.gate_elim 6 reordered false 9
    ⟨wordBits 10, by decide +kernel⟩ ⟨wordBits 11, wordBits 0, by decide +kernel⟩ relabelled
  have e6 : ∀ x : Fin 6 → Bool, reordered (Fin.snoc x false) = coreFun x := by
    apply WordCheck.ofWords
    decide +kernel
  rw [funext e6] at r6
  have impossible : 10 ≤ 9 := PEqualNP.Outside.V_meta_112162__k11.Minor.Leaf.lower 9 r6
  omega

end PEqualNP.Outside.V_meta_112162__k11

theorem PEqualNP.Outside.V_meta_112162__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((Nat.lor (Nat.shiftLeft 18446744073709551360 64) 18442520785120657408) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((Nat.lor (Nat.shiftLeft 18446744073709551360 64) 18442520785120657408) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112162__k11.valueUpper, PEqualNP.Outside.V_meta_112162__k11.valueLower⟩
