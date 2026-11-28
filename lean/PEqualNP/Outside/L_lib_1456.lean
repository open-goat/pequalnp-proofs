import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1456

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.NotBracket (notCount)

def value (C : Circuit) (x : List Bool) (i : Nat) : Bool := (C.wires x).getD i false

def nextWire (n : Nat) (C : Circuit) : Nat := n + C.size

def emptyCircuit : Circuit := ⟨[], 0⟩

def appendGate (C : Circuit) (g : Gate) : Circuit := ⟨C.gates ++ [g], C.output⟩

def appendAnd (C : Circuit) (a b : Nat) : Circuit := appendGate C ⟨.and, [a,b]⟩

def appendOr (C : Circuit) (a b : Nat) : Circuit := appendGate C ⟨.or, [a,b]⟩

def appendNot (C : Circuit) (a : Nat) : Circuit := appendGate C ⟨.not, [a]⟩

def withOutput (C : Circuit) (o : Nat) : Circuit := ⟨C.gates, o⟩

private def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem wires_eq (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl gateStep x := rfl

private theorem fold_length (gates : List Gate) (x : List Bool) :
    (gates.foldl gateStep x).length = x.length + gates.length := by
  induction gates generalizing x with
  | nil => simp
  | cons g rest ih =>
    rw [List.foldl_cons,ih]
    simp [gateStep] <;> omega

private theorem fold_value (gates : List Gate) (x : List Bool) {i : Nat} (valid : i < x.length) :
    (gates.foldl gateStep x).getD i false = x.getD i false := by
  induction gates generalizing x with
  | nil => rfl
  | cons g rest ih =>
    have available : i < (gateStep x g).length := by simp [gateStep]; omega
    rw [List.foldl_cons,ih _ available]
    exact List.getD_append _ _ _ _ valid

@[local simp] theorem emptyCircuit_size : emptyCircuit.size = 0 := rfl

@[local simp] theorem emptyCircuit_notCount : notCount emptyCircuit = 0 := rfl

theorem emptyCircuit_fanInTwo : FanInTwo emptyCircuit := by
  simp [FanInTwo,emptyCircuit]

theorem emptyCircuit_readsBack (n : Nat) : ReadsBack n emptyCircuit := by
  simp [ReadsBack,emptyCircuit]

@[local simp] theorem withOutput_size (C : Circuit) (o : Nat) : (withOutput C o).size = C.size := rfl

@[local simp] theorem withOutput_output (C : Circuit) (o : Nat) : (withOutput C o).output = o := rfl

@[local simp] theorem withOutput_notCount (C : Circuit) (o : Nat) :
    notCount (withOutput C o) = notCount C := rfl

@[local simp] theorem withOutput_fanInTwo (C : Circuit) (o : Nat) :
    FanInTwo (withOutput C o) ↔ FanInTwo C := Iff.rfl

@[local simp] theorem withOutput_readsBack (n : Nat) (C : Circuit) (o : Nat) :
    ReadsBack n (withOutput C o) ↔ ReadsBack n C := Iff.rfl

@[local simp] theorem withOutput_value (C : Circuit) (o : Nat) (x : List Bool) (i : Nat) :
    value (withOutput C o) x i = value C x i := rfl

@[local simp] theorem withOutput_eval (C : Circuit) (o : Nat) (x : List Bool) :
    (withOutput C o).eval x = value C x o := rfl

theorem withOutput_valid {n : Nat} {C : Circuit} {o : Nat} (valid : o < nextWire n C) :
    (withOutput C o).output < n + (withOutput C o).size := valid

@[local simp] theorem appendGate_size (C : Circuit) (g : Gate) :
    (appendGate C g).size = C.size + 1 := by
  simp [appendGate,Circuit.size]

@[local simp] theorem appendGate_output (C : Circuit) (g : Gate) :
    (appendGate C g).output = C.output := rfl

theorem appendGate_prefix (C : Circuit) (g : Gate) : C.gates <+: (appendGate C g).gates :=
  ⟨[g],rfl⟩

@[local simp] theorem appendGate_notCount (C : Circuit) (g : Gate) :
    notCount (appendGate C g) = notCount C + (@ite ℕ (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op .not) 1 0) := by
  by_cases inv : g.op = .not <;> simp [notCount,appendGate,inv]

@[local simp] theorem nextWire_appendGate (n : Nat) (C : Circuit) (g : Gate) :
    nextWire n (appendGate C g) = nextWire n C + 1 := by
  simp [nextWire,Nat.add_assoc]

theorem appendGate_fanInTwo {C : Circuit} {g : Gate} (basis : FanInTwo C)
    (op : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) : FanInTwo (appendGate C g) := by
  intro k hk
  rcases List.mem_append.mp hk with old | new
  · exact basis k old
  · have same : k = g := List.mem_singleton.mp new
    subst k
    exact ⟨op,arity⟩

theorem appendGate_readsBack {n : Nat} {C : Circuit} {g : Gate} (valid : ReadsBack n C)
    (inputs : ∀ i ∈ g.inputs, i < nextWire n C) : ReadsBack n (appendGate C g) := by
  intro j hj i hi
  change i ∈ ((C.gates ++ [g]).getD j ⟨.or, []⟩).inputs at hi
  by_cases old : j < C.gates.length
  · rw [List.getD_append _ _ _ _ old] at hi
    exact valid j old i hi
  · change j < (C.gates ++ [g]).length at hj
    have same : j = C.gates.length := by simp at hj; omega
    subst j
    rw [List.getD_append_right _ _ _ _ (le_refl _)] at hi
    exact inputs i (by simpa using hi)

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = nextWire x.length C := by
  rw [wires_eq]
  exact fold_length C.gates x

theorem value_input (C : Circuit) (x : List Bool) {i : Nat} (valid : i < x.length) :
    value C x i = x.getD i false := by
  rw [value,wires_eq]
  exact fold_value C.gates x valid

theorem nextWire_le_of_prefix {n : Nat} {C D : Circuit} (extension : C.gates <+: D.gates) :
    nextWire n C ≤ nextWire n D := Nat.add_le_add_left extension.length_le n

theorem value_of_prefix {C D : Circuit} (extension : C.gates <+: D.gates) {x : List Bool}
    {i : Nat} (valid : i < nextWire x.length C) : value D x i = value C x i := by
  obtain ⟨rest,appended⟩ := extension
  simp only [value,wires_eq,← appended,List.foldl_append]
  apply fold_value
  rw [fold_length]
  exact valid

theorem appendGate_wires (C : Circuit) (g : Gate) (x : List Bool) :
    (appendGate C g).wires x = C.wires x ++ [g.op.eval (g.inputs.map fun i => value C x i)] := by
  simp [appendGate,wires_eq,gateStep,value]

theorem appendGate_old {C : Circuit} {g : Gate} {x : List Bool} {i : Nat}
    (valid : i < nextWire x.length C) : value (appendGate C g) x i = value C x i :=
  value_of_prefix (appendGate_prefix C g) valid

theorem appendGate_new (C : Circuit) (g : Gate) (x : List Bool) :
    value (appendGate C g) x (nextWire x.length C) =
      g.op.eval (g.inputs.map fun i => value C x i) := by
  rw [value,appendGate_wires,← wires_length]
  simp [List.getD_eq_getElem?_getD]

@[local simp] theorem appendAnd_size (C : Circuit) (a b : Nat) :
    (appendAnd C a b).size = C.size + 1 := appendGate_size _ _

@[local simp] theorem appendOr_size (C : Circuit) (a b : Nat) :
    (appendOr C a b).size = C.size + 1 := appendGate_size _ _

@[local simp] theorem appendNot_size (C : Circuit) (a : Nat) :
    (appendNot C a).size = C.size + 1 := appendGate_size _ _

@[local simp] theorem appendAnd_notCount (C : Circuit) (a b : Nat) :
    notCount (appendAnd C a b) = notCount C := by simp [appendAnd]

@[local simp] theorem appendOr_notCount (C : Circuit) (a b : Nat) :
    notCount (appendOr C a b) = notCount C := by simp [appendOr]

@[local simp] theorem appendNot_notCount (C : Circuit) (a : Nat) :
    notCount (appendNot C a) = notCount C + 1 := by simp [appendNot]

theorem appendAnd_fanInTwo {C : Circuit} {a b : Nat} (basis : FanInTwo C) :
    FanInTwo (appendAnd C a b) := appendGate_fanInTwo (g := ⟨.and,[a,b]⟩) basis (by simp) (by simp)

theorem appendOr_fanInTwo {C : Circuit} {a b : Nat} (basis : FanInTwo C) :
    FanInTwo (appendOr C a b) := appendGate_fanInTwo (g := ⟨.or,[a,b]⟩) basis (by simp) (by simp)

theorem appendNot_fanInTwo {C : Circuit} {a : Nat} (basis : FanInTwo C) :
    FanInTwo (appendNot C a) := appendGate_fanInTwo (g := ⟨.not,[a]⟩) basis (by simp) (by simp)

theorem appendAnd_readsBack {n : Nat} {C : Circuit} {a b : Nat} (valid : ReadsBack n C)
    (left : a < nextWire n C) (right : b < nextWire n C) : ReadsBack n (appendAnd C a b) := by
  apply appendGate_readsBack (g := ⟨.and,[a,b]⟩) valid
  intro i member
  change i ∈ [a,b] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact left
  · exact right

theorem appendOr_readsBack {n : Nat} {C : Circuit} {a b : Nat} (valid : ReadsBack n C)
    (left : a < nextWire n C) (right : b < nextWire n C) : ReadsBack n (appendOr C a b) := by
  apply appendGate_readsBack (g := ⟨.or,[a,b]⟩) valid
  intro i member
  change i ∈ [a,b] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact left
  · exact right

theorem appendNot_readsBack {n : Nat} {C : Circuit} {a : Nat} (valid : ReadsBack n C)
    (input : a < nextWire n C) : ReadsBack n (appendNot C a) := by
  apply appendGate_readsBack (g := ⟨.not,[a]⟩) valid
  intro i member
  have same : i = a := List.mem_singleton.mp member
  subst i
  exact input

theorem appendAnd_new (C : Circuit) (x : List Bool) (a b : Nat) :
    value (appendAnd C a b) x (nextWire x.length C) = (value C x a && value C x b) := by
  simpa [appendAnd,GateOp.eval] using appendGate_new C ⟨.and,[a,b]⟩ x

theorem appendOr_new (C : Circuit) (x : List Bool) (a b : Nat) :
    value (appendOr C a b) x (nextWire x.length C) = (value C x a || value C x b) := by
  simpa [appendOr,GateOp.eval] using appendGate_new C ⟨.or,[a,b]⟩ x

theorem appendNot_new (C : Circuit) (x : List Bool) (a : Nat) :
    value (appendNot C a) x (nextWire x.length C) = !value C x a := by
  exact appendGate_new C ⟨.not,[a]⟩ x

section Fold

variable {α : Type}

def sfold (F : List α → Gate → α) (init : List α) (gs : List Gate) : List α :=
  gs.foldl (fun W g => W ++ [F W g]) init

theorem sfold_length (F : List α → Gate → α) (init : List α) (gs : List Gate) :
    (sfold F init gs).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [sfold]
  | cons g rest ih =>
    simp only [sfold, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

theorem sfold_old (F : List α → Gate → α) (init : List α) (gs : List Gate) (d : α) {j : ℕ}
    (hj : j < init.length) : (sfold F init gs).getD j d = init.getD j d := by
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [sfold, List.foldl_cons] at ih ⊢
    rw [ih (init ++ [F init g]) (by simp; omega)]
    exact List.getD_append _ _ _ _ hj

theorem sfold_append (F : List α → Gate → α) (init : List α) (gs1 gs2 : List Gate) :
    sfold F init (gs1 ++ gs2) = sfold F (sfold F init gs1) gs2 := by
  simp [sfold, List.foldl_append]

theorem sfold_at (F : List α → Gate → α) (init : List α) (gs : List Gate) (d : α) (m : ℕ)
    (hm : m < gs.length) :
    (sfold F init gs).getD (init.length + m) d = F (sfold F init (gs.take m)) gs[m] := by
  have hsplit : gs.take m ++ (gs[m] :: gs.drop (m+1)) = gs := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hlen := sfold_length F init (gs.take m)
  rw [List.length_take, min_eq_left hm.le] at hlen
  conv_lhs => rw [← hsplit]
  rw [sfold_append]
  show (sfold F (sfold F init (gs.take m) ++ [F (sfold F init (gs.take m)) gs[m]])
    (gs.drop (m+1))).getD (init.length + m) d = _
  rw [sfold_old _ _ _ _ (by simp [hlen])]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
  simp [hlen]

theorem sfold_gate (F : List α → Gate → α) (d : α)
    (hloc : ∀ W1 W2 g, (∀ j ∈ g.inputs, W1.getD j d = W2.getD j d) → F W1 g = F W2 g)
    (init : List α) (gs : List Gate)
    (hreads : ∀ m (hm : m < gs.length), ∀ j ∈ gs[m].inputs, j < init.length + m)
    (m : ℕ) (hm : m < gs.length) :
    (sfold F init gs).getD (init.length + m) d = F (sfold F init gs) gs[m] := by
  rw [sfold_at F init gs d m hm]
  apply hloc
  intro j hj
  have hjl := hreads m hm j hj
  have hfull : sfold F init gs = sfold F (sfold F init (gs.take m)) (gs.drop m) := by
    rw [← sfold_append, List.take_append_drop]
  rw [hfull]
  exact (sfold_old F (sfold F init (gs.take m)) (gs.drop m) d
    (by rw [sfold_length, List.length_take, min_eq_left hm.le]; exact hjl)).symm

theorem sfold_beyond (F : List α → Gate → α) (init : List α) (gs : List Gate) (d : α) {j : ℕ}
    (hj : init.length + gs.length ≤ j) : (sfold F init gs).getD j d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [sfold_length]; exact hj)]
  rfl

end Fold

def Fval (W : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun i => W.getD i false)

theorem Fval_loc (W1 W2 : List Bool) (g : Gate) (h : ∀ j ∈ g.inputs, W1.getD j false = W2.getD j false) :
    Fval W1 g = Fval W2 g := by
  unfold Fval
  congr 1
  exact List.map_congr_left h

theorem wires_sfold (C : Circuit) (x : List Bool) : C.wires x = sfold Fval x C.gates := rfl

noncomputable def Ftime (c e : ℕ) (W : List ℕ) (g : Gate) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if g.op = GateOp.not then ((g.inputs.head?.map (fun j => W.getD j 0)).getD 0)
    else g.inputs.foldl (fun v j => max v (W.getD j 0)) 0 + (if g.op = GateOp.and then c else e)

noncomputable def delayX (k c e : ℕ) (D : Circuit) : ℕ :=
  (sfold (Ftime c e) (List.replicate (k+2) 0) D.gates).getD D.output 0

theorem foldl_max_loc (W1 W2 : List ℕ) (l : List ℕ) (h : ∀ j ∈ l, W1.getD j 0 = W2.getD j 0) (b : ℕ) :
    l.foldl (fun v j => max v (W1.getD j 0)) b = l.foldl (fun v j => max v (W2.getD j 0)) b := by
  induction l generalizing b with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    rw [h j (List.mem_cons_self ..)]
    exact ih (fun j' hj' => h j' (List.mem_cons_of_mem _ hj')) _

theorem le_foldl_max (W : List ℕ) (l : List ℕ) (b : ℕ) :
    b ≤ l.foldl (fun v j => max v (W.getD j 0)) b ∧
      ∀ j ∈ l, W.getD j 0 ≤ l.foldl (fun v j => max v (W.getD j 0)) b := by
  induction l generalizing b with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max b (W.getD j 0))
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro j' hj'
    rcases List.mem_cons.1 hj' with rfl | h3
    · exact le_trans (le_max_right _ _) h1
    · exact h2 j' h3

theorem Ftime_loc (c e : ℕ) (W1 W2 : List ℕ) (g : Gate) (h : ∀ j ∈ g.inputs, W1.getD j 0 = W2.getD j 0) :
    Ftime c e W1 g = Ftime c e W2 g := by
  unfold Ftime
  rw [foldl_max_loc W1 W2 g.inputs h]
  congr 1
  cases hg : g.inputs with
  | nil => rfl
  | cons j rest =>
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    exact h j (by rw [hg]; exact List.mem_cons_self ..)

theorem Ftime_and (c e : ℕ) (W : List ℕ) (g : Gate) (hop : g.op = GateOp.and) :
    Ftime c e W g = g.inputs.foldl (fun v j => max v (W.getD j 0)) 0 + c := by
  unfold Ftime
  simp [hop]

theorem Ftime_or (c e : ℕ) (W : List ℕ) (g : Gate) (hop : g.op = GateOp.or) :
    Ftime c e W g = g.inputs.foldl (fun v j => max v (W.getD j 0)) 0 + e := by
  unfold Ftime
  simp [hop]

theorem reads_get {n : ℕ} {D : Circuit} (hr : ReadsBack n D) :
    ∀ m (hm : m < D.gates.length), ∀ j ∈ D.gates[m].inputs, j < n + m := by
  intro m hm j hj
  apply hr m hm j
  show j ∈ (D.gates.getD m ⟨GateOp.or, []⟩).inputs
  rw [List.getD_eq_getElem _ _ hm]
  exact hj

section Core

variable {k : ℕ} [dk : DecidableEq (Fin k)]

def inpX (Y : Finset (Fin k)) : List Bool := List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false,true]

theorem inpX_length (Y : Finset (Fin k)) : (inpX Y).length = k + 2 := by simp [inpX]

theorem inpX_lt (Y : Finset (Fin k)) (w : ℕ) (h : w < k) :
    (inpX Y).getD w false = decide ((⟨w, h⟩ : Fin k) ∈ Y) := by
  have inside : w < (List.ofFn (fun j : Fin k => decide (j ∈ Y))).length := by simpa using h
  simp only [inpX, List.getD_eq_getElem?_getD, List.getElem?_append_left inside]
  simp [List.getElem?_ofFn, h]

theorem inpX_k (Y : Finset (Fin k)) : (inpX Y).getD k false = false := by
  simp [inpX, List.getD_eq_getElem?_getD]

theorem inpX_k1 (Y : Finset (Fin k)) : (inpX Y).getD (k+1) false = true := by
  have outside : (List.ofFn (fun j : Fin k => decide (j ∈ Y))).length ≤ k+1 := by simp
  simp [inpX, List.getD_eq_getElem?_getD, List.getElem?_append_right outside]

def valX (D : Circuit) (w : ℕ) (Y : Finset (Fin k)) : Bool := (D.wires (inpX Y)).getD w false

end Core

section Build

variable {α : Type}

def semC (F : List α → Gate → α) (init : List α) (d : α) (C : Circuit) (w : ℕ) : α :=
  (sfold F init C.gates).getD w d

theorem semC_prefix (F : List α → Gate → α) (init : List α) (d : α) {C C' : Circuit}
    (hp : C.gates <+: C'.gates) {w : ℕ} (hw : w < init.length + C.size) :
    semC F init d C' w = semC F init d C w := by
  obtain ⟨rest, hr⟩ := hp
  unfold semC
  rw [← hr, sfold_append]
  exact sfold_old _ _ _ _ (by rw [sfold_length]; exact hw)

theorem semC_append (F : List α → Gate → α) (init : List α) (d : α) (C : Circuit) (g : Gate) :
    semC F init d (appendGate C g) (init.length + C.size) = F (sfold F init C.gates) g := by
  unfold semC appendGate
  simp only
  rw [sfold_append]
  have hl : init.length + C.size = (sfold F init C.gates).length := by
    rw [sfold_length]; rfl
  rw [hl]
  simp [sfold, List.getD_eq_getElem?_getD]

theorem semC_empty (F : List α → Gate → α) (init : List α) (d : α) (w : ℕ) :
    semC F init d emptyCircuit w = init.getD w d := rfl

def tfold (f : α → α → α) (v : ℕ → α) : ℕ → List ℕ → α
  | 0, L => v (L.headD 0)
  | h+1, L => if L.length ≤ 2^h then tfold f v h L else
      f (tfold f v h (L.take (2^h))) (tfold f v h (L.drop (2^h)))

theorem headD_mem {L : List ℕ} (h : L ≠ []) : L.headD 0 ∈ L := by
  cases L with
  | nil => exact absurd rfl h
  | cons x rest => simp

theorem split_ne {L : List ℕ} (h : ℕ) (hl : ¬ L.length ≤ 2^h) :
    L.take (2^h) ≠ [] ∧ L.drop (2^h) ≠ [] := by
  have hp : 0 < 2^h := pow_pos (by norm_num) h
  constructor
  · intro he
    rw [List.take_eq_nil_iff] at he
    rcases he with he | he
    · omega
    · rw [he] at hl; simp at hl
  · intro he
    rw [List.drop_eq_nil_iff] at he
    exact hl he

theorem split_len {L : List ℕ} (h : ℕ) (hl : L.length ≤ 2^(h+1)) :
    (L.take (2^h)).length ≤ 2^h ∧ (L.drop (2^h)).length ≤ 2^h := by
  rw [pow_succ] at hl
  simp only [List.length_take, List.length_drop]
  constructor
  · exact min_le_left _ _
  · omega

theorem tfold_congr (f : α → α → α) (h : ℕ) : ∀ (L : List ℕ) (v v' : ℕ → α), L ≠ [] →
    (∀ j ∈ L, v j = v' j) → tfold f v h L = tfold f v' h L := by
  induction h with
  | zero =>
    intro L v v' hne hv
    exact hv _ (headD_mem hne)
  | succ h ih =>
    intro L v v' hne hv
    unfold tfold
    split_ifs with hl
    · exact ih L v v' hne hv
    · obtain ⟨h1, h2⟩ := split_ne h hl
      rw [ih _ v v' h1 (fun j hj => hv j (List.mem_of_mem_take hj)),
        ih _ v v' h2 (fun j hj => hv j (List.mem_of_mem_drop hj))]

theorem tfold_le (c : ℕ) (h : ℕ) : ∀ (L : List ℕ) (v : ℕ → ℕ) (M : ℕ), L ≠ [] →
    (∀ j ∈ L, v j ≤ M) → tfold (fun x y => max x y + c) v h L ≤ M + h * c := by
  induction h with
  | zero =>
    intro L v M hne hv
    simpa [tfold] using hv _ (headD_mem hne)
  | succ h ih =>
    intro L v M hne hv
    unfold tfold
    split_ifs with hl
    · have := ih L v M hne hv
      nlinarith
    · obtain ⟨h1, h2⟩ := split_ne h hl
      have a1 := ih _ v M h1 (fun j hj => hv j (List.mem_of_mem_take hj))
      have a2 := ih _ v M h2 (fun j hj => hv j (List.mem_of_mem_drop hj))
      have : max (tfold (fun x y => max x y + c) v h (L.take (2^h)))
          (tfold (fun x y => max x y + c) v h (L.drop (2^h))) ≤ M + h * c := max_le a1 a2
      nlinarith

theorem tfold_all (h : ℕ) : ∀ (L : List ℕ) (v : ℕ → Bool), L ≠ [] → L.length ≤ 2^h →
    tfold (fun x y => x && y) v h L = L.all v := by
  induction h with
  | zero =>
    intro L v hne hl
    match L, hne, hl with
    | [x], _, _ => simp [tfold]
    | [], hne, _ => exact absurd rfl hne
    | _ :: _ :: _, _, hl => simp at hl
  | succ h ih =>
    intro L v hne hl
    unfold tfold
    split_ifs with hl2
    · exact ih L v hne hl2
    · obtain ⟨h1, h2⟩ := split_ne h hl2
      obtain ⟨l1, l2⟩ := split_len h hl
      rw [ih _ v h1 l1, ih _ v h2 l2]
      conv_rhs => rw [← List.take_append_drop (2^h) L]
      rw [List.all_append]

theorem tfold_any (h : ℕ) : ∀ (L : List ℕ) (v : ℕ → Bool), L ≠ [] → L.length ≤ 2^h →
    tfold (fun x y => x || y) v h L = L.any v := by
  induction h with
  | zero =>
    intro L v hne hl
    match L, hne, hl with
    | [x], _, _ => simp [tfold]
    | [], hne, _ => exact absurd rfl hne
    | _ :: _ :: _, _, hl => simp at hl
  | succ h ih =>
    intro L v hne hl
    unfold tfold
    split_ifs with hl2
    · exact ih L v hne hl2
    · obtain ⟨h1, h2⟩ := split_ne h hl2
      obtain ⟨l1, l2⟩ := split_len h hl
      rw [ih _ v h1 l1, ih _ v h2 l2]
      conv_rhs => rw [← List.take_append_drop (2^h) L]
      rw [List.any_append]

def bt (op : GateOp) (n : ℕ) : ℕ → Circuit → List ℕ → Circuit × ℕ
  | 0, C, L => (C, L.headD 0)
  | h+1, C, L => if L.length ≤ 2^h then bt op n h C L else
      ((appendGate (bt op n h (bt op n h C (L.take (2^h))).1 (L.drop (2^h))).1
        ⟨op, [(bt op n h C (L.take (2^h))).2, (bt op n h (bt op n h C (L.take (2^h))).1 (L.drop (2^h))).2]⟩),
        n + (bt op n h (bt op n h C (L.take (2^h))).1 (L.drop (2^h))).1.size)

def BinForm (op : GateOp) (F : List α → Gate → α) (d : α) (f : α → α → α) : Prop :=
  ∀ W a b, F W ⟨op, [a, b]⟩ = f (W.getD a d) (W.getD b d)

theorem bt_spec (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (n : ℕ) (h : ℕ) :
    ∀ (C : Circuit) (L : List ℕ), L ≠ [] → L.length ≤ 2^h → (∀ j ∈ L, j < n + C.size) →
      C.gates <+: (bt op n h C L).1.gates ∧ (bt op n h C L).1.output = C.output ∧
      (bt op n h C L).2 < n + (bt op n h C L).1.size ∧
      (FanInTwo C → FanInTwo (bt op n h C L).1) ∧ (ReadsBack n C → ReadsBack n (bt op n h C L).1) ∧
      notCount (bt op n h C L).1 = notCount C ∧
      (∀ (β : Type) (F : List β → Gate → β) (init : List β) (d : β) (f : β → β → β),
        init.length = n → BinForm op F d f →
        semC F init d (bt op n h C L).1 (bt op n h C L).2 = tfold f (semC F init d C) h L) := by
  induction h with
  | zero =>
    intro C L hne hl hj
    refine ⟨List.prefix_refl _, rfl, hj _ (headD_mem hne), id, id, rfl, ?_⟩
    intro β F init d f _ _
    rfl
  | succ h ih =>
    intro C L hne hl hj
    by_cases hl2 : L.length ≤ 2^h
    · have e : bt op n (h+1) C L = bt op n h C L := by
        simp only [bt, if_pos hl2]
      rw [e]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih C L hne hl2 hj
      refine ⟨a1, a2, a3, a4, a5, a6, ?_⟩
      intro β F init d f hi hb
      rw [a7 β F init d f hi hb]
      simp only [tfold, if_pos hl2]
    · have e : bt op n (h+1) C L = ((appendGate (bt op n h (bt op n h C (L.take (2^h))).1 (L.drop (2^h))).1
        ⟨op, [(bt op n h C (L.take (2^h))).2, (bt op n h (bt op n h C (L.take (2^h))).1 (L.drop (2^h))).2]⟩),
        n + (bt op n h (bt op n h C (L.take (2^h))).1 (L.drop (2^h))).1.size) := by
        simp only [bt, if_neg hl2]
      rw [e]
      obtain ⟨h1, h2⟩ := split_ne h hl2
      obtain ⟨l1, l2⟩ := split_len h hl
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih C (L.take (2^h)) h1 l1
        (fun j hj' => hj j (List.mem_of_mem_take hj'))
      set C1 := (bt op n h C (L.take (2^h))).1 with hC1
      set w1 := (bt op n h C (L.take (2^h))).2 with hw1
      have hs1 : C.size ≤ C1.size := b1.length_le
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := ih C1 (L.drop (2^h)) h2 l2
        (fun j hj' => by have := hj j (List.mem_of_mem_drop hj'); omega)
      set C2 := (bt op n h C1 (L.drop (2^h))).1 with hC2
      set w2 := (bt op n h C1 (L.drop (2^h))).2 with hw2
      have hs2 : C1.size ≤ C2.size := c1.length_le
      have hopset : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) := by
        rcases hop with rfl | rfl <;> simp
      have hnot : op ≠ GateOp.not := by
        rcases hop with rfl | rfl <;> (intro hh; cases hh)
      refine ⟨b1.trans (c1.trans (appendGate_prefix _ _)), by rw [appendGate_output, c2, b2], ?_,
        fun hf => appendGate_fanInTwo (c4 (b4 hf)) hopset (by simp), ?_, ?_, ?_⟩
      · rw [appendGate_size]; omega
      · intro hr
        apply appendGate_readsBack (c5 (b5 hr))
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        unfold nextWire
        rcases hi with rfl | rfl
        · omega
        · exact c3
      · rw [appendGate_notCount, c6, b6]
        simp [hnot]
      · intro β F init d f hi hb
        have := semC_append F init d C2 ⟨op, [w1, w2]⟩
        rw [hi] at this
        rw [this, hb]
        show f (semC F init d C2 w1) (semC F init d C2 w2) = _
        rw [semC_prefix F init d c1 (by rw [hi]; exact b3), b7 β F init d f hi hb,
          c7 β F init d f hi hb,
          tfold_congr f h _ (semC F init d C1) (semC F init d C) h2
            (fun j hj' => semC_prefix F init d b1 (by rw [hi]; exact hj j (List.mem_of_mem_drop hj')))]
        simp only [tfold, if_neg hl2]

def seqB (n hf : ℕ) : Circuit → List (List ℕ) → Circuit × List ℕ
  | C, [] => (C, [])
  | C, G :: Gs => ((seqB n hf (bt GateOp.and n hf C G).1 Gs).1,
      (bt GateOp.and n hf C G).2 :: (seqB n hf (bt GateOp.and n hf C G).1 Gs).2)

theorem seqB_spec (n hf : ℕ) : ∀ (Gs : List (List ℕ)) (C : Circuit),
    (∀ G ∈ Gs, G ≠ [] ∧ G.length ≤ 2^hf ∧ ∀ j ∈ G, j < n + C.size) →
      C.gates <+: (seqB n hf C Gs).1.gates ∧ (seqB n hf C Gs).1.output = C.output ∧
      (seqB n hf C Gs).2.length = Gs.length ∧
      (∀ o ∈ (seqB n hf C Gs).2, o < n + (seqB n hf C Gs).1.size) ∧
      (FanInTwo C → FanInTwo (seqB n hf C Gs).1) ∧ (ReadsBack n C → ReadsBack n (seqB n hf C Gs).1) ∧
      notCount (seqB n hf C Gs).1 = notCount C ∧
      (∀ (β : Type) (F : List β → Gate → β) (init : List β) (d : β) (f : β → β → β),
        init.length = n → BinForm GateOp.and F d f →
        (∀ o ∈ (seqB n hf C Gs).2, ∃ G ∈ Gs, semC F init d (seqB n hf C Gs).1 o = tfold f (semC F init d C) hf G) ∧
        (∀ G ∈ Gs, ∃ o ∈ (seqB n hf C Gs).2, semC F init d (seqB n hf C Gs).1 o = tfold f (semC F init d C) hf G)) := by
  intro Gs
  induction Gs with
  | nil =>
    intro C _
    refine ⟨List.prefix_refl _, rfl, rfl, by simp [seqB], id, id, rfl, ?_⟩
    intro β F init d f _ _
    simp [seqB]
  | cons G Gs ih =>
    intro C hG
    obtain ⟨g1, g2, g3⟩ := hG G (List.mem_cons_self ..)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bt_spec GateOp.and (Or.inl rfl) n hf C G g1 g2 g3
    set C1 := (bt GateOp.and n hf C G).1 with hC1
    set w1 := (bt GateOp.and n hf C G).2 with hw1
    have hs1 : C.size ≤ C1.size := b1.length_le
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := ih C1 (fun G' hG' => by
      obtain ⟨x1, x2, x3⟩ := hG G' (List.mem_cons_of_mem _ hG')
      exact ⟨x1, x2, fun j hj => by have := x3 j hj; omega⟩)
    have e : seqB n hf C (G :: Gs) = ((seqB n hf C1 Gs).1, w1 :: (seqB n hf C1 Gs).2) := rfl
    rw [e]
    have hs2 : C1.size ≤ (seqB n hf C1 Gs).1.size := c1.length_le
    refine ⟨b1.trans c1, by rw [c2, b2], by simp [c3], ?_, fun hf' => c5 (b4 hf'), fun hr => c6 (b5 hr),
      by rw [c7, b6], ?_⟩
    · intro o ho
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · show w1 < n + (seqB n hf C1 Gs).1.size
        omega
      · exact c4 o ho
    · intro β F init d f hi hb
      obtain ⟨d1, d2⟩ := c8 β F init d f hi hb
      have conv : ∀ G' ∈ Gs, tfold f (semC F init d C1) hf G' = tfold f (semC F init d C) hf G' := by
        intro G' hG'
        obtain ⟨x1, _, x3⟩ := hG G' (List.mem_cons_of_mem _ hG')
        exact tfold_congr f hf G' _ _ x1 (fun j hj => semC_prefix F init d b1 (by rw [hi]; exact x3 j hj))
      have first : semC F init d (seqB n hf C1 Gs).1 w1 = tfold f (semC F init d C) hf G := by
        rw [semC_prefix F init d c1 (by rw [hi]; exact b3), b7 β F init d f hi hb]
      constructor
      · intro o ho
        simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact ⟨G, List.mem_cons_self .., first⟩
        · obtain ⟨G', hG', e'⟩ := d1 o ho
          exact ⟨G', List.mem_cons_of_mem _ hG', by rw [e', conv G' hG']⟩
      · intro G' hG'
        simp only [List.mem_cons] at hG'
        rcases hG' with rfl | hG'
        · exact ⟨w1, List.mem_cons_self .., first⟩
        · obtain ⟨o, ho, e'⟩ := d2 G' hG'
          exact ⟨o, List.mem_cons_of_mem _ ho, by rw [e', conv G' hG']⟩

end Build

theorem inpX_fin {k : ℕ} [DecidableEq (Fin k)] (Y : Finset (Fin k)) (x : Fin k) :
    (inpX Y).getD x.val false = decide (x ∈ Y) := inpX_lt Y x.val x.isLt

section Final

variable {k : ℕ}

def grp (lt : List (Fin k)) (f i : ℕ) : List (Fin k) := (lt.drop (i*(f+1))).take (f+1)

theorem idx_inj {i i' t t' f : ℕ} (ht : t < f+1) (ht' : t' < f+1) (h : i*(f+1)+t = i'*(f+1)+t') :
    i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · have h1 : (i+1)*(f+1) ≤ i'*(f+1) := Nat.mul_le_mul (by omega) (le_refl _)
    have h2 : (i+1)*(f+1) = i*(f+1) + (f+1) := by ring
    omega
  · exact heq
  · have h1 : (i'+1)*(f+1) ≤ i*(f+1) := Nat.mul_le_mul (by omega) (le_refl _)
    have h2 : (i'+1)*(f+1) = i'*(f+1) + (f+1) := by ring
    omega

theorem grp_length {lt : List (Fin k)} {a f i : ℕ} (hlen : (a+1)*(f+1) ≤ lt.length) (hi : i < a+1) :
    (grp lt f i).length = f+1 := by
  unfold grp
  rw [List.length_take, List.length_drop]
  have h1 : (i+1)*(f+1) ≤ (a+1)*(f+1) := Nat.mul_le_mul (by omega) (le_refl _)
  have h2 : (i+1)*(f+1) = i*(f+1) + (f+1) := by ring
  omega

theorem grp_nodup {lt : List (Fin k)} (hnd : lt.Nodup) (f i : ℕ) : (grp lt f i).Nodup :=
  hnd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

theorem grp_sub {lt : List (Fin k)} {f i : ℕ} {x : Fin k} (hx : x ∈ grp lt f i) : x ∈ lt :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem grp_index {lt : List (Fin k)} {f i : ℕ} {x : Fin k} (hx : x ∈ grp lt f i) :
    ∃ t, t < f+1 ∧ ∃ hh : i*(f+1)+t < lt.length, lt[i*(f+1)+t] = x := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hx
  have ht' := ht
  simp only [grp, List.length_take, List.length_drop] at ht'
  have h1 : t < f+1 := by omega
  have h2 : i*(f+1)+t < lt.length := by omega
  refine ⟨t, h1, h2, ?_⟩
  simp [grp]

theorem grp_disj {lt : List (Fin k)} (hnd : lt.Nodup) {f i i' : ℕ} {x : Fin k} (hx : x ∈ grp lt f i)
    (hx' : x ∈ grp lt f i') : i = i' := by
  obtain ⟨t, ht, hh, rfl⟩ := grp_index hx
  obtain ⟨t', ht', hh', he⟩ := grp_index hx'
  have := (List.Nodup.getElem_inj_iff hnd).1 he
  exact (idx_inj ht' ht this).symm

theorem comb_false [dk : DecidableEq (Fin k)] {lt : List (Fin k)} {A B Y : Finset (Fin k)} {a f : ℕ}
    (hnd : lt.Nodup) (hH : ∀ x ∈ lt, x ∈ B \ A) (hlen : (a+1)*(f+1) ≤ lt.length)
    (hcard : (Y \ A).card ≤ f) {i : ℕ} (hi : i < a+1) : ∃ x ∈ grp lt f i, x ∉ Y := by
  by_contra hc
  push_neg at hc
  have hsub : (grp lt f i).toFinset ⊆ Y \ A := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_sdiff.2 ⟨hc x hx, (Finset.mem_sdiff.1 (hH x (grp_sub hx))).2⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (grp_nodup hnd f i), grp_length hlen hi] at this
  omega

theorem comb_true [dk : DecidableEq (Fin k)] {lt : List (Fin k)} {A B Y : Finset (Fin k)} {a f : ℕ}
    (hnd : lt.Nodup) (hH : ∀ x ∈ lt, x ∈ B \ A) (hlen : (a+1)*(f+1) ≤ lt.length)
    (hcard : (B \ Y).card ≤ a) : ∃ i, i < a+1 ∧ ∀ x ∈ grp lt f i, x ∈ Y := by
  by_contra hc
  push_neg at hc
  have hpos : 0 < lt.length := by
    have : 0 < (a+1)*(f+1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos f)
    omega
  haveI : Inhabited (Fin k) := ⟨lt[0]⟩
  choose! φ hφ1 hφ2 using hc
  have := Finset.card_le_card_of_injOn (s := Finset.range (a+1)) (t := B \ Y) φ
    (by
      intro i hi
      have hi' : i < a+1 := by simpa using hi
      have hm := hH _ (grp_sub (hφ1 i hi'))
      exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hm).1, hφ2 i hi'⟩)
    (by
      intro i hi i' hi' he
      have h1 : i < a+1 := by simpa using hi
      have h2 : i' < a+1 := by simpa using hi'
      have hx := hφ1 i h1
      have hx' := hφ1 i' h2
      rw [he] at hx
      exact grp_disj hnd hx hx')
  rw [Finset.card_range] at this
  omega

def groupsN (lt : List (Fin k)) (a f : ℕ) : List (List ℕ) :=
  (List.range (a+1)).map (fun i => (grp lt f i).map Fin.val)

def mainC (lt : List (Fin k)) (a f : ℕ) : Circuit :=
  withOutput (bt GateOp.or (k+2) (Nat.clog 2 (a+1))
      (seqB (k+2) (Nat.clog 2 (f+1)) emptyCircuit (groupsN lt a f)).1
      (seqB (k+2) (Nat.clog 2 (f+1)) emptyCircuit (groupsN lt a f)).2).1
    (bt GateOp.or (k+2) (Nat.clog 2 (a+1))
      (seqB (k+2) (Nat.clog 2 (f+1)) emptyCircuit (groupsN lt a f)).1
      (seqB (k+2) (Nat.clog 2 (f+1)) emptyCircuit (groupsN lt a f)).2).2

theorem mainC_spec [dk : DecidableEq (Fin k)] {lt : List (Fin k)} {a f : ℕ}
    (hlen : (a+1)*(f+1) ≤ lt.length) (c e : ℕ) :
    FanInTwo (mainC lt a f) ∧ ReadsBack (k+2) (mainC lt a f) ∧
    (mainC lt a f).output < k+2+(mainC lt a f).size ∧ notCount (mainC lt a f) = 0 ∧
    (∀ Y : Finset (Fin k), valX (mainC lt a f) (mainC lt a f).output Y = true ↔
      ∃ i, i < a+1 ∧ ∀ x ∈ grp lt f i, x ∈ Y) ∧
    delayX k c e (mainC lt a f) ≤ c * Nat.clog 2 (f+1) + e * Nat.clog 2 (a+1) := by
  have hb : (1:ℕ) < 2 := by norm_num
  have hG : ∀ G ∈ groupsN lt a f, G ≠ [] ∧ G.length ≤ 2^(Nat.clog 2 (f+1)) ∧
      ∀ j ∈ G, j < (k+2) + emptyCircuit.size := by
    intro G hG
    simp only [groupsN, List.mem_map, List.mem_range] at hG
    obtain ⟨i, hi, rfl⟩ := hG
    have hl := grp_length hlen hi
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have := congrArg List.length he
      simp [hl] at this
    · rw [List.length_map, hl]
      exact Nat.le_pow_clog hb _
    · intro j hj
      simp only [List.mem_map] at hj
      obtain ⟨x, _, rfl⟩ := hj
      have := x.isLt
      show x.val < k + 2 + 0
      omega
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ :=
    seqB_spec (k+2) (Nat.clog 2 (f+1)) (groupsN lt a f) emptyCircuit hG
  unfold mainC
  set S := seqB (k+2) (Nat.clog 2 (f+1)) emptyCircuit (groupsN lt a f) with hS
  have hlenS : S.2.length = a+1 := by rw [m3]; simp [groupsN]
  have hneS : S.2 ≠ [] := by
    intro he
    rw [he] at hlenS
    simp at hlenS
  have hle2 : S.2.length ≤ 2^(Nat.clog 2 (a+1)) := by rw [hlenS]; exact Nat.le_pow_clog hb _
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ :=
    bt_spec GateOp.or (Or.inr rfl) (k+2) (Nat.clog 2 (a+1)) S.1 S.2 hneS hle2 m4
  set T := bt GateOp.or (k+2) (Nat.clog 2 (a+1)) S.1 S.2 with hT
  refine ⟨t4 (m5 emptyCircuit_fanInTwo), t5 (m6 (emptyCircuit_readsBack _)), t3, ?_, ?_, ?_⟩
  · show notCount T.1 = 0
    rw [t6, m7]
    rfl
  · intro Y
    have bo : BinForm GateOp.or Fval false (fun x y => x || y) := by
      unfold BinForm
      intro W a b
      simp [Fval, GateOp.eval]
    have ba : BinForm GateOp.and Fval false (fun x y => x && y) := by
      unfold BinForm
      intro W a b
      simp [Fval, GateOp.eval]
    have e1 : valX (withOutput T.1 T.2) (withOutput T.1 T.2).output Y =
        semC Fval (inpX Y) false T.1 T.2 := rfl
    rw [e1, t7 Bool Fval (inpX Y) false _ (inpX_length Y) bo, tfold_any _ _ _ hneS hle2,
      List.any_eq_true]
    obtain ⟨d1, d2⟩ := m8 Bool Fval (inpX Y) false _ (inpX_length Y) ba
    have hgrp : ∀ G ∈ groupsN lt a f, tfold (fun x y => x && y) (semC Fval (inpX Y) false emptyCircuit)
        (Nat.clog 2 (f+1)) G = G.all (fun j => (inpX Y).getD j false) := by
      intro G hG'
      obtain ⟨x1, x2, _⟩ := hG G hG'
      rw [tfold_all _ _ _ x1 x2]
      rfl
    constructor
    · rintro ⟨o, ho, hv⟩
      obtain ⟨G, hG', he⟩ := d1 o ho
      rw [he, hgrp G hG'] at hv
      simp only [groupsN, List.mem_map, List.mem_range] at hG'
      obtain ⟨i, hi, rfl⟩ := hG'
      refine ⟨i, hi, ?_⟩
      intro x hx
      have h5 : (inpX Y).getD x.val false = true := List.all_eq_true.1 hv x.val (List.mem_map.2 ⟨x, hx, rfl⟩)
      rw [inpX_fin] at h5
      exact of_decide_eq_true h5
    · rintro ⟨i, hi, hall⟩
      have hG' : (grp lt f i).map Fin.val ∈ groupsN lt a f := by
        simp only [groupsN, List.mem_map, List.mem_range]
        exact ⟨i, hi, rfl⟩
      obtain ⟨o, ho, he⟩ := d2 _ hG'
      refine ⟨o, ho, ?_⟩
      rw [he, hgrp _ hG', List.all_eq_true]
      intro j hj
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
      show (inpX Y).getD x.val false = true
      rw [inpX_fin]
      exact decide_eq_true (hall x hx)
  · have bat : BinForm GateOp.and (Ftime c e) 0 (fun x y => max x y + c) := by
      unfold BinForm
      intro W a b
      rw [Ftime_and _ _ _ _ rfl]
      simp
    have bot : BinForm GateOp.or (Ftime c e) 0 (fun x y => max x y + e) := by
      unfold BinForm
      intro W a b
      rw [Ftime_or _ _ _ _ rfl]
      simp
    have e1 : delayX k c e (withOutput T.1 T.2) = semC (Ftime c e) (List.replicate (k+2) 0) 0 T.1 T.2 := rfl
    rw [e1, t7 ℕ (Ftime c e) _ 0 _ (by simp) bot]
    obtain ⟨d1, _⟩ := m8 ℕ (Ftime c e) (List.replicate (k+2) 0) 0 _ (by simp) bat
    have hb1 : ∀ o ∈ S.2, semC (Ftime c e) (List.replicate (k+2) 0) 0 S.1 o ≤ Nat.clog 2 (f+1) * c := by
      intro o ho
      obtain ⟨G, hG', he⟩ := d1 o ho
      rw [he]
      obtain ⟨x1, _, _⟩ := hG G hG'
      have := tfold_le c (Nat.clog 2 (f+1)) G (semC (Ftime c e) (List.replicate (k+2) 0) 0 emptyCircuit) 0 x1
        (fun j _ => by
          rw [semC_empty, List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> simp)
      simpa using this
    have h3 := tfold_le e (Nat.clog 2 (a+1)) S.2 _ _ hneS hb1
    have h4 : Nat.clog 2 (f+1) * c + Nat.clog 2 (a+1) * e = c * Nat.clog 2 (f+1) + e * Nat.clog 2 (a+1) := by
      ring
    omega

end Final

section Count

variable {k : ℕ}

abbrev Lf (k : ℕ) := Finset (Finset (Fin k)) × Finset (Finset (Fin k)) × Fin k

def Dir (l : Lf k) : Prop := ∀ a ∈ l.1, ∀ j, j ∉ a → insert j a ∈ l.2.1 → j = l.2.2

def Cov (A B : Finset (Finset (Fin k))) (L : List (Lf k)) : Prop :=
  ∀ a ∈ A, ∀ j, j ∉ a → insert j a ∈ B → ∃ l ∈ L, a ∈ l.1 ∧ insert j a ∈ l.2.1

def area (l : Lf k) : ℕ := l.1.card * l.2.1.card

def Good (t : ℕ) (A B : Finset (Finset (Fin k))) : Prop :=
  ∃ L : List (Lf k), L.length ≤ 2^t ∧ (∀ l ∈ L, Dir l) ∧ Cov A B L ∧ (L.map area).sum ≤ A.card * B.card

def edges (l : Lf k) : Finset (Finset (Fin k) × Fin k) :=
  (l.1 ×ˢ (Finset.univ : Finset (Fin k))).filter (fun x => x.2 ∉ x.1 ∧ insert x.2 x.1 ∈ l.2.1)

theorem edges_le_left (l : Lf k) (h : Dir l) : (edges l).card ≤ l.1.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact (Finset.mem_product.1 hx'.1).1
  · intro x hx y hy hxy
    simp only [edges, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hx hy
    have e1 := h x.1 hx.1.1 x.2 hx.2.1 hx.2.2
    have e2 := h y.1 hy.1.1 y.2 hy.2.1 hy.2.2
    exact Prod.ext hxy (e1.trans e2.symm)

theorem edges_le_right (l : Lf k) (h : Dir l) : (edges l).card ≤ l.2.1.card := by
  apply Finset.card_le_card_of_injOn (fun x => insert x.2 x.1)
  · intro x hx
    have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact hx'.2.2
  · intro x hx y hy hxy
    simp only [edges, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hx hy
    have e1 := h x.1 hx.1.1 x.2 hx.2.1 hx.2.2
    have e2 := h y.1 hy.1.1 y.2 hy.2.1 hy.2.2
    have h2 : x.2 = y.2 := e1.trans e2.symm
    have h1 : x.1 = y.1 := by
      have := congrArg (fun s => Finset.erase s x.2) hxy
      simp only at this
      rw [Finset.erase_insert hx.2.1, h2, Finset.erase_insert hy.2.1] at this
      exact this
    exact Prod.ext h1 h2

theorem edges_sq (l : Lf k) (h : Dir l) : (edges l).card ^ 2 ≤ area l := by
  rw [sq]
  exact Nat.mul_le_mul (edges_le_left l h) (edges_le_right l h)

theorem card_le_list_sum {β γ : Type} [DecidableEq β] (L : List γ) (F : γ → Finset β) :
    ∀ s : Finset β, (∀ x ∈ s, ∃ l ∈ L, x ∈ F l) → s.card ≤ (L.map (fun l => (F l).card)).sum := by
  induction L with
  | nil =>
    intro s hs
    have : s = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by
      obtain ⟨l, hl, _⟩ := hs x hx
      simp at hl)
    simp [this]
  | cons l L ih =>
    intro s hs
    have e := Finset.card_filter_add_card_filter_not (s := s) (fun x => x ∈ F l)
    have a1 : (s.filter (fun x => x ∈ F l)).card ≤ (F l).card :=
      Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)
    have a2 := ih (s.filter (fun x => x ∉ F l)) (fun x hx => by
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨l', hl', hx'⟩ := hs x hx1
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact absurd hx' hx2
      · exact ⟨l', hl', hx'⟩)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem numeric (N P E m c0 : ℕ) (e : Fin N → ℕ) (dir : Fin N → Fin k) (W : Finset (Fin k))
    (hN : N ≤ P) (h2 : P * (∑ i, e i ^ 2) ≤ E ^ 2) (hE : E = m * c0) (hc0 : 0 < c0) (hm : 0 < m)
    (hW : W.card = m) (hdirj : ∀ j ∈ W, c0 ≤ ∑ i, if dir i = j then e i else 0)
    (hS1 : E ≤ ∑ i, e i) (hndvd : ¬ m ∣ P) : False := by
  have key : ∀ i, P * e i = E := by
    have hsq : ∑ i, (((P : ℤ) * e i - E) ^ 2) =
        (P : ℤ)^2 * (∑ i, ((e i : ℤ) ^ 2)) - 2 * P * E * (∑ i, (e i : ℤ)) + N * (E : ℤ)^2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro i _; ring
    have h2' : (P : ℤ) * (∑ i, ((e i : ℤ) ^ 2)) ≤ (E : ℤ) ^ 2 := by exact_mod_cast h2
    have hS1' : (E : ℤ) ≤ ∑ i, (e i : ℤ) := by exact_mod_cast hS1
    have hN' : (N : ℤ) ≤ P := by exact_mod_cast hN
    have hP0 : (0 : ℤ) ≤ P := by positivity
    have hE0 : (0 : ℤ) ≤ E := by positivity
    have hle : ∑ i, (((P : ℤ) * e i - E) ^ 2) ≤ 0 := by
      rw [hsq]
      have t1 : (P : ℤ)^2 * (∑ i, ((e i : ℤ) ^ 2)) ≤ P * E^2 := by
        have := mul_le_mul_of_nonneg_left h2' hP0
        nlinarith
      have t2 : 2 * (P : ℤ) * E * E ≤ 2 * P * E * (∑ i, (e i : ℤ)) := by
        have : (0:ℤ) ≤ 2 * P * E := by positivity
        exact mul_le_mul_of_nonneg_left hS1' this
      have t3 : (N : ℤ) * E^2 ≤ P * E^2 := mul_le_mul_of_nonneg_right hN' (by positivity)
      nlinarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (((P : ℤ) * e i - E)))).1
      (le_antisymm hle (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
    intro i
    have := hz i (Finset.mem_univ _)
    have : ((P : ℤ) * e i - E) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have : (P : ℤ) * e i = E := by linarith
    exact_mod_cast this
  have hNj : ∀ j ∈ W, P + 1 ≤ (Finset.univ.filter (fun i => dir i = j)).card * m := by
    intro j hj
    have h1 := hdirj j hj
    have h3 : P * c0 ≤ (Finset.univ.filter (fun i => dir i = j)).card * m * c0 := by
      calc P * c0 ≤ P * ∑ i, (if dir i = j then e i else 0) := Nat.mul_le_mul_left _ h1
        _ = ∑ i, (if dir i = j then E else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs
          · exact key i
          · simp
        _ = (Finset.univ.filter (fun i => dir i = j)).card * m * c0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hE]
          ring
    have h4 : P ≤ (Finset.univ.filter (fun i => dir i = j)).card * m :=
      Nat.le_of_mul_le_mul_right h3 hc0
    rcases Nat.lt_or_ge P ((Finset.univ.filter (fun i => dir i = j)).card * m) with h5 | h5
    · omega
    · exfalso
      apply hndvd
      exact ⟨(Finset.univ.filter (fun i => dir i = j)).card, by
        have : P = (Finset.univ.filter (fun i => dir i = j)).card * m := le_antisymm h4 h5
        rw [this]; ring⟩
  have hsumN : ∑ j ∈ W, (Finset.univ.filter (fun i => dir i = j)).card ≤ N := by
    have : ∑ j ∈ W, (Finset.univ.filter (fun i => dir i = j)).card =
        (Finset.univ.filter (fun i => dir i ∈ W)).card := by
      rw [Finset.card_eq_sum_ones (Finset.univ.filter (fun i => dir i ∈ W))]
      rw [Finset.sum_filter]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq]
    rw [this]
    calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = N := by simp
  have hlow : W.card * (P + 1) ≤ ∑ j ∈ W, (Finset.univ.filter (fun i => dir i = j)).card * m := by
    rw [mul_comm]
    have := Finset.sum_le_sum (s := W) (fun j hj => hNj j hj)
    simpa [Finset.sum_const, mul_comm] using this
  rw [← Finset.sum_mul] at hlow
  rw [hW] at hlow
  have : m * (P + 1) ≤ N * m := le_trans hlow (Nat.mul_le_mul_right _ hsumN)
  nlinarith

end Count

section CountMain

variable {k : ℕ}

theorem erase_sub_iff (W a : Finset (Fin k)) (j : Fin k) : a ⊆ W.erase j ↔ a ⊆ W ∧ j ∉ a := by
  constructor
  · intro h
    refine ⟨fun x hx => Finset.mem_of_mem_erase (h hx), fun hj => ?_⟩
    have := h hj
    simp at this
  · rintro ⟨h1, h2⟩ x hx
    rw [Finset.mem_erase]
    exact ⟨fun e => h2 (e ▸ hx), h1 hx⟩

theorem count_main (W : Finset (Fin k)) (p q d : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hW : W.card = p + q - 1) (hd : 2^d = p*q) (hndvd : ¬ (p+q-1) ∣ p*q)
    (hG : Good d (W.powersetCard (p-1)) (W.powersetCard p)) : False := by
  obtain ⟨L, hlen, hdir, hcov, hsum⟩ := hG
  obtain ⟨a', rfl⟩ : ∃ a', p = a' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', q = b' + 1 := ⟨q - 1, by omega⟩
  have hW' : W.card = a' + b' + 1 := by omega
  simp only [Nat.add_sub_cancel] at hsum hcov
  set A0 := W.powersetCard a' with hA0
  set B0 := W.powersetCard (a'+1) with hB0
  have fact : ∀ a ∈ A0, ∀ j, (j ∉ a ∧ insert j a ∈ B0) ↔ j ∈ W \ a := by
    intro a ha j
    rw [hA0, Finset.mem_powersetCard] at ha
    rw [hB0, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.insert_subset_iff]
    constructor
    · rintro ⟨h1, ⟨h2, _⟩, _⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ⟨h1, ha.1⟩, ?_⟩
      rw [Finset.card_insert_of_notMem h2, ha.2]
  set Ed := (A0 ×ˢ (Finset.univ : Finset (Fin k))).filter
    (fun x => x.2 ∉ x.1 ∧ insert x.2 x.1 ∈ B0) with hEd
  have hEdc : Ed.card = A0.card * (b'+1) := by
    rw [hEd, Finset.card_filter, Finset.sum_product]
    apply Finset.sum_const_nat
    intro a ha
    rw [← Finset.card_filter]
    have e1 : (Finset.univ.filter fun j => j ∉ a ∧ insert j a ∈ B0) = W \ a := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fact a ha j
    rw [e1]
    have hs : a ⊆ W := (Finset.mem_powersetCard.1 ha).1
    have hc : a.card = a' := (Finset.mem_powersetCard.1 ha).2
    have := Finset.card_sdiff_add_card_eq_card hs
    omega
  have hEj : ∀ j ∈ W, (Ed.filter (fun x => x.2 = j)).card = Nat.choose (a'+b') a' := by
    intro j hj
    have e1 : Ed.filter (fun x => x.2 = j) = ((W.erase j).powersetCard a') ×ˢ {j} := by
      ext ⟨a, j'⟩
      simp only [hEd, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_singleton, Finset.mem_powersetCard, erase_sub_iff]
      constructor
      · rintro ⟨⟨ha, h1, _⟩, rfl⟩
        rw [hA0, Finset.mem_powersetCard] at ha
        exact ⟨⟨⟨ha.1, h1⟩, ha.2⟩, rfl⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩
        have ha : a ∈ A0 := by rw [hA0, Finset.mem_powersetCard]; exact ⟨h1, h3⟩
        exact ⟨⟨ha, (fact a ha j').2 (Finset.mem_sdiff.2 ⟨hj, h2⟩)⟩, rfl⟩
    rw [e1, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_powersetCard,
      Finset.card_erase_of_mem hj, hW']
    rfl
  have hA0c : A0.card = Nat.choose (a'+b'+1) a' := by rw [hA0, Finset.card_powersetCard, hW']
  have hB0c : B0.card = Nat.choose (a'+b'+1) (a'+1) := by rw [hB0, Finset.card_powersetCard, hW']
  have id1 : A0.card * (b'+1) = (a'+b'+1) * Nat.choose (a'+b') a' := by
    have := Nat.add_one_mul_choose_eq (a'+b') b'
    rw [hA0c, Nat.choose_symm_of_eq_add (show a'+b'+1 = a' + (b'+1) by omega)]
    rw [show Nat.choose (a'+b') a' = Nat.choose (a'+b') b' from Nat.choose_symm_add]
    simpa [Nat.succ_eq_add_one] using this.symm
  have id2 : B0.card * (a'+1) = (a'+b'+1) * Nat.choose (a'+b') a' := by
    have := Nat.add_one_mul_choose_eq (a'+b') a'
    rw [hB0c]
    simpa [Nat.succ_eq_add_one] using this.symm

  have hdirb : ∀ j, (Ed.filter (fun x => x.2 = j)).card ≤
      (L.map (fun l => if l.2.2 = j then (edges l).card else 0)).sum := by
    intro j
    have := card_le_list_sum L (fun l => if l.2.2 = j then edges l else ∅)
      (Ed.filter (fun x => x.2 = j)) (by
        intro x hx
        simp only [hEd, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hx
        obtain ⟨⟨hx1, hx2, hx3⟩, hx4⟩ := hx
        obtain ⟨l, hl, h1, h2⟩ := hcov x.1 hx1 x.2 hx2 hx3
        have h5 := hdir l hl x.1 h1 x.2 hx2 h2
        refine ⟨l, hl, ?_⟩
        rw [if_pos (h5.symm.trans hx4)]
        simp only [edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨h1, hx2, h2⟩)
    refine le_trans this (le_of_eq ?_)
    congr 1
    apply List.map_congr_left
    intro l _
    split_ifs <;> simp
  have hsq : (L.map (fun l => (edges l).card ^ 2)).sum ≤ A0.card * B0.card :=
    le_trans (List.sum_le_sum (fun l hl => edges_sq l (hdir l hl))) hsum

  have c1 : ∀ f : Lf k → ℕ, (L.map f).sum = ∑ i : Fin L.length, f L[i.1] :=
    fun f => (Fin.sum_univ_fun_getElem L f).symm
  rw [c1] at hsq
  have hS1 : Ed.card ≤ ∑ i : Fin L.length, (edges L[i.1]).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    calc _ ≤ ∑ j, ∑ i : Fin L.length, (if L[i.1].2.2 = j then (edges L[i.1]).card else 0) := by
          apply Finset.sum_le_sum
          intro j _
          have := hdirb j
          rw [c1] at this
          exact this
      _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          simp
  apply numeric L.length ((a'+1)*(b'+1)) Ed.card (a'+b'+1) (Nat.choose (a'+b') a')
    (fun i => (edges L[i.1]).card) (fun i => L[i.1].2.2) W
  · rw [← hd]; exact hlen
  · have : (a'+1)*(b'+1) * (A0.card * B0.card) = Ed.card ^ 2 := by
      have e2 : Ed.card = B0.card * (a'+1) := by rw [hEdc, id1, id2]
      have e3 : Ed.card ^ 2 = (A0.card * (b'+1)) * (B0.card * (a'+1)) := by
        rw [sq]; nth_rewrite 1 [hEdc]; rw [← e2]
      rw [e3]; ring
    rw [← this]
    exact Nat.mul_le_mul_left _ hsq
  · rw [hEdc, id1]
  · exact Nat.choose_pos (by omega)
  · omega
  · exact hW'
  · intro j hj
    have := hdirb j
    rw [c1, hEj j hj] at this
    exact this
  · exact hS1
  · have : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
    rw [this] at hndvd
    exact hndvd

end CountMain

section Induct

variable {k : ℕ}

def Sep (f : Finset (Fin k) → Bool) (A B : Finset (Finset (Fin k))) : Prop :=
  ∃ c, (∀ a ∈ A, f a = c) ∧ (∀ b ∈ B, f b = !c)

theorem sep_of {f f' : Finset (Fin k) → Bool} {A B : Finset (Finset (Fin k))}
    (h : ∀ T, f T = f' T) (hs : Sep f A B) : Sep f' A B := by
  obtain ⟨c, h1, h2⟩ := hs
  exact ⟨c, fun a ha => (h a).symm.trans (h1 a ha), fun b hb => (h b).symm.trans (h2 b hb)⟩

theorem sep_not {f : Finset (Fin k) → Bool} {A B : Finset (Finset (Fin k))}
    (hs : Sep (fun T => !f T) A B) : Sep f A B := by
  obtain ⟨c, h1, h2⟩ := hs
  refine ⟨!c, fun a ha => ?_, fun b hb => ?_⟩
  · have := h1 a ha; cases c <;> cases h : f a <;> simp_all
  · have := h2 b hb; cases c <;> cases h : f b <;> simp_all

theorem good_empty {t : ℕ} {A B : Finset (Finset (Fin k))} (h : ∀ a ∈ A, ∀ b ∈ B, False) :
    Good t A B :=
  ⟨[], by simp, by simp, fun a ha _ _ hb => (h a ha _ hb).elim, by simp⟩

theorem good_const {t : ℕ} {A B : Finset (Finset (Fin k))} (f : Finset (Fin k) → Bool) (c0 : Bool)
    (hf : ∀ T, f T = c0) (hs : Sep f A B) : Good t A B := by
  obtain ⟨c, h1, h2⟩ := hs
  apply good_empty
  intro a ha b hb
  have e1 := h1 a ha
  have e2 := h2 b hb
  rw [hf] at e1 e2
  revert e1 e2
  cases c <;> cases c0 <;> simp

theorem good_mono {t t' : ℕ} {A B : Finset (Finset (Fin k))} (h : Good t A B) (ht : t ≤ t') :
    Good t' A B := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  exact ⟨L, le_trans h1 (Nat.pow_le_pow_right (by norm_num) ht), h2, h3, h4⟩

theorem good_leaf {t : ℕ} {A B : Finset (Finset (Fin k))} (f : Finset (Fin k) → Bool) (j : Fin k)
    (hf : ∀ T j', j' ∉ T → f (insert j' T) ≠ f T → j' = j) (hs : Sep f A B) : Good t A B := by
  obtain ⟨c, h1, h2⟩ := hs
  refine ⟨[(A, B, j)], by simpa using Nat.one_le_two_pow, ?_, ?_, by simp [area]⟩
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst hl
    intro a ha j' hj' hb
    apply hf a j' hj'
    rw [h1 a ha, h2 _ hb]
    cases c <;> simp
  · intro a ha j' _ hb
    exact ⟨(A, B, j), by simp, ha, hb⟩

theorem good_splitA {t1 t2 : ℕ} {A B : Finset (Finset (Fin k))} (P : Finset (Fin k) → Prop)
    [DecidablePred P] (h1 : Good t1 (A.filter P) B) (h2 : Good t2 (A.filter (fun a => ¬ P a)) B) :
    Good (max t1 t2 + 1) A B := by
  obtain ⟨L1, a1, b1, c1, d1⟩ := h1
  obtain ⟨L2, a2, b2, c2, d2⟩ := h2
  refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_left t1 t2)
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_right t1 t2)
    omega
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact b1 l h
    · exact b2 l h
  · intro a ha j hj hb
    by_cases hP : P a
    · obtain ⟨l, hl, x⟩ := c1 a (Finset.mem_filter.2 ⟨ha, hP⟩) j hj hb
      exact ⟨l, List.mem_append_left _ hl, x⟩
    · obtain ⟨l, hl, x⟩ := c2 a (Finset.mem_filter.2 ⟨ha, hP⟩) j hj hb
      exact ⟨l, List.mem_append_right _ hl, x⟩
  · rw [List.map_append, List.sum_append]
    have e := Finset.card_filter_add_card_filter_not (s := A) P
    calc _ ≤ (A.filter P).card * B.card + (A.filter (fun a => ¬ P a)).card * B.card :=
          Nat.add_le_add d1 d2
      _ = A.card * B.card := by rw [← Nat.add_mul, e]

theorem good_splitB {t1 t2 : ℕ} {A B : Finset (Finset (Fin k))} (P : Finset (Fin k) → Prop)
    [DecidablePred P] (h1 : Good t1 A (B.filter P)) (h2 : Good t2 A (B.filter (fun a => ¬ P a))) :
    Good (max t1 t2 + 1) A B := by
  obtain ⟨L1, a1, b1, c1, d1⟩ := h1
  obtain ⟨L2, a2, b2, c2, d2⟩ := h2
  refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_left t1 t2)
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_right t1 t2)
    omega
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact b1 l h
    · exact b2 l h
  · intro a ha j hj hb
    by_cases hP : P (insert j a)
    · obtain ⟨l, hl, x⟩ := c1 a ha j hj (Finset.mem_filter.2 ⟨hb, hP⟩)
      exact ⟨l, List.mem_append_left _ hl, x⟩
    · obtain ⟨l, hl, x⟩ := c2 a ha j hj (Finset.mem_filter.2 ⟨hb, hP⟩)
      exact ⟨l, List.mem_append_right _ hl, x⟩
  · rw [List.map_append, List.sum_append]
    have e := Finset.card_filter_add_card_filter_not (s := B) P
    calc _ ≤ A.card * (B.filter P).card + A.card * (B.filter (fun a => ¬ P a)).card :=
          Nat.add_le_add d1 d2
      _ = A.card * B.card := by rw [← Nat.mul_add, e]

theorem good_gate (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (v : ℕ → Finset (Fin k) → Bool) (τ : ℕ → ℕ)
    (hIH : ∀ i ∈ g.inputs, ∀ A B, Sep (v i) A B → Good (τ i) A B)
    (W : List ℕ) (hW : ∀ i ∈ g.inputs, W.getD i 0 = τ i)
    (A B : Finset (Finset (Fin k)))
    (hs : Sep (fun T => g.op.eval (g.inputs.map fun i => v i T)) A B) :
    Good (Ftime 1 1 W g) A B := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases ins with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, rest⟩⟩⟩
  · exact good_const _ (op.eval []) (fun T => rfl) hs
  · have t1 := hW i1 (by simp)
    have t1' : W[i1]?.getD 0 = τ i1 := by simpa [List.getD_eq_getElem?_getD] using t1
    have IH1 := hIH i1 (by simp)
    rcases hop with rfl | rfl | rfl
    · have e : Ftime 1 1 W ⟨GateOp.and, [i1]⟩ = τ i1 + 1 := by simp [Ftime, t1, t1']
      rw [e]
      exact good_mono (IH1 A B (sep_of (fun T => by simp [GateOp.eval]) hs)) (by omega)
    · have e : Ftime 1 1 W ⟨GateOp.or, [i1]⟩ = τ i1 + 1 := by simp [Ftime, t1, t1']
      rw [e]
      exact good_mono (IH1 A B (sep_of (fun T => by simp [GateOp.eval]) hs)) (by omega)
    · have e : Ftime 1 1 W ⟨GateOp.not, [i1]⟩ = τ i1 := by simp [Ftime, t1, t1']
      rw [e]
      exact IH1 A B (sep_not (sep_of (fun T => by simp [GateOp.eval]) hs))
  · have t1 := hW i1 (by simp)
    have t1' : W[i1]?.getD 0 = τ i1 := by simpa [List.getD_eq_getElem?_getD] using t1
    have t2 := hW i2 (by simp)
    have t2' : W[i2]?.getD 0 = τ i2 := by simpa [List.getD_eq_getElem?_getD] using t2
    have IH1 := hIH i1 (by simp)
    have IH2 := hIH i2 (by simp)
    rcases hop with rfl | rfl | rfl
    · have e : Ftime 1 1 W ⟨GateOp.and, [i1, i2]⟩ = max (τ i1) (τ i2) + 1 := by simp [Ftime, t1, t2, t1', t2']
      rw [e]
      obtain ⟨c, h1, h2⟩ := hs
      simp only [List.map_cons, List.map_nil, GateOp.eval] at h1 h2
      cases c
      · apply good_splitA (fun a => v i1 a = false)
        · apply IH1
          refine ⟨false, fun a ha => (Finset.mem_filter.1 ha).2, fun b hb => ?_⟩
          have := h2 b hb; simp_all
        · apply IH2
          refine ⟨false, fun a ha => ?_, fun b hb => ?_⟩
          · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
            have := h1 a ha1; simp_all
          · have := h2 b hb; simp_all
      · apply good_splitB (fun b => v i1 b = false)
        · apply IH1
          refine ⟨true, fun a ha => ?_, fun b hb => (Finset.mem_filter.1 hb).2⟩
          have := h1 a ha; simp_all
        · apply IH2
          refine ⟨true, fun a ha => ?_, fun b hb => ?_⟩
          · have := h1 a ha; simp_all
          · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
            have := h2 b hb1; simp_all
    · have e : Ftime 1 1 W ⟨GateOp.or, [i1, i2]⟩ = max (τ i1) (τ i2) + 1 := by simp [Ftime, t1, t2, t1', t2']
      rw [e]
      obtain ⟨c, h1, h2⟩ := hs
      simp only [List.map_cons, List.map_nil, GateOp.eval] at h1 h2
      cases c
      · apply good_splitB (fun b => v i1 b = true)
        · apply IH1
          refine ⟨false, fun a ha => ?_, fun b hb => (Finset.mem_filter.1 hb).2⟩
          have := h1 a ha; simp_all
        · apply IH2
          refine ⟨false, fun a ha => ?_, fun b hb => ?_⟩
          · have := h1 a ha; simp_all
          · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
            have := h2 b hb1; simp_all
      · apply good_splitA (fun a => v i1 a = true)
        · apply IH1
          refine ⟨true, fun a ha => (Finset.mem_filter.1 ha).2, fun b hb => ?_⟩
          have := h2 b hb; simp_all
        · apply IH2
          refine ⟨true, fun a ha => ?_, fun b hb => ?_⟩
          · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
            have := h1 a ha1; simp_all
          · have := h2 b hb; simp_all
    · have e : Ftime 1 1 W ⟨GateOp.not, [i1, i2]⟩ = τ i1 := by simp [Ftime, t1, t1']
      rw [e]
      exact IH1 A B (sep_not (sep_of (fun T => by simp [GateOp.eval]) hs))
  · simp at hlen

noncomputable def tmW (D : Circuit) (k w : ℕ) : ℕ := (sfold (Ftime 1 1) (List.replicate (k+2) 0) D.gates).getD w 0

theorem wire_good (D : Circuit) (hf : FanInTwo D) (hr : ReadsBack (k+2) D) (X : Finset (Fin k)) :
    ∀ w A B, Sep (fun T => valX D w (X ∪ T)) A B → Good (tmW D k w) A B := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro A B hs
  by_cases hw : w < k
  · apply good_leaf _ ⟨w, hw⟩ _ hs
    intro T j' hj' hne
    have e : ∀ Y : Finset (Fin k), valX D w Y = decide ((⟨w, hw⟩ : Fin k) ∈ Y) := by
      intro Y
      show value D (inpX Y) w = _
      rw [value_input _ _ (by rw [inpX_length]; omega), inpX_lt]
    rw [e, e] at hne
    by_contra hc
    apply hne
    have : (⟨w, hw⟩ : Fin k) ≠ j' := fun h => hc h.symm
    simp [Finset.mem_union, Finset.mem_insert, this]
  by_cases hw2 : w < k + 2
  · apply good_const _ (decide (w = k+1)) _ hs
    intro T
    show value D (inpX (X ∪ T)) w = _
    rw [value_input _ _ (by rw [inpX_length]; omega)]
    rcases (show w = k ∨ w = k+1 by omega) with rfl | rfl
    · rw [inpX_k]; simp
    · rw [inpX_k1]; simp
  by_cases hm : w - (k+2) < D.gates.length
  · obtain ⟨m, rfl⟩ : ∃ m, w = (k+2) + m := ⟨w - (k+2), by omega⟩
    have hm' : m < D.gates.length := by omega
    have hreads : ∀ m' (hm : m' < D.gates.length), ∀ j ∈ D.gates[m'].inputs, j < (k+2) + m' :=
      reads_get hr
    have hval : ∀ T, valX D (k+2+m) (X ∪ T) = Fval (D.wires (inpX (X ∪ T))) D.gates[m] := by
      intro T
      unfold valX
      rw [wires_sfold]
      have := sfold_gate Fval false Fval_loc (inpX (X ∪ T)) D.gates
        (by intro m' hm'' j hj; rw [inpX_length]; exact hreads m' hm'' j hj) m hm'
      rw [inpX_length] at this
      exact this
    have htm : tmW D k (k+2+m) =
        Ftime 1 1 (sfold (Ftime 1 1) (List.replicate (k+2) 0) D.gates) D.gates[m] := by
      unfold tmW
      have := sfold_gate (Ftime 1 1) 0 (Ftime_loc 1 1) (List.replicate (k+2) 0) D.gates
        (by intro m' hm'' j hj; simp only [List.length_replicate]; exact hreads m' hm'' j hj) m hm'
      simpa using this
    rw [htm]
    obtain ⟨hop, hl⟩ := hf _ (List.getElem_mem hm')
    apply good_gate D.gates[m] hop hl (fun i T => valX D i (X ∪ T)) (tmW D k)
    · intro i hi A' B' hs'
      exact ih i (hreads m hm' i hi) A' B' hs'
    · intro i _
      rfl
    · refine sep_of ?_ hs
      intro T
      rw [hval]
      rfl
  · apply good_const _ false _ hs
    intro T
    unfold valX
    rw [wires_sfold]
    exact sfold_beyond _ _ _ _ (by rw [inpX_length]; omega)

theorem fast_contra (D : Circuit) (hf : FanInTwo D) (hr : ReadsBack (k+2) D)
    (X W : Finset (Fin k)) (p q d : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hW : W.card = p + q - 1)
    (hd : 2^d = p*q) (hndvd : ¬ (p+q-1) ∣ p*q) (hdel : delayX k 1 1 D ≤ d)
    (h0 : ∀ T ∈ W.powersetCard (p-1), valX D D.output (X ∪ T) = false)
    (h1 : ∀ T ∈ W.powersetCard p, valX D D.output (X ∪ T) = true) : False :=
  count_main W p q d hp hq hW hd hndvd
    (good_mono (wire_good D hf hr X D.output _ _ ⟨false, h0, h1⟩) hdel)

end Induct

section Parts

variable {k : ℕ}

theorem union_facts (X X' T : Finset (Fin k)) (hXX : X ⊆ X') (hT : T ⊆ X' \ X) :
    (X ∪ T) \ X = T ∧ X \ (X ∪ T) = ∅ ∧ (X ∪ T) \ X' = ∅ ∧ X' \ (X ∪ T) = (X' \ X) \ T := by
  have h1 : ∀ x ∈ T, x ∈ X' ∧ x ∉ X := fun x hx => Finset.mem_sdiff.1 (hT hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h
      exact ⟨Or.inr h, (h1 x h).2⟩
  · exact Finset.sdiff_eq_empty_iff_subset.2 Finset.subset_union_left
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty, iff_false, not_and,
      not_not]
    rintro (h | h)
    · exact hXX h
    · exact (h1 x h).1
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto

theorem edge_lower [dk : DecidableEq (Fin k)] (C : Circuit) (hf : FanInTwo C)
    (hr : ReadsBack (k+2) C) (X X' : Finset (Fin k)) (hXX : X ⊆ X') (p q : ℕ) (hp : 1 ≤ p)
    (hq : 1 ≤ q)
    (h0 : ∀ Y, (Y \ X).card < p → (X \ Y).card < q → valX C C.output Y = false)
    (h1 : ∀ Y, (Y \ X').card < p → (X' \ Y).card < q → valX C C.output Y = true) :
    p + q - 1 ≤ (X' \ X).card ∧
      (∀ d, delayX k 1 1 C ≤ d → 2^d = p*q → ¬ (p+q-1) ∣ p*q → p + q ≤ (X' \ X).card) := by
  obtain rfl : dk = instDecidableEqFin k := Subsingleton.elim _ _
  have Hf : ∀ T ⊆ X' \ X, T.card < p → valX C C.output (X ∪ T) = false := by
    intro T hT hc
    obtain ⟨e1, e2, _, _⟩ := union_facts X X' T hXX hT
    exact h0 _ (by rw [e1]; exact hc) (by rw [e2]; simp; omega)
  have Ht : ∀ T ⊆ X' \ X, ((X' \ X) \ T).card < q → valX C C.output (X ∪ T) = true := by
    intro T hT hc
    obtain ⟨_, _, e3, e4⟩ := union_facts X X' T hXX hT
    exact h1 _ (by rw [e3]; simp; omega) (by rw [e4]; exact hc)
  have partA : p + q - 1 ≤ (X' \ X).card := by
    by_contra hcon
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show min (p-1) (X' \ X).card ≤ (X' \ X).card
      from min_le_right _ _)
    have a1 := Hf T hT (by omega)
    have hd := Finset.card_sdiff_add_card_eq_card hT
    have a2 := Ht T hT (by omega)
    rw [a1] at a2
    exact Bool.false_ne_true a2
  refine ⟨partA, ?_⟩
  intro d hdel hd hndvd
  by_contra hcon
  have hW : (X' \ X).card = p + q - 1 := by omega
  apply fast_contra C hf hr X (X' \ X) p q d hp hq hW hd hndvd hdel
  · intro T hT
    obtain ⟨hT1, hT2⟩ := Finset.mem_powersetCard.1 hT
    exact Hf T hT1 (by omega)
  · intro T hT
    obtain ⟨hT1, hT2⟩ := Finset.mem_powersetCard.1 hT
    have := Finset.card_sdiff_add_card_eq_card hT1
    exact Ht T hT1 (by omega)

theorem ndvd_pow (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) : ¬ (2^u + 2^v - 1) ∣ 2^u * 2^v := by
  intro h
  have hu' : 2 ≤ 2^u := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^u := Nat.pow_le_pow_right (by norm_num) hu
  have hv' : 2 ≤ 2^v := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) hv
  have hodd : Odd (2^u + 2^v - 1) := by
    obtain ⟨a, ha⟩ : ∃ a, 2^u = 2 * a := ⟨2^(u-1), by rw [← pow_succ']; congr 1; omega⟩
    obtain ⟨b, hb⟩ : ∃ b, 2^v = 2 * b := ⟨2^(v-1), by rw [← pow_succ']; congr 1; omega⟩
    exact ⟨a + b - 1, by omega⟩
  have hcop : Nat.Coprime (2^u + 2^v - 1) 2 := Nat.coprime_two_right.2 hodd
  rw [← pow_add] at h
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right (u+v) hcop) h
  omega

theorem chain_sum {n : ℕ} [dn : DecidableEq (Fin n)] [dk : DecidableEq (Fin k)]
    (R : Fin n → Fin n → Prop) (hrefl : ∀ i, R i i)
    (htrans : ∀ i j l, R i j → R j l → R i l) (hanti : ∀ i j, R i j → R j i → i = j)
    (g : Finset (Fin n) → Finset (Fin k)) (w : Fin n → ℕ)
    (hmono : ∀ A B : Finset (Fin n), (∀ i j, j ∈ A → R i j → i ∈ A) → (∀ i j, j ∈ B → R i j → i ∈ B) →
      A ⊆ B → g A ⊆ g B)
    (hedge : ∀ i (A : Finset (Fin n)), (∀ i j, j ∈ A → R i j → i ∈ A) → i ∉ A →
      (∀ i' j, j ∈ insert i A → R i' j → i' ∈ insert i A) → w i ≤ (g (insert i A) \ g A).card) :
    ∀ A : Finset (Fin n), (∀ i j, j ∈ A → R i j → i ∈ A) → ∑ i ∈ A, w i ≤ (g A).card := by
  obtain rfl : dn = instDecidableEqFin n := Subsingleton.elim _ _
  obtain rfl : dk = instDecidableEqFin k := Subsingleton.elim _ _
  classical
  intro A
  induction hA : A.card generalizing A with
  | zero =>
    intro _
    rw [Finset.card_eq_zero] at hA
    simp [hA]
  | succ c ih =>
    intro hid
    have hne : A.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image A (fun i => (A.filter (fun j => R i j)).card) hne
    have hmax : ∀ j ∈ A, R i j → j = i := by
      intro j hj hij
      by_contra hji
      have hsub : A.filter (fun l => R j l) ⊂ A.filter (fun l => R i l) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i, Finset.mem_filter.2 ⟨hi, ?_⟩, ?_⟩
          · exact hrefl i
          · intro h
            exact hji (hanti j i (Finset.mem_filter.1 h).2 hij)
        · intro l hl
          obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
          exact Finset.mem_filter.2 ⟨hl1, htrans i j l hij hl2⟩
      have := Finset.card_lt_card hsub
      have := hmin j hj
      omega
    have hid' : ∀ x y, y ∈ A.erase i → R x y → x ∈ A.erase i := by
      intro x y hy hxy
      obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 hy
      refine Finset.mem_erase.2 ⟨?_, hid x y hy2 hxy⟩
      rintro rfl
      exact hy1 (hmax y hy2 hxy)
    have hins : insert i (A.erase i) = A := Finset.insert_erase hi
    have IH := ih (A.erase i) (by rw [Finset.card_erase_of_mem hi]; omega) hid'
    have hE := hedge i (A.erase i) hid' (Finset.notMem_erase i A) (by rw [hins]; exact hid)
    rw [hins] at hE
    have hsub : g (A.erase i) ⊆ g A := hmono _ _ hid' hid (Finset.erase_subset i A)
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [← Finset.add_sum_erase A w hi]
    omega

theorem grp_flatten {α : Type} (f : ℕ) : ∀ (Ls : List (List α)), (∀ l ∈ Ls, l.length = f+1) →
    ∀ i (hi : i < Ls.length), (Ls.flatten.drop (i*(f+1))).take (f+1) = Ls[i]
  | [], _, i, hi => by simp at hi
  | l :: Ls, h, 0, _ => by
    simp only [List.flatten_cons, zero_mul, List.drop_zero, List.getElem_cons_zero]
    exact List.take_left' (h l (by simp))
  | l :: Ls, h, i+1, hi => by
    simp only [List.flatten_cons, List.getElem_cons_succ]
    have hl := h l (by simp)
    rw [show (i+1)*(f+1) = l.length + i*(f+1) by rw [hl]; ring, ← List.drop_drop,
      List.drop_left]
    exact grp_flatten f Ls (fun l' hl' => h l' (by simp [hl'])) i (by simp at hi; omega)

theorem build_S [dk : DecidableEq (Fin k)] (B : Finset (Fin k)) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hB : B.card = p*q) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (k+2) C ∧ C.output < k+2+C.size ∧
      delayX k 1 1 C ≤ Nat.clog 2 p + Nat.clog 2 q ∧
      ∀ Z Y : Finset (Fin k), (B ⊆ Z → (Z \ Y).card < q → valX C C.output Y = true) ∧
        (Disjoint B Z → (Y \ Z).card < p → valX C C.output Y = false) := by
  obtain rfl : dk = instDecidableEqFin k := Subsingleton.elim _ _
  have hnd := B.nodup_toList
  have hlen : (q-1+1)*(p-1+1) ≤ B.toList.length := by
    rw [Finset.length_toList, hB, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq, mul_comm]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := mainC_spec hlen 1 1
  refine ⟨mainC B.toList (q-1) (p-1), s1, s2, s3, ?_, ?_⟩
  · simp only [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq, one_mul] at s6
    exact s6
  · intro Z Y
    constructor
    · intro hBZ hc
      apply (s5 Y).2
      apply comb_true (A := ∅) (B := B) hnd (fun x hx => by simpa using hx) hlen
      have : (B \ Y).card ≤ (Z \ Y).card := Finset.card_le_card (Finset.sdiff_subset_sdiff hBZ le_rfl)
      omega
    · intro hBZ hc
      cases hv : valX (mainC B.toList (q-1) (p-1)) (mainC B.toList (q-1) (p-1)).output Y with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨i, hi, hall⟩ := (s5 Y).1 hv
        obtain ⟨x, hx, hxY⟩ := comb_false (A := Z) (B := Finset.univ) hnd
          (fun x hx => Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
            Finset.disjoint_left.1 hBZ (Finset.mem_toList.1 hx)⟩) hlen (by
              show (Y \ Z).card ≤ p - 1
              omega) hi
        exact hxY (hall x hx)

theorem build_T [dk : DecidableEq (Fin k)] (B : Finset (Fin k)) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hB : B.card = p+q-1) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (k+2) C ∧ C.output < k+2+C.size ∧
      ∀ Z Y : Finset (Fin k), (B ⊆ Z → (Z \ Y).card < q → valX C C.output Y = true) ∧
        (Disjoint B Z → (Y \ Z).card < p → valX C C.output Y = false) := by
  obtain rfl : dk = instDecidableEqFin k := Subsingleton.elim _ _
  set Ts := (B.powersetCard p).toList with hTs
  set Ls := Ts.map Finset.toList with hLsd
  have hLs : ∀ l ∈ Ls, l.length = (p-1)+1 := by
    intro l hl
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hl
    rw [Finset.length_toList]
    have := (Finset.mem_powersetCard.1 (Finset.mem_toList.1 hT)).2
    omega
  have hN : 1 ≤ Ts.length := by
    rw [hTs, Finset.length_toList, Finset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  have hlt : Ls.flatten.length = Ts.length * p := by
    rw [List.length_flatten]
    have : Ls.map List.length = Ts.map (fun _ => p) := by
      rw [hLsd, List.map_map]
      apply List.map_congr_left
      intro T hT
      simp only [Function.comp_apply, Finset.length_toList]
      exact (Finset.mem_powersetCard.1 (Finset.mem_toList.1 hT)).2
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul]
  have hlen : (Ts.length - 1 + 1) * (p-1+1) ≤ Ls.flatten.length := by
    rw [hlt, Nat.sub_add_cancel hN, Nat.sub_add_cancel hp]
  have hgrp : ∀ i (hi : i < Ts.length), grp Ls.flatten (p-1) i = (Ts[i]).toList := by
    intro i hi
    unfold grp
    rw [grp_flatten (p-1) Ls hLs i (by simpa [hLsd] using hi)]
    simp [hLsd]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := mainC_spec hlen 1 1
  refine ⟨mainC Ls.flatten (Ts.length - 1) (p-1), s1, s2, s3, ?_⟩
  intro Z Y
  constructor
  · intro hBZ hc
    apply (s5 Y).2
    have hc1 : (B \ Y).card < q :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.sdiff_subset_sdiff hBZ le_rfl)) hc
    have hc2 : p ≤ (B ∩ Y).card := by
      have := Finset.card_sdiff_add_card_inter B Y
      omega
    obtain ⟨T, hTs', hTc⟩ := Finset.exists_subset_card_eq hc2
    have hTmem : T ∈ Ts := Finset.mem_toList.2
      (Finset.mem_powersetCard.2 ⟨hTs'.trans Finset.inter_subset_left, hTc⟩)
    obtain ⟨i, hi, hTi⟩ := List.mem_iff_getElem.1 hTmem
    refine ⟨i, by omega, ?_⟩
    rw [hgrp i hi, hTi]
    intro x hx
    exact (Finset.mem_inter.1 (hTs' (Finset.mem_toList.1 hx))).2
  · intro hBZ hc
    cases hv : valX (mainC Ls.flatten (Ts.length - 1) (p-1))
        (mainC Ls.flatten (Ts.length - 1) (p-1)).output Y with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨i, hi, hall⟩ := (s5 Y).1 hv
      have hi' : i < Ts.length := by omega
      rw [hgrp i hi'] at hall
      have hT := Finset.mem_powersetCard.1 (Finset.mem_toList.1 (List.getElem_mem hi'))
      have hsub : Ts[i] ⊆ Y \ Z := fun x hx => Finset.mem_sdiff.2
        ⟨hall x (Finset.mem_toList.2 hx), Finset.disjoint_left.1 hBZ (hT.1 hx)⟩
      have := Finset.card_le_card hsub
      omega

end Parts
end PEqualNP.Outside.L_lib_1456

theorem PEqualNP.Outside.L_lib_1456 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (k : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (k+2) D ∧ D.output < k+2+D.size
let run := fun {k : Nat} (D : PEqualNP.CircuitLowerBounds.Circuit) (Y : Finset (Fin k)) =>
  ((D.wires (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false,true])).getD D.output false)
let delay := fun (k c e : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  let times := D.gates.foldl (fun (ts : List Nat) g =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      else mx+(if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then c else e)]) (List.replicate (k+2) 0)
  times.getD D.output 0
∀ (n k : Nat) (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) (u v : Fin n → Nat),
  (∀ i, R i i) → (∀ i j l, R i j → R j l → R i l) → (∀ i j, R i j → R j i → i=j) →
  let ideal := fun (A : Finset (Fin n)) => ∀ i j, j ∈ A → R i j → i ∈ A
  let p := fun i => 2^(u i)
  let q := fun i => 2^(v i)
  let mono := fun (g : Finset (Fin n) → Finset (Fin k)) => ∀ A B, ideal A → ideal B → A ⊆ B → g A ⊆ g B
  let recovers := fun (g : Finset (Fin n) → Finset (Fin k)) (D : Fin n → PEqualNP.CircuitLowerBounds.Circuit) =>
    (∀ i, valid k (D i)) ∧ ∀ A, ideal A → ∀ Y i, (Y \ g A).card < p i → (g A \ Y).card < q i →
      run (D i) Y=decide (i ∈ A)
  (∀ i ∈ S, 0 < u i ∧ 0 < v i) →
  let fast := fun (D : Fin n → PEqualNP.CircuitLowerBounds.Circuit) => ∀ i ∈ S, delay k 1 1 (D i) ≤ u i+v i
  let fit := ∃ g D, mono g ∧ recovers g D ∧ fast D
  let baseWidth := Finset.univ.sum (fun i => p i+q i-1)
  (∀ g D, mono g → recovers g D → fast D →
    ∀ i ∈ S, ∀ A, ideal A → i ∉ A → ideal (insert i A) →
      p i+q i ≤ (g (insert i A) \ g A).card) ∧
  (fit → baseWidth+S.card ≤ k) ∧
  (Finset.univ.sum (fun i => if i ∈ S then p i*q i else p i+q i-1) ≤ k → fit) ∧
  ((∀ i ∈ S, u i=1 ∧ v i=1) → (fit ↔ baseWidth+S.card ≤ k)) := by
  intro valid run delay n k R S u v hrefl htrans hanti ideal p q mono recovers hpos fast fit baseWidth
  letI dK : DecidableEq (Fin k) := fun a b => Classical.propDecidable (a = b)
  letI dN : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hrun : ∀ (D : PEqualNP.CircuitLowerBounds.Circuit) (Y : Finset (Fin k)), run D Y =
      @PEqualNP.Outside.L_lib_1456.valX k _ D D.output Y := by
    intro D Y
    simp only [run, PEqualNP.Outside.L_lib_1456.valX, PEqualNP.Outside.L_lib_1456.inpX]
    congr
    funext j
    exact decide_eq_decide.mpr Iff.rfl
  have hp1 : ∀ i, 1 ≤ p i := fun i => Nat.one_le_two_pow
  have hq1 : ∀ i, 1 ≤ q i := fun i => Nat.one_le_two_pow
  have edge : ∀ g D, mono g → recovers g D → ∀ i A, ideal A → i ∉ A → ideal (insert i A) →
      p i + q i - 1 ≤ (g (insert i A) \ g A).card ∧
      (∀ d, delay k 1 1 (D i) ≤ d → 2^d = p i * q i → ¬ (p i + q i - 1) ∣ p i * q i →
        p i + q i ≤ (g (insert i A) \ g A).card) := by
    intro g D hmono hrec i A hA hiA hA'
    obtain ⟨hval, hr⟩ := hrec
    obtain ⟨hf, hrb, _⟩ := hval i
    exact @PEqualNP.Outside.L_lib_1456.edge_lower k _
      (D i) hf hrb (g A) (g (insert i A)) (hmono _ _ hA hA' (Finset.subset_insert _ _))
      (p i) (q i) (hp1 i) (hq1 i)
      (fun Y h1 h2 => by rw [← hrun, hr A hA Y i h1 h2]; simp [hiA])
      (fun Y h1 h2 => by
        rw [← hrun, hr _ hA' Y i h1 h2]; simp)
  have part1 : ∀ g D, mono g → recovers g D → fast D →
      ∀ i ∈ S, ∀ A, ideal A → i ∉ A → ideal (insert i A) → p i + q i ≤ (g (insert i A) \ g A).card := by
    intro g D hm hr hfast i hi A hA hiA hA'
    obtain ⟨u1, v1⟩ := hpos i hi
    exact (edge g D hm hr i A hA hiA hA').2 (u i + v i) (hfast i hi) (by simp [p, q, pow_add])
      (PEqualNP.Outside.L_lib_1456.ndvd_pow _ _ u1 v1)
  have part2 : fit → baseWidth + S.card ≤ k := by
    rintro ⟨g, D, hm, hr, hfast⟩
    have hc := @PEqualNP.Outside.L_lib_1456.chain_sum k n _ _ R hrefl htrans hanti g
      (fun i => p i + q i - 1 + if i ∈ S then 1 else 0) hm
      (by
        intro i A hA hiA hA'
        have e := edge g D hm hr i A hA hiA hA'
        by_cases hiS : i ∈ S
        · rw [if_pos hiS]
          have := part1 g D hm hr hfast i hiS A hA hiA hA'
          calc p i + q i - 1 + 1 = p i + q i := by have := hp1 i; omega
            _ ≤ _ := this
        · rw [if_neg hiS]
          calc p i + q i - 1 + 0 = p i + q i - 1 := by omega
            _ ≤ _ := e.1)
      Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hk : (g Finset.univ).card ≤ k := by
      have := Finset.card_le_univ (g Finset.univ)
      simpa using this
    have hs : (∑ i, (p i + q i - 1 + if i ∈ S then 1 else 0)) = baseWidth + S.card := by
      rw [Finset.sum_add_distrib]
      simp [baseWidth]
    omega
  have part3 : (∑ i, @ite ℕ (i ∈ S) (Classical.propDecidable (i ∈ S)) (p i * q i) (p i + q i - 1)) ≤ k → fit := by
    intro hk
    let w : Fin n → ℕ := fun i => if i ∈ S then p i * q i else p i + q i - 1
    have hcard : Fintype.card (Σ i : Fin n, Fin (w i)) ≤ Fintype.card (Fin k) := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      convert hk using 3
    obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hinj : ∀ i, Function.Injective (fun x : Fin (w i) => φ ⟨i, x⟩) := by
      intro i x y h
      exact eq_of_heq (Sigma.mk.inj_iff.1 (φ.injective h)).2
    let B : Fin n → Finset (Fin k) := fun i => (Finset.univ : Finset (Fin (w i))).map ⟨_, hinj i⟩
    have hBc : ∀ i, (B i).card = w i := by intro i; simp [B]
    have hdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i') := by
      intro i i' hii
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [B, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx hx'
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, hb⟩ := hx'
      have := congrArg Sigma.fst (φ.injective hb)
      exact hii this.symm
    have hC : ∀ i, ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (k+2) C ∧ C.output < k+2+C.size ∧
        (i ∈ S → delay k 1 1 C ≤ u i + v i) ∧
        ∀ Z Y : Finset (Fin k), (B i ⊆ Z → (Z \ Y).card < q i →
          @PEqualNP.Outside.L_lib_1456.valX k _ C C.output Y = true) ∧
          (Disjoint (B i) Z → (Y \ Z).card < p i →
          @PEqualNP.Outside.L_lib_1456.valX k _ C C.output Y = false) := by
      intro i
      by_cases hiS : i ∈ S
      · obtain ⟨C, c1, c2, c3, c4, c5⟩ := @PEqualNP.Outside.L_lib_1456.build_S k
          _ (B i) (p i) (q i) (hp1 i) (hq1 i)
          (by rw [hBc]; simp [w, hiS])
        refine ⟨C, c1, c2, c3, fun _ => ?_, c5⟩
        have e1 : Nat.clog 2 (p i) = u i := Nat.clog_pow 2 (u i) (by norm_num)
        have e2 : Nat.clog 2 (q i) = v i := Nat.clog_pow 2 (v i) (by norm_num)
        rw [e1, e2] at c4
        exact c4
      · obtain ⟨C, c1, c2, c3, c5⟩ := @PEqualNP.Outside.L_lib_1456.build_T k
          _ (B i) (p i) (q i) (hp1 i) (hq1 i)
          (by rw [hBc]; simp [w, hiS])
        exact ⟨C, c1, c2, c3, fun h => absurd h hiS, c5⟩
    choose D hD1 hD2 hD3 hD4 hD5 using hC
    refine ⟨fun A => A.biUnion B, D, ?_, ⟨fun i => ⟨hD1 i, hD2 i, hD3 i⟩, ?_⟩, ?_⟩
    · intro A A' _ _ h
      exact Finset.biUnion_subset_biUnion_of_subset_left B h
    · intro A hA Y i h1 h2
      rw [hrun]
      by_cases hiA : i ∈ A
      · rw [(hD5 i (A.biUnion B) Y).1 (Finset.subset_biUnion_of_mem B hiA) h2]
        simp [hiA]
      · have hd : Disjoint (B i) (A.biUnion B) := by
          rw [Finset.disjoint_biUnion_right]
          intro i' hi'
          exact hdisj i i' (fun h => hiA (h ▸ hi'))
        rw [(hD5 i (A.biUnion B) Y).2 hd h1]
        simp [hiA]
    · intro i hi
      exact hD4 i hi
  refine ⟨part1, part2, part3, ?_⟩
  intro h11
  have hsum : (∑ i, @ite ℕ (i ∈ S) (Classical.propDecidable (i ∈ S)) (p i * q i) (p i + q i - 1)) = baseWidth + S.card := by
    have : ∀ i, (@ite ℕ (i ∈ S) (Classical.propDecidable (i ∈ S)) (p i * q i) (p i + q i - 1)) = p i + q i - 1 + if i ∈ S then 1 else 0 := by
      intro i
      by_cases hiS : i ∈ S
      · obtain ⟨e1, e2⟩ := h11 i hiS
        simp [hiS, p, q, e1, e2]
      · simp [hiS]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
    simp [baseWidth]
  exact ⟨part2, fun h => part3 (by rw [hsum]; exact h)⟩
