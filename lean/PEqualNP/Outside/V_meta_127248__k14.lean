import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127248__k14

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def full64 : Nat := 18446744073709551615

def varTabs : List Nat :=
  [12297829382473034410, 14757395258967641292, 17361641481138401520,
   18374966859414961920, 18446462603027742720, 18446744069414584320]

def minComp (mask x : Nat) : Nat :=
  let nx := x ^^^ mask
  if x < nx then x else nx

def normZ (u : Bool) (Z w : Nat) : Nat :=
  let wz := w &&& Z
  if u then minComp Z wz else wz

def trivW (_u : Bool) (Z w : Nat) : Bool :=
  let wz := w &&& Z
  wz == 0 || wz == Z

def opsCount (u : Bool) : Nat :=
  if u then 4 else 2

def opU (u : Bool) (d a b : Nat) : Nat :=
  if d = 0 then a &&& b
  else if d = 1 then a ||| b
  else if !u then 0
  else if d = 2 then a &&& (b ^^^ full64)
  else (a ^^^ full64) &&& b

def flipOp (u : Bool) (d : Nat) : Nat :=
  if !u then d else if d = 2 then 3 else if d = 3 then 2 else d

def stepVal (u : Bool) (Z d a b : Nat) : Nat :=
  normZ u Z (opU u d a b)

def pairFail (u : Bool) (S : List Nat) (p q : Nat) : Bool :=
  if u then S.all (fun w => w.testBit p == w.testBit q)
  else S.all (fun w => !(w.testBit p) || w.testBit q)

def fOf (T : Nat) (x : Fin 6 → Bool) : Bool :=
  T.testBit (PEqualNP.MetaComplexity.tableIndex x)

def row6 (p : Nat) (i : Fin 6) : Bool :=
  (varTabs.getD i.val 0).testBit p

set_option maxHeartbeats 0 in
lemma row6_ti : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (row6 p) = p.val := by
  decide +kernel

lemma full64_tb (p : Nat) (hp : p < 64) : full64.testBit p = true := by
  have hf : ∀ q : Fin 64, full64.testBit q.val = true := by decide +kernel
  exact hf ⟨p, hp⟩

lemma full64_eq : full64 = 2 ^ 64 - 1 := rfl

lemma zero_lt64 : (0 : Nat) < 2 ^ 64 := by decide

lemma testBit_and_full {a p : Nat} (hp : p < 64) : (a &&& full64).testBit p = a.testBit p := by
  rw [Nat.testBit_and, full64_tb p hp, Bool.and_true]

lemma testBit_xor_full {a p : Nat} (hp : p < 64) : (a ^^^ full64).testBit p = !(a.testBit p) := by
  rw [Nat.testBit_xor, full64_tb p hp]
  cases a.testBit p <;> rfl

lemma getD_varTabs_lt (i : Nat) : varTabs.getD i 0 < 2 ^ 64 := by
  have : ∀ j : Fin 7, varTabs.getD j.val 0 < 2 ^ 64 := by decide +kernel
  rcases Nat.lt_or_ge i 7 with h | h
  · exact this ⟨i, h⟩
  · have : varTabs.getD i 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none (by simp [varTabs]; omega : varTabs.length ≤ i)]
    rw [this]; exact zero_lt64

def evalGateNat (g : Gate) (ws : List Nat) : Nat :=
  match g.op with
  | GateOp.and => g.inputs.foldl (fun acc j => acc &&& ws.getD j 0) full64
  | GateOp.or => g.inputs.foldl (fun acc j => acc ||| ws.getD j 0) 0
  | GateOp.not =>
    match g.inputs with
    | [] => full64
    | j :: _ => (ws.getD j 0) ^^^ full64
  | _ => 0

def evalWiresNat (gs : List Gate) (init : List Nat) : List Nat :=
  gs.foldl (fun ws g => ws ++ [evalGateNat g ws]) init

lemma foldl_and_eq_all (l : List Bool) (b : Bool) :
    l.foldl (· && ·) b = (b && l.all id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.all_cons, id_eq, ih, Bool.and_assoc]

lemma foldl_or_eq_any (l : List Bool) (b : Bool) :
    l.foldl (· || ·) b = (b || l.any id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.any_cons, id_eq, ih, Bool.or_assoc]

lemma evalGateNat_bit (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (ws : List Nat) (p : Nat) (hp : p < 64) :
    (evalGateNat g ws).testBit p = g.op.eval (g.inputs.map fun j => (ws.getD j 0).testBit p) := by
  rcases hg with h | h | h
  · unfold evalGateNat GateOp.eval; rw [h]
    suffices ∀ (xs : List Nat) (acc : Nat) (b : Bool), acc.testBit p = b →
        (xs.foldl (fun a j => a &&& ws.getD j 0) acc).testBit p =
          (xs.map (fun j => (ws.getD j 0).testBit p)).foldl (· && ·) b by
      have hfin := this g.inputs full64 true (full64_tb p hp)
      rw [hfin, foldl_and_eq_all, Bool.true_and]
    intro xs
    induction xs with
    | nil => intro acc b hb; exact hb
    | cons j js ih =>
      intro acc b hb
      simp only [List.foldl_cons, List.map_cons]
      apply ih
      rw [Nat.testBit_and, hb]
  · unfold evalGateNat GateOp.eval; rw [h]
    suffices ∀ (xs : List Nat) (acc : Nat) (b : Bool), acc.testBit p = b →
        (xs.foldl (fun a j => a ||| ws.getD j 0) acc).testBit p =
          (xs.map (fun j => (ws.getD j 0).testBit p)).foldl (· || ·) b by
      have hfin := this g.inputs 0 false (Nat.zero_testBit p)
      rw [hfin, foldl_or_eq_any, Bool.false_or]
    intro xs
    induction xs with
    | nil => intro acc b hb; exact hb
    | cons j js ih =>
      intro acc b hb
      simp only [List.foldl_cons, List.map_cons]
      apply ih
      rw [Nat.testBit_or, hb]
  · simp only [Set.mem_singleton_iff] at h
    unfold evalGateNat GateOp.eval; rw [h]
    cases g.inputs with
    | nil => simp [full64_tb p hp]
    | cons j _ => simp [testBit_xor_full hp]

lemma evalWiresNat_bit (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (init : List Nat) (p : Nat) (hp : p < 64) :
    (evalWiresNat gs init).map (fun w => w.testBit p) =
      Circuit.wires ⟨gs, 0⟩ (init.map (fun w => w.testBit p)) := by
  unfold evalWiresNat Circuit.wires
  dsimp only
  suffices ∀ (initW : List Nat),
      (gs.foldl (fun ws g => ws ++ [evalGateNat g ws]) initW).map (fun w => w.testBit p) =
        gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (initW.map (fun w => w.testBit p)) from this init
  induction gs with
  | nil => intro initW; rfl
  | cons g rest ih =>
    intro initW
    have hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) := hgs g (by simp)
    have hrest : ∀ g' ∈ rest, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun g' hg' => hgs g' (by simp [hg'])
    simp only [List.foldl_cons]
    have hstep : (initW ++ [evalGateNat g initW]).map (fun w => w.testBit p) =
        initW.map (fun w => w.testBit p) ++
          [g.op.eval (g.inputs.map fun i => (initW.map (fun w => w.testBit p)).getD i false)] := by
      simp only [List.map_append, List.map_singleton, evalGateNat_bit g hg initW p hp]
      congr 1; congr 1; congr 1
      apply List.map_congr_left
      intro i _
      cases hnone : initW[i]? with
      | none =>
        have hlen : initW.length ≤ i := List.getElem?_eq_none_iff.mp hnone
        have hlen2 : (initW.map (fun w => w.testBit p)).length ≤ i := by simpa using hlen
        simp [List.getD, hnone, Nat.zero_testBit, List.getElem?_eq_none_iff.mpr hlen2]
      | some w => simp [List.getD, hnone]
    rw [ih hrest (initW ++ [evalGateNat g initW]), hstep]

lemma evalWiresNat_getD_bit (C : Circuit) (hC : FanInTwo C) (init : List Nat) (i p : Nat) (hp : p < 64) :
    ((evalWiresNat C.gates init).getD i 0).testBit p =
      (C.wires (init.map (fun w => w.testBit p))).getD i false := by
  have hmap := evalWiresNat_bit C.gates (fun g hg => (hC g hg).1) init p hp
  have heq := congrArg (fun l => l.getD i false) hmap
  unfold Circuit.wires at heq ⊢
  rw [← heq]
  cases hget : (evalWiresNat C.gates init)[i]? with
  | none =>
    have hlen : (evalWiresNat C.gates init).length ≤ i := List.getElem?_eq_none_iff.mp hget
    simp [List.getD, hget, List.getElem?_eq_none_iff.mpr hlen, Nat.zero_testBit]
  | some w => simp [List.getD, hget]

def isNotG (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

lemma mono_ops (gs : List Gate) (hgs : FanInTwo ⟨gs, 0⟩) (hno : ∀ g ∈ gs, isNotG g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (hgs g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have hn := hno g hg
    simp [isNotG, h] at hn

lemma gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (_hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
      g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp]
    intro ha _ j hj rfl
    exact hle j (ha _ j hj rfl)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨_, ⟨j, hj, rfl⟩, hb⟩
    exact ⟨b.getD j false, ⟨j, hj, rfl⟩, hle j hb⟩

lemma getD_append_last (xs : List Bool) (v : Bool) : (xs ++ [v]).getD xs.length false = v := by
  simp [List.getD]

lemma getD_append_gt (xs : List Bool) (v : Bool) {j : Nat} (hj : xs.length < j) :
    (xs ++ [v]).getD j false = false := by
  have hj2 : (xs ++ [v]).length ≤ j := by simp; omega
  simp [List.getD, List.getElem?_eq_none hj2]

lemma wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) (k : Nat) :
    ((⟨gs, k⟩ : Circuit).wires a).getD k false = true →
      ((⟨gs, k⟩ : Circuit).wires b).getD k false = true := by
  suffices ∀ (xs ys : List Bool), xs.length = ys.length →
      (∀ i, xs.getD i false = true → ys.getD i false = true) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) xs).getD i false = true →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) ys).getD i false = true from
    this a b hlen hle k
  induction gs with
  | nil => intro xs ys _ hxy i hi; exact hxy i hi
  | cons g rest ih =>
    intro xs ys hxy hlxy i hi
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := hgs g (by simp)
    have hrest : ∀ g' ∈ rest, g'.op = GateOp.and ∨ g'.op = GateOp.or := fun g' hg' => hgs g' (by simp [hg'])
    simp only [List.foldl_cons] at hi ⊢
    apply ih hrest (xs ++ [g.op.eval (g.inputs.map fun j => xs.getD j false)])
      (ys ++ [g.op.eval (g.inputs.map fun j => ys.getD j false)])
    · simp [hxy]
    · intro j hj
      rcases Nat.lt_or_ge j xs.length with hlt | hge
      · have hy : j < ys.length := hxy ▸ hlt
        simp only [List.getD, List.getElem?_append_left hlt, List.getElem?_append_left hy] at hj ⊢
        exact hlxy j (by simpa [List.getD, List.getElem?_eq_getElem hlt] using hj)
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · rw [getD_append_last] at hj
          rw [hxy, getD_append_last]
          exact gate_mono g hg xs ys hxy hlxy hj
        · rw [getD_append_gt _ _ hgt] at hj
          exact Bool.noConfusion hj
    · exact hi

lemma le_inputs {p q : Nat} (hq : q < 64) (hle : p &&& q = p) (i : Nat) :
    (List.ofFn (row6 p)).getD i false = true → (List.ofFn (row6 q)).getD i false = true := by
  intro hi
  rcases Nat.lt_or_ge i 6 with h | h
  · simp only [List.getD, List.getElem?_ofFn, h, ↓reduceDIte, Option.getD_some, row6] at hi ⊢
    have hp : (varTabs.getD i 0).testBit p = true := hi
    have : ∀ j : Fin 6, ∀ a b : Fin 64, a.val &&& b.val = a.val →
        (varTabs.getD j.val 0).testBit a.val = true → (varTabs.getD j.val 0).testBit b.val = true := by
      decide +kernel
    rcases Nat.lt_or_ge p 64 with hp64 | hp64
    · exact this ⟨i, h⟩ ⟨p, hp64⟩ ⟨q, hq⟩ hle hp
    · exfalso
      have hr : (varTabs.getD i 0).testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (getD_varTabs_lt i) (Nat.pow_le_pow_right (by decide) hp64))
      rw [hr] at hp; exact Bool.noConfusion hp
  · simp only [List.getD, List.getElem?_ofFn, not_lt.mpr h, ↓reduceDIte, Option.getD_none] at hi
    exact Bool.noConfusion hi

lemma markov1_of_pair {C : Circuit} {tab p q : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x)
    (hp : p < 64) (hq : q < 64) (hle : p &&& q = p)
    (htp : tab.testBit p = true) (htq : tab.testBit q = false) :
    1 ≤ C.gates.countP isNotG := by
  by_contra h0
  have hcnt : C.gates.countP isNotG = 0 := by omega
  have hno : ∀ g ∈ C.gates, isNotG g = false := by
    intro g hg
    by_contra hc
    have : isNotG g = true := by cases h : isNotG g <;> simp_all
    have hpos : 0 < C.gates.countP isNotG := List.countP_pos_iff.mpr ⟨g, hg, this⟩
    omega
  have hp_eval : C.eval (List.ofFn (row6 p)) = true := by
    rw [computes (row6 p)]; unfold fOf; rw [row6_ti ⟨p, hp⟩]; exact htp
  have hq_eval : C.eval (List.ofFn (row6 q)) = false := by
    rw [computes (row6 q)]; unfold fOf; rw [row6_ti ⟨q, hq⟩]; exact htq
  have hlen : (List.ofFn (row6 p)).length = (List.ofFn (row6 q)).length := by simp
  have hm := wires_mono C.gates (mono_ops C.gates legal hno) (List.ofFn (row6 p)) (List.ofFn (row6 q))
    hlen (le_inputs hq hle) C.output hp_eval
  simp only [Circuit.eval] at hq_eval
  rw [hm] at hq_eval
  exact Bool.noConfusion hq_eval

lemma foldl_split_not (gs : List Gate) (h : gs.countP isNotG = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNotG g = true ∧
      (∀ q ∈ pre, isNotG q = false) ∧ (∀ q ∈ post, isNotG q = false) := by
  induction gs with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : isNotG x
    · rw [List.countP_cons, hx] at h; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h
      obtain ⟨pre, g, post, heq, hgn, hp, hq⟩ := ih h
      refine ⟨x :: pre, g, post, by rw [heq]; rfl, hgn, ?_, hq⟩
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hp y hy
    · rw [List.countP_cons, hx] at h; simp only [ite_true] at h
      have hz : xs.countP isNotG = 0 := by omega
      refine ⟨[], x, xs, rfl, hx, by simp, ?_⟩
      intro y hy
      by_contra hc
      have hy1 : isNotG y = true := by cases hn : isNotG y <;> simp_all
      have hpos : 0 < xs.countP isNotG := List.countP_pos_iff.mpr ⟨y, hy, hy1⟩
      omega

lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) a).length =
      a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g rest ih => simp only [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega

lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (heqv : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  rcases Nat.lt_or_ge i wa.length with hlt | hge
  · have hy : i < wb.length := hlen ▸ hlt
    simp only [List.getD, List.getElem?_append_left hlt, List.getElem?_append_left hy] at hi ⊢
    exact hle i (by simpa [List.getD, List.getElem?_eq_getElem hlt] using hi)
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · rw [getD_append_last] at hi
      rw [hlen, getD_append_last]
      exact heqv ▸ hi
    · rw [getD_append_gt _ _ hgt] at hi
      exact Bool.noConfusion hi

lemma not_eval_anti (g : Gate) (hg : isNotG g = true) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true)
    (h1 : g.op.eval (g.inputs.map fun i => wb.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => wa.getD i false) = true := by
  cases hgop : g.op <;> simp [isNotG, hgop] at hg
  cases hgi : g.inputs with
  | nil => simp [GateOp.eval, hgop, hgi]
  | cons j _ =>
    simp only [GateOp.eval, hgop, hgi, List.map_cons, List.headD_cons] at h1 ⊢
    cases hwa : wa.getD j false
    · rfl
    · have := hle j hwa
      rw [this] at h1
      exact Bool.noConfusion h1

lemma markov2_of_chain {C : Circuit} {tab p0 p1 p2 p3 : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x)
    (hp0 : p0 < 64) (hp1 : p1 < 64) (hp2 : p2 < 64) (hp3 : p3 < 64)
    (h01 : p0 &&& p1 = p0) (h12 : p1 &&& p2 = p1) (h23 : p2 &&& p3 = p2)
    (ht0 : tab.testBit p0 = true) (ht1 : tab.testBit p1 = false)
    (ht2 : tab.testBit p2 = true) (ht3 : tab.testBit p3 = false) :
    2 ≤ C.gates.countP isNotG := by
  by_contra hlt2
  rcases Nat.eq_or_lt_of_le (by omega : C.gates.countP isNotG ≤ 1) with h1 | h0
  · obtain ⟨pre, g, post, heq, hgn, hpre, hpost⟩ := foldl_split_not C.gates h1
    have hp_legal : FanInTwo ⟨pre, 0⟩ := fun q hq => legal q (by rw [heq]; simp [hq])
    have hq_legal : FanInTwo ⟨post, 0⟩ := fun q hq => legal q (by rw [heq]; simp [hq])
    let x := fun p => List.ofFn (row6 p)
    let preW := fun p => (⟨pre, 0⟩ : Circuit).wires (x p)
    let gval := fun p => g.op.eval (g.inputs.map fun i => (preW p).getD i false)
    have wsplit : ∀ p, C.wires (x p) =
        (⟨post, C.output⟩ : Circuit).wires (preW p ++ [gval p]) := by
      intro p
      simp only [Circuit.wires, heq, List.foldl_append, List.foldl_cons]
      rfl
    have eval_bit : ∀ (p : Nat), p < 64 → (C.wires (x p)).getD C.output false = tab.testBit p := by
      intro p hp
      have := computes (row6 p)
      unfold Circuit.eval fOf at this
      rw [row6_ti ⟨p, hp⟩] at this
      exact this
    have l01 : (preW p0).length = (preW p1).length := by dsimp only [preW, Circuit.wires]; rw [wires_len, wires_len]; simp [x]
    have l12 : (preW p1).length = (preW p2).length := by dsimp only [preW, Circuit.wires]; rw [wires_len, wires_len]; simp [x]
    have l23 : (preW p2).length = (preW p3).length := by dsimp only [preW, Circuit.wires]; rw [wires_len, wires_len]; simp [x]
    have mpre := mono_ops pre hp_legal hpre
    have mpost := mono_ops post hq_legal hpost
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      fun i hi => wires_mono pre mpre (x p0) (x p1) (by simp [x]) (le_inputs hp1 h01) i hi
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      fun i hi => wires_mono pre mpre (x p1) (x p2) (by simp [x]) (le_inputs hp2 h12) i hi
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      fun i hi => wires_mono pre mpre (x p2) (x p3) (by simp [x]) (le_inputs hp3 h23) i hi
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        cases h2 : gval p2
        · rfl
        · have := not_eval_anti g hgn hpre12 h2
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        cases h3 : gval p3
        · rfl
        · have := not_eval_anti g hgn hpre23 h3
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post mpost (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3])
          (by simp [l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgn hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post mpost (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1])
          (by simp [l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 := markov1_of_pair legal computes hp0 hp1 h01 ht0 ht1
    omega

lemma countP_split (gs : List Gate) :
    gs.countP (fun q => !isNotG q) + gs.countP isNotG = gs.length := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    cases hn : isNotG g <;> simp [List.countP_cons, hn, List.length_cons] <;> omega

def ValidProg (u : Bool) (Z : Nat) : List Nat → List (Nat × Nat × Nat) → Nat → Prop
  | S, [], T => T ∈ S
  | S, (a, b, d) :: rest, T =>
    a ∈ S ∧ b ∈ S ∧ d < opsCount u ∧ ValidProg u Z (stepVal u Z d a b :: S) rest T

def varsOf (u : Bool) (Z : Nat) : List Nat :=
  (varTabs.map (normZ u Z)).filter (fun w => !trivW u Z w)

def LowU (u : Bool) (Z tab L : Nat) : Prop :=
  ∀ (P : List (Nat × Nat × Nat)),
    ValidProg u Z (varsOf u Z) P (normZ u Z tab) → L ≤ P.length

lemma minComp_eq_or {m x : Nat} (hx : x &&& m = x) :
    minComp m x = x ∨ minComp m x = x ^^^ m := by
  unfold minComp
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma minComp_xor_self {m x : Nat} (hm : m ≤ full64) (hx : x &&& m = x) :
    minComp m (x ^^^ m) = minComp m x := by
  have hlt : m < 2 ^ 64 := by rw [full64_eq] at hm; omega
  have hxlt : x < 2 ^ 64 := by
    have hxm : x ≤ m := hx ▸ Nat.and_le_right
    omega
  have hxx : (x ^^^ m) ^^^ m = x := by
    apply Nat.eq_of_testBit_eq; intro p
    simp only [Nat.testBit_xor]
    cases x.testBit p <;> cases m.testBit p <;> rfl
  unfold minComp
  dsimp only
  rw [hxx]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rfl
  · have he : x = x ^^^ m := by omega
    rw [← he]

lemma normZ_xor_full {u : Bool} {Z w : Nat} (hZ : Z ≤ full64) (hu : u = true) :
    normZ u Z (w ^^^ full64) = normZ u Z w := by
  subst hu
  unfold normZ
  dsimp only [ite_true]
  have heq : (w ^^^ full64) &&& Z = (w &&& Z) ^^^ Z := by
    apply Nat.eq_of_testBit_eq; intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_xor_full hp]
      cases w.testBit p <;> cases Z.testBit p <;> rfl
    · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
      have hZp : Z.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and, Nat.testBit_xor, hZp]
  rw [heq]
  exact minComp_xor_self hZ (by apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_and]; cases w.testBit p <;> cases Z.testBit p <;> rfl)

def eqZ (u : Bool) (Z a b : Nat) : Bool :=
  let az := a &&& Z
  let bz := b &&& Z
  az == bz || (u && az == (bz ^^^ Z))

lemma and_idem_r (a Z : Nat) : (a &&& Z) &&& Z = a &&& Z := by
  apply Nat.eq_of_testBit_eq; intro p
  simp only [Nat.testBit_and]; cases a.testBit p <;> cases Z.testBit p <;> rfl

lemma and_sub_mask {Z Z1 a : Nat} (hsub : Z &&& Z1 = Z) : (a &&& Z1) &&& Z = a &&& Z := by
  apply Nat.eq_of_testBit_eq; intro p
  have h1 := congrArg (fun n => n.testBit p) hsub
  simp only [Nat.testBit_and] at h1 ⊢
  cases hz : Z.testBit p <;> cases hz1 : Z1.testBit p <;> cases ha : a.testBit p <;> simp_all

lemma trivW_iff (u : Bool) (Z w : Nat) :
    trivW u Z w = true ↔ (w &&& Z = 0) ∨ (w &&& Z = Z) := by
  unfold trivW
  simp only [Bool.or_eq_true, beq_iff_eq]

lemma normZ_trivW (u : Bool) {Z w : Nat} (hZ : Z ≤ full64) :
    trivW u Z (normZ u Z w) = trivW u Z w := by
  cases u
  · simp [normZ, trivW, and_idem_r]
  · unfold normZ; simp only [ite_true]
    rcases minComp_eq_or (and_idem_r w Z) with hm | hm <;> rw [hm]
    · simp [trivW, and_idem_r]
    · apply Bool.eq_iff_iff.mpr
      rw [trivW_iff, trivW_iff]
      have hx : ((w &&& Z) ^^^ Z) &&& Z = (w &&& Z) ^^^ Z := by
        apply Nat.eq_of_testBit_eq; intro p
        simp only [Nat.testBit_and, Nat.testBit_xor]
        cases w.testBit p <;> cases Z.testBit p <;> rfl
      rw [hx]
      have hxx : ∀ a b : Nat, (a ^^^ Z = b ↔ a = b ^^^ Z) := by
        intro a b
        constructor
        · intro h; rw [← h]; apply Nat.eq_of_testBit_eq; intro p
          simp only [Nat.testBit_xor]; cases a.testBit p <;> cases Z.testBit p <;> rfl
        · intro h; rw [h]; apply Nat.eq_of_testBit_eq; intro p
          simp only [Nat.testBit_xor]; cases b.testBit p <;> cases Z.testBit p <;> rfl
      have hz0 : 0 ^^^ Z = Z := by
        apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor, Nat.zero_testBit]; cases Z.testBit p <;> rfl
      have hzz : Z ^^^ Z = 0 := by
        apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor, Nat.zero_testBit]; cases Z.testBit p <;> rfl
      rw [hxx (w &&& Z) 0, hz0, hxx (w &&& Z) Z, hzz, or_comm]

lemma eqZ_iff (u : Bool) {Z a b : Nat} (hZ : Z ≤ full64) :
    eqZ u Z a b = true ↔ normZ u Z a = normZ u Z b := by
  unfold eqZ normZ
  cases u
  · simp only [Bool.false_and, Bool.or_false, beq_iff_eq, Bool.false_eq_true, ite_false]
  · simp only [Bool.true_and, Bool.or_eq_true, beq_iff_eq, ite_true]
    constructor
    · rintro (h | h)
      · rw [h]
      · rw [h]; exact minComp_xor_self hZ (and_idem_r b Z)
    · intro h
      have ha := minComp_eq_or (and_idem_r a Z)
      have hb := minComp_eq_or (and_idem_r b Z)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · left; exact ha.symm.trans (h.trans hb)
      · right; exact ha.symm.trans (h.trans hb)
      · right
        have h1 : (a &&& Z) ^^^ Z = b &&& Z := ha.symm.trans (h.trans hb)
        apply Nat.eq_of_testBit_eq; intro p
        have hp := congrArg (fun n => n.testBit p) h1
        simp only [Nat.testBit_and, Nat.testBit_xor] at hp ⊢
        cases hpa : a.testBit p <;> cases hpb : b.testBit p <;> cases hpz : Z.testBit p <;> simp_all
      · left
        have h1 : (a &&& Z) ^^^ Z = (b &&& Z) ^^^ Z := ha.symm.trans (h.trans hb)
        apply Nat.eq_of_testBit_eq; intro p
        have hp := congrArg (fun n => n.testBit p) h1
        simp only [Nat.testBit_and, Nat.testBit_xor] at hp ⊢
        cases hpa : a.testBit p <;> cases hpb : b.testBit p <;> cases hpz : Z.testBit p <;> simp_all

lemma normZ_idem (u : Bool) {Z Z1 w : Nat} (hZ : Z ≤ full64) (hsub : Z &&& Z1 = Z) :
    normZ u Z (normZ u Z1 w) = normZ u Z w := by
  cases u
  · unfold normZ; simp only [Bool.false_eq_true, ite_false]; exact and_sub_mask hsub
  · unfold normZ; simp only [ite_true]
    rcases minComp_eq_or (and_idem_r w Z1) with hm | hm
    · rw [hm, and_sub_mask hsub]
    · rw [hm]
      have heq : ((w &&& Z1) ^^^ Z1) &&& Z = (w &&& Z) ^^^ Z := by
        apply Nat.eq_of_testBit_eq; intro p
        have h1 := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and, Nat.testBit_xor] at h1 ⊢
        cases hw : w.testBit p <;> cases hz1 : Z1.testBit p <;> cases hz : Z.testBit p <;> simp_all
      rw [heq]
      exact minComp_xor_self hZ (and_idem_r w Z)

lemma normZ_stepVal {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) :
    normZ u Z (stepVal u Z d a b) = stepVal u Z d a b :=
  normZ_idem u hZ (Nat.and_self Z)

lemma stepVal_flip {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u) :
    stepVal u Z d a b = stepVal u Z (flipOp u d) b a := by
  unfold stepVal normZ flipOp opU
  have heq : ∀ x y : Nat, (x &&& Z) = (y &&& Z) →
      (if u then minComp Z (x &&& Z) else x &&& Z) =
        (if u then minComp Z (y &&& Z) else y &&& Z) := fun _ _ h => by rw [h]
  apply heq
  apply Nat.eq_of_testBit_eq; intro p
  rcases Nat.lt_or_ge p 64 with hp | hp
  · cases hu : u <;> simp [opsCount, hu] at hd ⊢
    · rcases Nat.lt_or_ge d 1 with h0 | h0
      · have : d = 0 := by omega
        subst this; simp [Nat.testBit_and, Bool.and_comm]
      · have : d = 1 := by omega
        subst this; simp [Nat.testBit_and, Nat.testBit_or, Bool.or_comm]
    · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simp [Nat.testBit_and, Nat.testBit_or, testBit_xor_full hp, Bool.and_comm, Bool.or_comm, Bool.and_left_comm]
  · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
    have hZp : Z.testBit p = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
    simp [Nat.testBit_and, hZp]

lemma flipOp_lt (u : Bool) {d : Nat} (hd : d < opsCount u) : flipOp u d < opsCount u := by
  cases u <;> simp only [flipOp, opsCount] at hd ⊢ <;> split_ifs at * <;> omega

def opB (u : Bool) (d : Nat) (a b : Bool) : Bool :=
  if d = 0 then a && b
  else if d = 1 then a || b
  else if !u then false
  else if d = 2 then a && !b
  else (!a) && b

def normD (fa fb : Bool) (d : Nat) : Nat :=
  if !fa && !fb then d
  else if !fa && fb then (if d = 0 then 2 else if d = 1 then 3 else if d = 2 then 0 else 1)
  else if fa && !fb then (if d = 0 then 3 else if d = 1 then 2 else if d = 2 then 1 else 0)
  else (if d = 0 then 1 else if d = 1 then 0 else if d = 2 then 3 else 2)

lemma normD_lt (fa fb : Bool) (d : Fin 4) : normD fa fb d.val < 4 := by
  revert fa fb d; decide

lemma normD_spec (d : Fin 4) (fa fb a b : Bool) :
    opB true d.val a b =
      (let v := opB true (normD fa fb d.val) (if fa then !a else a) (if fb then !b else b)
       if (!fa && fb && (d.val = 1 || d.val = 3)) || (fa && !fb && (d.val = 1 || d.val = 2)) ||
          (fa && fb && (d.val = 0 || d.val = 1)) then !v else v) := by
  revert d fa fb a b; decide

lemma trivL_spec (u : Bool) (d : Fin 4) (ta : Bool) :
    d.val < opsCount u →
      (∀ b, opB u d.val ta b = false) ∨
      (∀ b, opB u d.val ta b = true) ∨
      (∀ b, opB u d.val ta b = b) ∨
      (u = true ∧ ∀ b, opB u d.val ta b = !b) := by
  revert u d ta; decide

lemma testBit_opU (u : Bool) (d a b p : Nat) (hp : p < 64) :
    (opU u d a b).testBit p = opB u d (a.testBit p) (b.testBit p) := by
  unfold opU opB
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · split_ifs with h0 h1 hu h2 <;> simp [Nat.testBit_and, Nat.testBit_or, testBit_xor_full hp, Nat.zero_testBit]
  · split_ifs with h0 h1 hu h2 <;> try omega
    · simp [Nat.zero_testBit]
    · simp [Nat.testBit_and, testBit_xor_full hp]

lemma stepVal_norm_inputs {u : Bool} {Z Z1 d a b : Nat} (hZ : Z ≤ full64) (hZ1 : Z1 ≤ full64)
    (hsub : Z &&& Z1 = Z) (hd : d < opsCount u) :
    ∃ d' < opsCount u, stepVal u Z d a b = stepVal u Z d' (normZ u Z1 a) (normZ u Z1 b) := by
  have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
  have mask_bit : ∀ p, 64 ≤ p → Z.testBit p = false := fun p hp =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
  cases u
  · refine ⟨d, hd, ?_⟩
    show normZ false Z (opU false d a b) = normZ false Z (opU false d (normZ false Z1 a) (normZ false Z1 b))
    unfold normZ; simp only [Bool.false_eq_true, ↓reduceIte]
    have h01 : d = 0 ∨ d = 1 := by unfold opsCount at hd; dsimp at hd; omega
    apply Nat.eq_of_testBit_eq; intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · simp only [Nat.testBit_and, testBit_opU false d a b p hp,
        testBit_opU false d (a &&& Z1) (b &&& Z1) p hp]
      have hz := congrArg (fun n => n.testBit p) hsub
      simp only [Nat.testBit_and] at hz
      rcases h01 with rfl | rfl <;>
        (simp only [opB] at *; cases hpa : a.testBit p <;> cases hpb : b.testBit p <;>
          cases hpz : Z.testBit p <;> cases hpz1 : Z1.testBit p <;> simp_all)
    · simp [Nat.testBit_and, mask_bit p hp]
  · let a1 := normZ true Z1 a
    let b1 := normZ true Z1 b
    have ha : a1 &&& Z = a &&& Z ∨ a1 &&& Z = (a &&& Z) ^^^ Z := by
      rcases minComp_eq_or (and_idem_r a Z1) with hm | hm
      · left; simpa [a1, normZ, hm] using and_sub_mask hsub
      · right
        have ha1 : a1 = (a &&& Z1) ^^^ Z1 := by simp [a1, normZ, hm]
        apply Nat.eq_of_testBit_eq; intro p
        have hp1 := congrArg (fun n => n.testBit p) ha1
        have hs := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and, Nat.testBit_xor] at hp1 hs ⊢
        rw [hp1]
        cases hpa : a.testBit p <;> cases hpz1 : Z1.testBit p <;> cases hpz : Z.testBit p <;> simp_all
    have hb : b1 &&& Z = b &&& Z ∨ b1 &&& Z = (b &&& Z) ^^^ Z := by
      rcases minComp_eq_or (and_idem_r b Z1) with hm | hm
      · left; simpa [b1, normZ, hm] using and_sub_mask hsub
      · right
        have hb1 : b1 = (b &&& Z1) ^^^ Z1 := by simp [b1, normZ, hm]
        apply Nat.eq_of_testBit_eq; intro p
        have hp1 := congrArg (fun n => n.testBit p) hb1
        have hs := congrArg (fun n => n.testBit p) hsub
        simp only [Nat.testBit_and, Nat.testBit_xor] at hp1 hs ⊢
        rw [hp1]
        cases hpb : b.testBit p <;> cases hpz1 : Z1.testBit p <;> cases hpz : Z.testBit p <;> simp_all
    have hd4 : d < 4 := by simpa [opsCount] using hd
    let fa := !(a1 &&& Z == a &&& Z)
    let fb := !(b1 &&& Z == b &&& Z)
    have hfa : ∀ p, Z.testBit p = true → a1.testBit p = if fa then !(a.testBit p) else a.testBit p := by
      intro p hZp
      rcases ha with h | h
      · have he : fa = false := by simp [fa, h]
        have hp := congrArg (fun n => n.testBit p) h
        simp only [Nat.testBit_and, hZp, Bool.and_true] at hp
        simp [he, hp]
      · cases hfz : fa
        · have heq : a1 &&& Z = a &&& Z := by simpa [fa] using hfz
          have hp := congrArg (fun n => n.testBit p) heq
          simp only [Nat.testBit_and, hZp, Bool.and_true] at hp; simp [hp]
        · have hp := congrArg (fun n => n.testBit p) h
          simp only [Nat.testBit_and, Nat.testBit_xor, hZp, Bool.and_true] at hp; simp [hp]
    have hfb : ∀ p, Z.testBit p = true → b1.testBit p = if fb then !(b.testBit p) else b.testBit p := by
      intro p hZp
      rcases hb with h | h
      · have he : fb = false := by simp [fb, h]
        have hp := congrArg (fun n => n.testBit p) h
        simp only [Nat.testBit_and, hZp, Bool.and_true] at hp
        simp [he, hp]
      · cases hfz : fb
        · have heq : b1 &&& Z = b &&& Z := by simpa [fb] using hfz
          have hp := congrArg (fun n => n.testBit p) heq
          simp only [Nat.testBit_and, hZp, Bool.and_true] at hp; simp [hp]
        · have hp := congrArg (fun n => n.testBit p) h
          simp only [Nat.testBit_and, Nat.testBit_xor, hZp, Bool.and_true] at hp; simp [hp]
    let d' := normD fa fb d
    have hd' : d' < opsCount true := by simpa [opsCount] using normD_lt fa fb ⟨d, hd4⟩
    refine ⟨d', hd', ?_⟩
    show normZ true Z (opU true d a b) = normZ true Z (opU true d' a1 b1)
    unfold normZ; simp only [ite_true]
    let flipOut := (!fa && fb && (d = 1 || d = 3)) || (fa && !fb && (d = 1 || d = 2)) ||
      (fa && fb && (d = 0 || d = 1))
    have hraw : opU true d a b &&& Z =
        if flipOut then (opU true d' a1 b1 &&& Z) ^^^ Z else opU true d' a1 b1 &&& Z := by
      split_ifs with hf
      · apply Nat.eq_of_testBit_eq; intro p
        rcases Nat.lt_or_ge p 64 with hp | hp
        · cases hZp : Z.testBit p
          · simp [Nat.testBit_and, Nat.testBit_xor, hZp]
          · have hsp := normD_spec ⟨d, hd4⟩ fa fb (a.testBit p) (b.testBit p)
            have hfl : flipOut = true := hf
            dsimp only at hsp
            rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hZp, Bool.and_true, Bool.and_true,
              testBit_opU true d a b p hp, testBit_opU true d' a1 b1 p hp, hfa p hZp, hfb p hZp]
            simpa [flipOut, d', hfl] using hsp
        · simp [Nat.testBit_and, Nat.testBit_xor, mask_bit p hp]
      · apply Nat.eq_of_testBit_eq; intro p
        rcases Nat.lt_or_ge p 64 with hp | hp
        · cases hZp : Z.testBit p
          · simp [Nat.testBit_and, hZp]
          · have hsp := normD_spec ⟨d, hd4⟩ fa fb (a.testBit p) (b.testBit p)
            have hfl : flipOut = false := by cases hc : flipOut <;> simp_all
            dsimp only at hsp
            rw [Nat.testBit_and, Nat.testBit_and, hZp, Bool.and_true, Bool.and_true,
              testBit_opU true d a b p hp, testBit_opU true d' a1 b1 p hp, hfa p hZp, hfb p hZp]
            simpa [flipOut, d', hfl] using hsp
        · simp [Nat.testBit_and, mask_bit p hp]
    rw [hraw]
    split_ifs
    · exact minComp_xor_self hZ (and_idem_r (opU true d' a1 b1) Z)
    · rfl

lemma stepVal_triv_left {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u)
    (ht : trivW u Z a = true) :
    trivW u Z (stepVal u Z d a b) = true ∨
      eqZ u Z (stepVal u Z d a b) a = true ∨
      eqZ u Z (stepVal u Z d a b) b = true := by
  have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
  have mask_bit : ∀ p, 64 ≤ p → Z.testBit p = false := fun p hp =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
  suffices hraw : trivW u Z (opU u d a b) = true ∨
      eqZ u Z (opU u d a b) a = true ∨ eqZ u Z (opU u d a b) b = true by
    rcases hraw with h | h | h
    · left; simpa [stepVal, normZ_trivW u hZ] using h
    · right; left; rw [eqZ_iff u hZ] at h ⊢; unfold stepVal; rwa [normZ_idem u hZ (Nat.and_self Z)]
    · right; right; rw [eqZ_iff u hZ] at h ⊢; unfold stepVal; rwa [normZ_idem u hZ (Nat.and_self Z)]
  have hd4 : d < 4 := by cases u <;> simp [opsCount] at hd <;> omega
  rw [trivW_iff] at ht
  rcases ht with ha0 | haZ
  · rcases trivL_spec u ⟨d, hd4⟩ false hd with h | h | h | ⟨hu, h⟩
    · left; rw [trivW_iff]; left; apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and, Nat.zero_testBit, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), Bool.false_and, Nat.zero_testBit]
      · simp [Nat.testBit_and, mask_bit p hp]
    · left; rw [trivW_iff]; right; apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and, Nat.zero_testBit, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), Bool.true_and, hZp]
      · simp [Nat.testBit_and, mask_bit p hp]
    · right; right; unfold eqZ; simp only [Bool.or_eq_true, beq_iff_eq]; left
      apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and, Nat.zero_testBit, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), hZp, Bool.and_true]
      · simp [Nat.testBit_and, mask_bit p hp]
    · subst hu; right; right; unfold eqZ; simp only [Bool.true_and, Bool.or_eq_true, beq_iff_eq]; right
      apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, Nat.testBit_xor, hZp]
        · have h0 := congrArg (fun n => n.testBit p) ha0
          simp only [Nat.testBit_and, Nat.zero_testBit, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, testBit_opU true d a b p hp, h0, h (b.testBit p), hZp, Bool.and_true, Bool.and_true]
          cases b.testBit p <;> rfl
      · simp [Nat.testBit_and, Nat.testBit_xor, mask_bit p hp]
  · rcases trivL_spec u ⟨d, hd4⟩ true hd with h | h | h | ⟨hu, h⟩
    · left; rw [trivW_iff]; left; apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), Bool.false_and, Nat.zero_testBit]
      · simp [Nat.testBit_and, mask_bit p hp]
    · left; rw [trivW_iff]; right; apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), Bool.true_and, hZp]
      · simp [Nat.testBit_and, mask_bit p hp]
    · right; right; unfold eqZ; simp only [Bool.or_eq_true, beq_iff_eq]; left
      apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, Nat.testBit_and, testBit_opU u d a b p hp, h0, h (b.testBit p), hZp, Bool.and_true]
      · simp [Nat.testBit_and, mask_bit p hp]
    · subst hu; right; right; unfold eqZ; simp only [Bool.true_and, Bool.or_eq_true, beq_iff_eq]; right
      apply Nat.eq_of_testBit_eq; intro p
      rcases Nat.lt_or_ge p 64 with hp | hp
      · cases hZp : Z.testBit p
        · simp [Nat.testBit_and, Nat.testBit_xor, hZp]
        · have h0 := congrArg (fun n => n.testBit p) haZ
          simp only [Nat.testBit_and, hZp, Bool.and_true] at h0
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, testBit_opU true d a b p hp, h0, h (b.testBit p), hZp, Bool.and_true, Bool.and_true]
          cases b.testBit p <;> rfl
      · simp [Nat.testBit_and, Nat.testBit_xor, mask_bit p hp]

lemma stepVal_triv_in {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u)
    (ht : trivW u Z a = true ∨ trivW u Z b = true) :
    trivW u Z (stepVal u Z d a b) = true ∨
      eqZ u Z (stepVal u Z d a b) a = true ∨
      eqZ u Z (stepVal u Z d a b) b = true := by
  rcases ht with ha | hb
  · exact stepVal_triv_left hZ hd ha
  · rw [stepVal_flip hZ hd]
    rcases stepVal_triv_left hZ (flipOp_lt u hd) hb with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

lemma mem_varsOf_of_norm {u : Bool} {Z w : Nat} (hZ : Z ≤ full64)
    (hw : w ∈ varTabs) (hnt : !trivW u Z w = true) :
    normZ u Z w ∈ varsOf u Z := by
  unfold varsOf
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
  rw [Bool.not_eq_true'] at hnt ⊢
  rw [normZ_trivW u hZ]
  exact hnt

lemma evalGateNat_step (u : Bool) (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (hno : u = false → isNotG g = false)
    (ws S : List Nat) (hws : ∀ j, trivW u full64 (ws.getD j 0) = true ∨ normZ u full64 (ws.getD j 0) ∈ S) :
    (trivW u full64 (evalGateNat g ws) = true) ∨
      (normZ u full64 (evalGateNat g ws) ∈ S) ∨
      (isNotG g = false ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ d < opsCount u,
        normZ u full64 (evalGateNat g ws) = stepVal u full64 d a b) := by
  have hF : full64 ≤ full64 := Nat.le_refl _
  rcases hg with h | h | h
  · have hni : isNotG g = false := by simp [isNotG, h]
    cases hi0 : g.inputs with
    | nil =>
      left; simp [evalGateNat, h, hi0, trivW]
    | cons i rest =>
      cases hi1 : rest with
      | nil =>
        have hr : evalGateNat g ws = full64 &&& ws.getD i 0 := by simp [evalGateNat, h, hi0, hi1]
        have hn : normZ u full64 (evalGateNat g ws) = normZ u full64 (ws.getD i 0) := by
          rw [hr]; unfold normZ
          have ha : (full64 &&& ws.getD i 0) &&& full64 = ws.getD i 0 &&& full64 := by
            apply Nat.eq_of_testBit_eq; intro p
            rcases Nat.lt_or_ge p 64 with hp | hp
            · simp [Nat.testBit_and, full64_tb p hp]
            · have hf64 : full64 < 2 ^ 64 := by rw [full64_eq]; omega
              have hfp : full64.testBit p = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
              simp [Nat.testBit_and, hfp]
          rw [ha]
        rcases hws i with ht | hm
        · left; rw [← normZ_trivW u hF, hn, normZ_trivW u hF]; exact ht
        · right; left; rw [hn]; exact hm
      | cons j rest2 =>
        have hlen2 : rest2 = [] := by rw [hi0, hi1] at hlen; simp only [List.length_cons] at hlen; exact List.length_eq_zero_iff.mp (by omega)
        subst hlen2
        have hr : evalGateNat g ws = (full64 &&& ws.getD i 0) &&& ws.getD j 0 := by
          simp [evalGateNat, h, hi0, hi1]
        have heq_raw : (evalGateNat g ws) &&& full64 = opU u 0 (ws.getD i 0) (ws.getD j 0) &&& full64 := by
          rw [hr]; unfold opU; simp only [ite_true]
          apply Nat.eq_of_testBit_eq; intro p
          rcases Nat.lt_or_ge p 64 with hp | hp
          · simp [Nat.testBit_and, full64_tb p hp]
          · have hf64 : full64 < 2 ^ 64 := by rw [full64_eq]; omega
            have hfp : full64.testBit p = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
            simp [Nat.testBit_and, hfp]
        have hn_raw : normZ u full64 (evalGateNat g ws) = stepVal u full64 0 (ws.getD i 0) (ws.getD j 0) := by
          unfold stepVal normZ; rw [heq_raw]
        rcases hws i with hti | hmi
        · rcases stepVal_triv_in hF (d := 0) (b := ws.getD j 0) (by cases u <;> decide) (Or.inl hti) with ht | he | he
          · left; rw [← normZ_trivW u hF, hn_raw]; exact ht
          · rw [eqZ_iff u hF, normZ_stepVal hF] at he; left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact hti
          · rw [eqZ_iff u hF, normZ_stepVal hF] at he
            rcases hws j with htj | hmj
            · left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact htj
            · right; left; rw [hn_raw, he]; exact hmj
        · rcases hws j with htj | hmj
          · rcases stepVal_triv_in hF (d := 0) (a := ws.getD i 0) (by cases u <;> decide) (Or.inr htj) with ht | he | he
            · left; rw [← normZ_trivW u hF, hn_raw]; exact ht
            · rw [eqZ_iff u hF, normZ_stepVal hF] at he; right; left; rw [hn_raw, he]; exact hmi
            · rw [eqZ_iff u hF, normZ_stepVal hF] at he; left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact htj
          · obtain ⟨d', hd', hstp⟩ := stepVal_norm_inputs (u := u) hF hF (Nat.and_self full64)
              (d := 0) (a := ws.getD i 0) (b := ws.getD j 0) (by cases u <;> decide)
            right; right; exact ⟨hni, _, hmi, _, hmj, d', hd', hn_raw.trans hstp⟩
  · have hni : isNotG g = false := by simp [isNotG, h]
    cases hi0 : g.inputs with
    | nil => left; simp [evalGateNat, h, hi0, trivW]
    | cons i rest =>
      cases hi1 : rest with
      | nil =>
        have hr : evalGateNat g ws = 0 ||| ws.getD i 0 := by simp [evalGateNat, h, hi0, hi1]
        have hn : normZ u full64 (evalGateNat g ws) = normZ u full64 (ws.getD i 0) := by
          rw [hr]; simp [Nat.zero_or]
        rcases hws i with ht | hm
        · left; rw [← normZ_trivW u hF, hn, normZ_trivW u hF]; exact ht
        · right; left; rw [hn]; exact hm
      | cons j rest2 =>
        have hlen2 : rest2 = [] := by rw [hi0, hi1] at hlen; simp only [List.length_cons] at hlen; exact List.length_eq_zero_iff.mp (by omega)
        subst hlen2
        have hr : evalGateNat g ws = (0 ||| ws.getD i 0) ||| ws.getD j 0 := by
          simp [evalGateNat, h, hi0, hi1]
        have heq_raw : (evalGateNat g ws) &&& full64 = opU u 1 (ws.getD i 0) (ws.getD j 0) &&& full64 := by
          rw [hr]; unfold opU; simp [Nat.zero_or]
        have hn_raw : normZ u full64 (evalGateNat g ws) = stepVal u full64 1 (ws.getD i 0) (ws.getD j 0) := by
          unfold stepVal normZ; rw [heq_raw]
        rcases hws i with hti | hmi
        · rcases stepVal_triv_in hF (d := 1) (b := ws.getD j 0) (by cases u <;> decide) (Or.inl hti) with ht | he | he
          · left; rw [← normZ_trivW u hF, hn_raw]; exact ht
          · rw [eqZ_iff u hF, normZ_stepVal hF] at he; left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact hti
          · rw [eqZ_iff u hF, normZ_stepVal hF] at he
            rcases hws j with htj | hmj
            · left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact htj
            · right; left; rw [hn_raw, he]; exact hmj
        · rcases hws j with htj | hmj
          · rcases stepVal_triv_in hF (d := 1) (a := ws.getD i 0) (by cases u <;> decide) (Or.inr htj) with ht | he | he
            · left; rw [← normZ_trivW u hF, hn_raw]; exact ht
            · rw [eqZ_iff u hF, normZ_stepVal hF] at he; right; left; rw [hn_raw, he]; exact hmi
            · rw [eqZ_iff u hF, normZ_stepVal hF] at he; left; rw [← normZ_trivW u hF, hn_raw, he, normZ_trivW u hF]; exact htj
          · obtain ⟨d', hd', hstp⟩ := stepVal_norm_inputs (u := u) hF hF (Nat.and_self full64)
              (d := 1) (a := ws.getD i 0) (b := ws.getD j 0) (by cases u <;> decide)
            right; right; exact ⟨hni, _, hmi, _, hmj, d', hd', hn_raw.trans hstp⟩
  · simp only [Set.mem_singleton_iff] at h
    have hu : u = true := by
      cases hu0 : u
      · have hn := hno hu0; simp [isNotG, h] at hn
      · rfl
    subst hu
    cases hi0 : g.inputs with
    | nil => left; simp [evalGateNat, h, hi0, trivW]
    | cons j _ =>
      have hr : evalGateNat g ws = (ws.getD j 0) ^^^ full64 := by simp [evalGateNat, h, hi0]
      have hn : normZ true full64 (evalGateNat g ws) = normZ true full64 (ws.getD j 0) := by
        rw [hr]; exact normZ_xor_full hF rfl
      rcases hws j with htj | hmj
      · left; rw [← normZ_trivW true hF, hn, normZ_trivW true hF]; exact htj
      · right; left; rw [hn]; exact hmj

lemma foldl_to_ValidProg (u : Bool) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2))
    (hno : u = false → ∀ g ∈ gs, isNotG g = false) :
    ∀ (ws S : List Nat),
      (∀ w ∈ ws, trivW u full64 w = true ∨ normZ u full64 w ∈ S) →
      ∀ (i : Nat),
        let outW := (gs.foldl (fun acc g => acc ++ [evalGateNat g acc]) ws).getD i 0
        trivW u full64 outW = true ∨
          ∃ P : List (Nat × Nat × Nat),
            P.length ≤ gs.length - gs.countP isNotG ∧
            ValidProg u full64 S P (normZ u full64 outW) := by
  induction gs with
  | nil =>
    intro ws S hws i
    cases hnone : ws[i]? with
    | none => left; simp [List.getD, hnone, trivW]
    | some w =>
      simp only [List.foldl_nil, List.getD, hnone, Option.getD_some]
      rcases hws w (List.mem_of_getElem? hnone) with ht | hm
      · left; exact ht
      · right; exact ⟨[], by simp, hm⟩
  | cons g rest ih =>
    intro ws S hws i
    have hg := hgs g (by simp)
    have hrest : ∀ g' ∈ rest, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (by simp [hg'])
    have hno_g : u = false → isNotG g = false := fun hu => hno hu g (by simp)
    have hno_rest : u = false → ∀ g' ∈ rest, isNotG g' = false := fun hu g' hg' => hno hu g' (by simp [hg'])
    have hwsj : ∀ j, trivW u full64 (ws.getD j 0) = true ∨ normZ u full64 (ws.getD j 0) ∈ S := by
      intro j
      cases hnone : ws[j]? with
      | none => left; simp [List.getD, hnone, trivW]
      | some w => simp only [List.getD, hnone, Option.getD_some]; exact hws w (List.mem_of_getElem? hnone)
    rcases evalGateNat_step u g hg.1 hg.2 hno_g ws S hwsj with htriv | hmem | ⟨hng, a, ha, b, hb, d, hd, heq⟩
    · have hnext := ih hrest hno_rest (ws ++ [evalGateNat g ws]) S (by
        intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hws w hw
        · left; exact htriv) i
      rcases hnext with ht | ⟨P, hPlen, hP⟩
      · left; exact ht
      · right; refine ⟨P, le_trans hPlen ?_, hP⟩
        have hc := List.countP_le_length (p := isNotG) (l := rest)
        cases hn : isNotG g <;> simp only [List.length_cons, List.countP_cons, hn] <;> split_ifs <;> omega
    · have hnext := ih hrest hno_rest (ws ++ [evalGateNat g ws]) S (by
        intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hws w hw
        · right; exact hmem) i
      rcases hnext with ht | ⟨P, hPlen, hP⟩
      · left; exact ht
      · right; refine ⟨P, le_trans hPlen ?_, hP⟩
        have hc := List.countP_le_length (p := isNotG) (l := rest)
        cases hn : isNotG g <;> simp only [List.length_cons, List.countP_cons, hn] <;> split_ifs <;> omega
    · have hnext := ih hrest hno_rest (ws ++ [evalGateNat g ws]) (stepVal u full64 d a b :: S) (by
        intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · rcases hws w hw with ht | hm
          · left; exact ht
          · right; exact List.mem_cons_of_mem _ hm
        · right; rw [heq]; exact List.mem_cons_self) i
      rcases hnext with ht | ⟨P, hPlen, hP⟩
      · left; exact ht
      · right; refine ⟨(a, b, d) :: P, ?_, ⟨ha, hb, hd, hP⟩⟩
        have hc := List.countP_le_length (p := isNotG) (l := rest)
        simp only [List.length_cons, List.countP_cons, hng, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hPlen ⊢
        omega

lemma circuit_to_ValidProg {u : Bool} {C : Circuit} {tab : Nat} (legal : FanInTwo C)
    (hno : u = false → ∀ g ∈ C.gates, isNotG g = false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x)
    (hnt : !trivW u full64 tab = true) :
    ∃ P : List (Nat × Nat × Nat),
      P.length ≤ C.gates.countP (fun g => !isNotG g) ∧
      ValidProg u full64 (varsOf u full64) P (normZ u full64 tab) := by
  have hF : full64 ≤ full64 := Nat.le_refl _
  have hws0 : ∀ w ∈ varTabs, trivW u full64 w = true ∨ normZ u full64 w ∈ varsOf u full64 := by
    intro w hw
    cases ht : trivW u full64 w
    · right; exact mem_varsOf_of_norm hF hw (by simp [ht])
    · left; exact rfl
  have hbit : ((evalWiresNat C.gates varTabs).getD C.output 0) &&& full64 = tab &&& full64 := by
    apply Nat.eq_of_testBit_eq; intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · rw [testBit_and_full hp, testBit_and_full hp]
      have hev := evalWiresNat_getD_bit C legal varTabs C.output p hp
      have hcmp := computes (row6 p)
      unfold Circuit.eval fOf at hcmp
      rw [row6_ti ⟨p, hp⟩] at hcmp
      have hrm : varTabs.map (fun w => w.testBit p) = List.ofFn (row6 p) := by
        have hvl : varTabs.length = 6 := by decide
        apply List.ext_getElem
        · simp [hvl]
        · intro j hj1 hj2
          have hjv : j < varTabs.length := by simp at hj1; exact hj1
          simp only [List.getElem_map, List.getElem_ofFn, row6]
          have hge : varTabs[j] = varTabs.getD j 0 := by simp [List.getD, hjv]
          rw [hge]
      rw [hrm] at hev
      exact hev.trans hcmp
    · have hf64 : full64 < 2 ^ 64 := by rw [full64_eq]; omega
      have hfp : full64.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and, hfp]
  have hn_out : normZ u full64 ((evalWiresNat C.gates varTabs).getD C.output 0) = normZ u full64 tab := by
    unfold normZ; rw [hbit]
  have ht_out : trivW u full64 ((evalWiresNat C.gates varTabs).getD C.output 0) = false := by
    rw [← normZ_trivW u hF, hn_out, normZ_trivW u hF]
    cases h : trivW u full64 tab <;> simp_all
  have hfold := foldl_to_ValidProg u C.gates legal hno varTabs (varsOf u full64) hws0 C.output
  unfold evalWiresNat at hn_out ht_out
  rcases hfold with ht | ⟨P, hPlen, hP⟩
  · rw [ht] at ht_out; exact Bool.noConfusion ht_out
  · refine ⟨P, ?_, hn_out ▸ hP⟩
    have hs := countP_split C.gates
    omega

def insSort (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insSort x ys

def dedupSort (l : List Nat) : List Nat :=
  l.foldr insSort []

lemma mem_insSort {x z : Nat} {l : List Nat} : z ∈ insSort x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    unfold insSort
    split_ifs with h1 h2
    · simp
    · subst h2; simp
    · simp only [List.mem_cons, ih]; tauto

lemma pairwise_insSort {x : Nat} {l : List Nat} (hl : l.Pairwise (· < ·)) :
    (insSort x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    unfold insSort
    split_ifs with h1 h2
    · refine List.Pairwise.cons ?_ hl
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact h1
      · exact Nat.lt_trans h1 (List.rel_of_pairwise_cons hl hzy)
    · exact hl
    · have hy := ih (List.pairwise_cons.mp hl).2
      refine List.Pairwise.cons ?_ hy
      intro z hz
      rw [mem_insSort] at hz
      rcases hz with rfl | hzy
      · omega
      · exact List.rel_of_pairwise_cons hl hzy

lemma mem_dedupSort {l : List Nat} {x : Nat} : x ∈ dedupSort l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupSort]
  | cons y ys ih => simp only [dedupSort, List.foldr_cons] at ih ⊢; rw [mem_insSort, ih]; simp

lemma dedupSort_pairwise (l : List Nat) : (dedupSort l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [dedupSort]
  | cons y ys ih => exact pairwise_insSort ih

def varsSorted (u : Bool) (Z : Nat) : List Nat :=
  dedupSort (varsOf u Z)

def applyStep (S : List Nat) (a b c : Nat) (ka kb : Bool) : List Nat :=
  insSort c (S.filter (fun w => (w != a || ka) && (w != b || kb)))

lemma mem_applyStep {S : List Nat} {a b c x : Nat} {ka kb : Bool} :
    x ∈ applyStep S a b c ka kb ↔
      x = c ∨ (x ∈ S ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  unfold applyStep
  rw [mem_insSort, List.mem_filter]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]

lemma pairwise_applyStep {S : List Nat} {a b c : Nat} {ka kb : Bool}
    (hs : S.Pairwise (· < ·)) : (applyStep S a b c ka kb).Pairwise (· < ·) :=
  pairwise_insSort (hs.filter _)

def zCount (S : List Nat) (Z : Nat) : Nat :=
  (S.filter (fun w => trivW true Z w)).length

lemma length_insSort_fresh {x : Nat} {l : List Nat} (hx : x ∉ l) :
    (insSort x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    unfold insSort
    by_cases h1 : x < y
    · simp [h1]
    · simp [h1, hxy, ih hxys]

lemma nodup_of_pairwise {l : List Nat} (hl : l.Pairwise (· < ·)) : l.Nodup :=
  List.Pairwise.imp (fun h => Nat.ne_of_lt h) hl

lemma length_filter_erase2 {S : List Nat} (hs : S.Nodup) {a b : Nat} (hab : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (ka kb : Bool) :
    (S.filter (fun w => (w != a || ka) && (w != b || kb))).length =
      S.length - (if !ka then 1 else 0) - (if !kb then 1 else 0) ∧
    (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 ≥ S.length - 1 := by
  suffices ∀ (l : List Nat), l.Nodup →
      let flt := l.filter (fun w => (w != a || ka) && (w != b || kb))
      flt.length + (if !ka && a ∈ l then 1 else 0) + (if !kb && b ∈ l then 1 else 0) = l.length by
    have he := this S hs
    simp only [ha, hb, decide_true, Bool.and_true] at he
    cases ka <;> cases kb <;> simp at he ⊢ <;> omega
  intro l hnd
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxnd := List.nodup_cons.mp hnd
    have ihl := ih hxnd.2
    simp only [List.filter_cons, List.mem_cons]
    by_cases hxa : x = a
    · rcases hxa with rfl
      have hxb : x ≠ b := hab
      have hax : x ∉ xs := hxnd.1
      cases ka <;> simp [hxb, Ne.symm hxb, hax] at ihl ⊢ <;> omega
    · by_cases hxb : x = b
      · rcases hxb with rfl
        have hbx : x ∉ xs := hxnd.1
        cases kb <;> simp [hxa, Ne.symm hxa, hbx] at ihl ⊢ <;> omega
      · have hna : (x != a) = true := bne_iff_ne.mpr hxa
        have hnb : (x != b) = true := bne_iff_ne.mpr hxb
        simp only [hna, hnb, Bool.true_or, Bool.and_true, ↓reduceIte, List.length_cons]
        simp only [hxa, Ne.symm hxa, hxb, Ne.symm hxb, false_or] at ihl ⊢
        omega

lemma zCount_applyStep {S : List Nat} (hs : S.Pairwise (· < ·))
    {a b c Z : Nat} (hab : a < b) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∉ S) (ka kb : Bool) :
    zCount (applyStep S a b c ka kb) Z =
      zCount S Z - (if !ka && trivW true Z a then 1 else 0) -
        (if !kb && trivW true Z b then 1 else 0) + (if trivW true Z c then 1 else 0) := by
  have hnd := nodup_of_pairwise hs
  unfold zCount applyStep
  have hcflt : c ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
    fun h => hc (List.mem_filter.mp h).1
  have hlen_ins : ∀ (l : List Nat), c ∉ l →
      ((insSort c l).filter (fun w => trivW true Z w)).length =
        (l.filter (fun w => trivW true Z w)).length + (if trivW true Z c then 1 else 0) := by
    intro l hcl
    induction l with
    | nil => by_cases hcZ : trivW true Z c = true <;> simp [insSort, hcZ]
    | cons y ys ih =>
      have hcy : c ≠ y := fun h => hcl (h ▸ List.mem_cons_self)
      have hcys : c ∉ ys := fun h => hcl (List.mem_cons_of_mem _ h)
      by_cases h1 : c < y
      · simp only [insSort, h1, ↓reduceIte, List.filter_cons]
        cases hcZ : trivW true Z c <;> cases hyZ : trivW true Z y <;> simp [hcZ, hyZ] <;> omega
      · simp only [insSort, h1, hcy, ↓reduceIte, List.filter_cons]
        have ihl := ih hcys
        cases hcZ : trivW true Z c <;> cases hyZ : trivW true Z y <;> simp [hcZ, hyZ] at ihl ⊢ <;> omega
  have hbase : ∀ (l : List Nat), l.Nodup →
      let p := fun w => trivW true Z w
      let l1 := (l.filter (fun w => (w != a || ka) && (w != b || kb))).filter p
      l1.length + (if !ka && p a && a ∈ l then 1 else 0) + (if !kb && p b && b ∈ l then 1 else 0) =
        (l.filter p).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hxnd := List.nodup_cons.mp hl
      have ihl := ih hxnd.2
      simp only [List.filter_cons, List.mem_cons]
      by_cases hxa : x = a
      · rcases hxa with rfl
        have hax : x ∉ xs := hxnd.1
        cases ka <;> cases hp : trivW true Z x <;> simp [Nat.ne_of_lt hab, (Nat.ne_of_lt hab).symm, hax, hp] at ihl ⊢ <;> omega
      · by_cases hxb : x = b
        · rcases hxb with rfl
          have hbx : x ∉ xs := hxnd.1
          cases kb <;> cases hp : trivW true Z x <;> simp [hxa, Ne.symm hxa, hbx, hp] at ihl ⊢ <;> omega
        · cases hp : trivW true Z x <;> simp [hxa, Ne.symm hxa, hxb, Ne.symm hxb, hp] at ihl ⊢ <;> omega
  have hbS := hbase S hnd
  simp only [ha, hb, decide_true, Bool.and_true] at hbS
  rw [hlen_ins _ hcflt]
  cases hc1 : (!ka && trivW true Z a) <;> cases hc2 : (!kb && trivW true Z b) <;> cases hc3 : trivW true Z c <;>
    simp [hc1, hc2, hc3] at hbS ⊢ <;> omega

def isTrivStep (u : Bool) (Z : Nat) (S : List Nat) (a b c : Nat) : Bool :=
  trivW u Z a || trivW u Z b || trivW u Z c ||
    eqZ u Z c a || eqZ u Z c b || S.any (fun w => eqZ u Z c w)

def PORSteps (u : Bool) (Z T : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List (Nat × Nat × Nat × Bool × Bool) → Prop
  | _, _, _, _, S, [] => S = [T]
  | lkOut, lkA, lkB, lkOp, S, (a, b, d, ka, kb) :: rest =>
    S.Pairwise (· < ·) ∧
    a ∈ S ∧ b ∈ S ∧ a < b ∧ d < opsCount u ∧
    let c := stepVal u Z d a b
    !trivW u Z c = true ∧ c ∉ S ∧
    (lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
      lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d)))) ∧
    PORSteps u Z T c a b d (applyStep S a b c ka kb) rest

lemma porSteps_len_bound {u : Bool} {Z T lkOut lkA lkB lkOp : Nat}
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (h : PORSteps u Z T lkOut lkA lkB lkOp S steps) :
    S.length - 1 ≤ steps.length := by
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil => simp [PORSteps] at h; subst h; simp
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    rcases h with ⟨hs, ha, hb, hab, hd, hnt, hc, hpor, hrest⟩
    have ihr := ih hrest
    have hlf := (length_filter_erase2 (nodup_of_pairwise hs) (Nat.ne_of_lt hab) ha hb ka kb).2
    have hcf : stepVal u Z d a b ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
      fun h => hc (List.mem_filter.mp h).1
    have hlen : (applyStep S a b (stepVal u Z d a b) ka kb).length =
        (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 :=
      length_insSort_fresh hcf
    simp only [List.length_cons] at ihr ⊢
    omega

lemma stepVal_pairFail_step {u : Bool} {Z a b d p q : Nat} (hZ : Z ≤ full64)
    (hZp : Z.testBit p = true) (hZq : Z.testBit q = true) (hd : d < opsCount u)
    (hpq : if u then (a.testBit p == a.testBit q) && (b.testBit p == b.testBit q)
           else (!(a.testBit p) || a.testBit q) && (!(b.testBit p) || b.testBit q)) :
    let c := stepVal u Z d a b
    if u then c.testBit p == c.testBit q else !(c.testBit p) || c.testBit q := by
  have hp64 : p < 64 := by
    by_contra hc; have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ p)))
    rw [this] at hZp; exact Bool.noConfusion hZp
  have hq64 : q < 64 := by
    by_contra hc; have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ q)))
    rw [this] at hZq; exact Bool.noConfusion hZq
  unfold stepVal normZ
  cases hu : u <;> simp only [hu] at hpq hd ⊢
  · simp only [Bool.false_eq_true, ite_false, Nat.testBit_and, hZp, hZq, Bool.and_true,
      testBit_opU false d a b p hp64, testBit_opU false d a b q hq64]
    have h01 : d = 0 ∨ d = 1 := by simp [opsCount, hu] at hd; omega
    rcases h01 with rfl | rfl <;> revert hpq <;> cases a.testBit p <;> cases a.testBit q <;>
      cases b.testBit p <;> cases b.testBit q <;> decide
  · simp only [ite_true]
    have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by simp [opsCount, hu] at hd; omega
    have hap : (opU true d a b).testBit p = (opU true d a b).testBit q := by
      rw [testBit_opU true d a b p hp64, testBit_opU true d a b q hq64]
      rcases h4 with rfl | rfl | rfl | rfl <;> revert hpq <;>
        cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> decide
    rcases minComp_eq_or (and_idem_r (opU true d a b) Z) with hm | hm <;> rw [hm]
    · simp [Nat.testBit_and, hZp, hZq, hap]
    · simp [Nat.testBit_xor, Nat.testBit_and, hZp, hZq, hap]

lemma porSteps_pairFail {u : Bool} {Z T tab p q lkOut lkA lkB lkOp : Nat}
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hZ : Z ≤ full64) (hT : T = normZ u Z tab)
    (hZp : Z.testBit p = true) (hZq : Z.testBit q = true)
    (htp : tab.testBit p = true) (htq : tab.testBit q = false)
    (hpf : pairFail u S p q = true) :
    ¬ PORSteps u Z T lkOut lkA lkB lkOp S steps := by
  intro hpor
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil =>
    simp [PORSteps] at hpor; subst hpor
    unfold pairFail at hpf
    cases hu : u
    · simp only [hu, List.all_cons, List.all_nil, Bool.and_true] at hpf
      have hb : T.testBit p = false ∨ T.testBit q = true := by
        cases h1 : T.testBit p <;> cases h2 : T.testBit q <;> simp_all
      unfold normZ at hT; simp only [hu, Bool.false_eq_true, ite_false] at hT
      rw [hT, Nat.testBit_and, Nat.testBit_and, hZp, hZq, htp, htq] at hb
      simp at hb
    · simp only [hu, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hpf
      unfold normZ at hT; simp only [hu, ite_true] at hT
      rcases minComp_eq_or (and_idem_r tab Z) with hm | hm <;> rw [hm] at hT
      · rw [hT, Nat.testBit_and, Nat.testBit_and, hZp, hZq, htp, htq] at hpf; simp at hpf
      · rw [hT, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hZp, hZq, htp, htq] at hpf
        simp at hpf
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    rcases hpor with ⟨_, ha, hb, _, hd, _, _, _, hrest⟩
    apply ih _ hrest
    cases hu : u
    · simp only [pairFail, hu, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hpf ⊢
      intro x hx
      rw [mem_applyStep] at hx
      rcases hx with rfl | ⟨hxS, _⟩
      · have hstep := stepVal_pairFail_step hZ hZp hZq hd (by
          simp only [hu, Bool.false_eq_true, ite_false, Bool.and_eq_true]; exact ⟨hpf a ha, hpf b hb⟩)
        simpa [hu] using hstep
      · exact hpf x hxS
    · simp only [pairFail, hu, ↓reduceIte, List.all_eq_true] at hpf ⊢
      intro x hx
      rw [mem_applyStep] at hx
      rcases hx with rfl | ⟨hxS, _⟩
      · have hstep := stepVal_pairFail_step hZ hZp hZq hd (by
          simp only [hu, ite_true, Bool.and_eq_true]; exact ⟨hpf a ha, hpf b hb⟩)
        simpa [hu] using hstep
      · exact hpf x hxS

def countNZSteps (u : Bool) (Z Zr : Nat) :
    List Nat → List (Nat × Nat × Nat × Bool × Bool) → Nat
  | _, [] => 0
  | S, (a, b, d, ka, kb) :: rest =>
    let c := stepVal u Z d a b
    (if isTrivStep u Zr S a b c then 0 else 1) +
      countNZSteps u Z Zr (applyStep S a b c ka kb) rest

def countTrivSteps (u : Bool) (Z Zr : Nat) :
    List Nat → List (Nat × Nat × Nat × Bool × Bool) → Nat
  | _, [] => 0
  | S, (a, b, d, ka, kb) :: rest =>
    let c := stepVal u Z d a b
    (if isTrivStep u Zr S a b c then 1 else 0) +
      countTrivSteps u Z Zr (applyStep S a b c ka kb) rest

lemma count_split_steps (u : Bool) (Z Zr : Nat) (S : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)) :
    countNZSteps u Z Zr S steps + countTrivSteps u Z Zr S steps = steps.length := by
  induction steps generalizing S with
  | nil => simp [countNZSteps, countTrivSteps]
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    simp only [countNZSteps, countTrivSteps, List.length_cons]
    have h := ih (applyStep S a b (stepVal u Z d a b) ka kb)
    cases isTrivStep u Zr S a b (stepVal u Z d a b) <;> simp <;> omega

lemma zCount_le_trivSteps {u : Bool} {Z Zr T lkOut lkA lkB lkOp : Nat}
    (hZr : Zr ≤ full64) (hsubZ : Zr &&& Z = Zr)
    (hnt : !trivW u Zr T = true)
    {S : List Nat} {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hpor : PORSteps u Z T lkOut lkA lkB lkOp S steps) :
    zCount S Zr ≤ countTrivSteps u Z Zr S steps := by
  induction steps generalizing lkOut lkA lkB lkOp S with
  | nil =>
    simp [PORSteps] at hpor; subst hpor
    have htr : trivW true Zr T = false := by
      change (!trivW true Zr T) = true at hnt
      cases h : trivW true Zr T <;> simp_all
    simp [zCount, countTrivSteps, htr]
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    rcases hpor with ⟨hs, ha, hb, hab, hd, _, hc, _, hrest⟩
    have ihr := ih hrest
    have hzc := zCount_applyStep hs (Z := Zr) hab ha hb hc ka kb
    simp only [countTrivSteps]
    cases htr : isTrivStep u Zr S a b (stepVal u Z d a b)
    · have hta : trivW u Zr a = false := by
        by_contra h
        have h1 : trivW u Zr a = true := Bool.eq_true_of_not_eq_false h
        have htr1 : isTrivStep u Zr S a b (stepVal u Z d a b) = true := by simp [isTrivStep, h1]
        rw [htr1] at htr; exact Bool.noConfusion htr
      have htb : trivW u Zr b = false := by
        by_contra h
        have h1 : trivW u Zr b = true := Bool.eq_true_of_not_eq_false h
        have htr1 : isTrivStep u Zr S a b (stepVal u Z d a b) = true := by simp [isTrivStep, h1]
        rw [htr1] at htr; exact Bool.noConfusion htr
      have htc : trivW u Zr (stepVal u Z d a b) = false := by
        by_contra h
        have h1 : trivW u Zr (stepVal u Z d a b) = true := Bool.eq_true_of_not_eq_false h
        have htr1 : isTrivStep u Zr S a b (stepVal u Z d a b) = true := by simp [isTrivStep, h1]
        rw [htr1] at htr; exact Bool.noConfusion htr
      have hta1 : trivW true Zr a = false := by simpa [trivW] using hta
      have htb1 : trivW true Zr b = false := by simpa [trivW] using htb
      have htc1 : trivW true Zr (stepVal u Z d a b) = false := by simpa [trivW] using htc
      simp only [hta1, htb1, htc1, Bool.and_false, ↓reduceIte, Nat.sub_zero, Nat.add_zero] at hzc
      omega
    · simp only [↓reduceIte]
      have hboth : trivW true Zr a = true → trivW true Zr b = true →
          trivW true Zr (stepVal u Z d a b) = true := by
        intro ha_tr hb_tr
        have ha_u : trivW u Zr a = true := by simpa [trivW] using ha_tr
        have hnorm : normZ u Zr (stepVal u Z d a b) = stepVal u Zr d a b := by
          unfold stepVal; exact normZ_idem u hZr hsubZ
        have heq_u : trivW true Zr (stepVal u Z d a b) = trivW u Zr (stepVal u Zr d a b) := by
          change trivW u Zr (stepVal u Z d a b) = trivW u Zr (stepVal u Zr d a b)
          rw [← normZ_trivW u hZr (w := stepVal u Z d a b), hnorm]
        rw [heq_u]
        rcases stepVal_triv_in hZr hd (Or.inl ha_u) (b := b) with ht | he | he
        · exact ht
        · rw [eqZ_iff u hZr, normZ_stepVal hZr] at he
          rw [he, normZ_trivW u hZr]; exact ha_u
        · rw [eqZ_iff u hZr, normZ_stepVal hZr] at he
          rw [he, normZ_trivW u hZr]; simpa [trivW] using hb_tr
      cases ha_t : trivW true Zr a <;> cases hb_t : trivW true Zr b <;>
        cases hc_t : trivW true Zr (stepVal u Z d a b)
      all_goals
        try (have hcc := hboth ha_t hb_t; rw [hcc] at hc_t; exact Bool.noConfusion hc_t)
      all_goals
        (cases ka <;> cases kb <;> simp [ha_t, hb_t, hc_t] at hzc <;> omega)

lemma validProg_proj_from_por {u : Bool} {Z Zr T lkOut lkA lkB lkOp : Nat}
    (hZr : Zr ≤ full64) (hZ : Z ≤ full64) (hsubZ : Zr &&& Z = Zr)
    {S S_pool : List Nat} (hsub : ∀ w ∈ S, !trivW u Zr w = true → normZ u Zr w ∈ S_pool)
    {steps : List (Nat × Nat × Nat × Bool × Bool)}
    (hpor : PORSteps u Z T lkOut lkA lkB lkOp S steps)
    (hntT : !trivW u Zr T = true) :
    ∃ P' : List (Nat × Nat × Nat),
      P'.length ≤ countNZSteps u Z Zr S steps ∧
      ValidProg u Zr S_pool P' (normZ u Zr T) := by
  induction steps generalizing lkOut lkA lkB lkOp S S_pool with
  | nil =>
    simp [PORSteps] at hpor; subst hpor
    exact ⟨[], by simp [countNZSteps], hsub T List.mem_cons_self hntT⟩
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    rcases hpor with ⟨_, ha, hb, _, hd, _, _, _, hrest⟩
    let c := stepVal u Z d a b
    have hc_norm : normZ u Zr c = stepVal u Zr d a b := by
      unfold c stepVal; exact normZ_idem u hZr hsubZ
    simp only [countNZSteps]
    cases htr : isTrivStep u Zr S a b c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hta : !trivW u Zr a = true := by cases h : trivW u Zr a <;> simp_all [isTrivStep]
      have htb : !trivW u Zr b = true := by cases h : trivW u Zr b <;> simp_all [isTrivStep]
      obtain ⟨d', hd', hstp⟩ := stepVal_norm_inputs hZr hZr (Nat.and_self Zr) hd (a := a) (b := b)
      have hnc : normZ u Zr c = stepVal u Zr d' (normZ u Zr a) (normZ u Zr b) := hc_norm.trans hstp
      have haP : normZ u Zr a ∈ S_pool := hsub a ha hta
      have hbP : normZ u Zr b ∈ S_pool := hsub b hb htb
      obtain ⟨P', hPlen, hP⟩ := ih (S_pool := normZ u Zr c :: S_pool) (by
        intro w hw hwnt
        rw [mem_applyStep] at hw
        rcases hw with rfl | ⟨hwS, _⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub w hwS hwnt)) hrest
      refine ⟨(normZ u Zr a, normZ u Zr b, d') :: P', by simp; omega, ⟨haP, hbP, hd', ?_⟩⟩
      simpa [← hnc] using hP
    · simp only [↓reduceIte, Nat.zero_add]
      have hsame : ∀ w ∈ applyStep S a b c ka kb, !trivW u Zr w = true → normZ u Zr w ∈ S_pool := by
        intro w hw hwnt
        rw [mem_applyStep] at hw
        rcases hw with rfl | ⟨hwS, _⟩
        · unfold isTrivStep at htr
          simp only [Bool.or_eq_true, List.any_eq_true] at htr
          rcases htr with (((((ht | ht) | ht) | heq) | heq) | ⟨u1, hu1, heq⟩)
          · rcases stepVal_triv_in hZr hd (Or.inl ht) with hc0 | heq | heq
            · rw [← hc_norm, normZ_trivW u hZr] at hc0; rw [hc0] at hwnt; exact absurd hwnt (by decide)
            · rw [eqZ_iff u hZr, normZ_stepVal hZr] at heq
              rw [← hc_norm] at heq; rw [heq]; apply hsub a ha
              rw [← normZ_trivW u hZr (w := a), ← heq, normZ_trivW u hZr]; exact hwnt
            · rw [eqZ_iff u hZr, normZ_stepVal hZr] at heq
              rw [← hc_norm] at heq; rw [heq]; apply hsub b hb
              rw [← normZ_trivW u hZr (w := b), ← heq, normZ_trivW u hZr]; exact hwnt
          · rcases stepVal_triv_in hZr hd (Or.inr ht) with hc0 | heq | heq
            · rw [← hc_norm, normZ_trivW u hZr] at hc0; rw [hc0] at hwnt; exact absurd hwnt (by decide)
            · rw [eqZ_iff u hZr, normZ_stepVal hZr] at heq
              rw [← hc_norm] at heq; rw [heq]; apply hsub a ha
              rw [← normZ_trivW u hZr (w := a), ← heq, normZ_trivW u hZr]; exact hwnt
            · rw [eqZ_iff u hZr, normZ_stepVal hZr] at heq
              rw [← hc_norm] at heq; rw [heq]; apply hsub b hb
              rw [← normZ_trivW u hZr (w := b), ← heq, normZ_trivW u hZr]; exact hwnt
          · rw [ht] at hwnt; exact absurd hwnt (by decide)
          · rw [eqZ_iff u hZr] at heq; rw [heq]; apply hsub a ha
            rw [← normZ_trivW u hZr, ← heq, normZ_trivW u hZr]; exact hwnt
          · rw [eqZ_iff u hZr] at heq; rw [heq]; apply hsub b hb
            rw [← normZ_trivW u hZr, ← heq, normZ_trivW u hZr]; exact hwnt
          · rw [eqZ_iff u hZr] at heq; rw [heq]; apply hsub u1 hu1
            rw [← normZ_trivW u hZr, ← heq, normZ_trivW u hZr]; exact hwnt
        · exact hsub w hwS hwnt
      obtain ⟨P', hPlen, hP⟩ := ih hsame hrest
      exact ⟨P', by simpa [c] using hPlen, hP⟩

def stepLess (g1 g2 : Nat × Nat × Nat) : Bool :=
  g1.1 < g2.1 || (g1.1 == g2.1 && (g1.2.1 < g2.2.1 || (g1.2.1 == g2.2.1 && g1.2.2 < g2.2.2)))

def CleanProg (u : Bool) (Z : Nat) : List Nat → List (Nat × Nat × Nat) → Nat → Prop
  | S, [], T => T ∈ S
  | S, (a, b, d) :: rest, T =>
    a ∈ S ∧ b ∈ S ∧ a < b ∧ d < opsCount u ∧
    let c := stepVal u Z d a b
    !trivW u Z c = true ∧ c ∉ S ∧ CleanProg u Z (c :: S) rest T

lemma validProg_to_clean {u : Bool} {Z : Nat} (hZ : Z ≤ full64) {S_orig S_clean : List Nat}
    (hS : ∀ w ∈ S_orig, trivW u Z w = true ∨ w ∈ S_clean)
    (hS_norm : ∀ w ∈ S_clean, normZ u Z w = w ∧ !trivW u Z w = true)
    {P : List (Nat × Nat × Nat)} {T : Nat} (hntT : !trivW u Z T = true) (hnT : normZ u Z T = T)
    (hv : ValidProg u Z S_orig P T) :
    ∃ P' : List (Nat × Nat × Nat), P'.length ≤ P.length ∧ CleanProg u Z S_clean P' T := by
  induction P generalizing S_orig S_clean with
  | nil =>
    simp [ValidProg] at hv
    rcases hS T hv with ht | hm
    · rw [ht] at hntT; exact absurd hntT (by decide)
    · exact ⟨[], Nat.le_refl _, hm⟩
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    rcases hv with ⟨ha, hb, hd, hrest⟩
    let c := stepVal u Z d a b
    have hnorm_c : normZ u Z c = c := normZ_stepVal hZ
    have skip_step : (trivW u Z c = true ∨ c ∈ S_clean) →
        ∃ P', P'.length ≤ rest.length + 1 ∧ CleanProg u Z S_clean P' T := by
      intro hc_skip
      have hS2 : ∀ w ∈ c :: S_orig, trivW u Z w = true ∨ w ∈ S_clean := by
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hc_skip
        · exact hS w hw
      obtain ⟨P', hPlen, hP⟩ := ih hS2 hS_norm hrest
      exact ⟨P', Nat.le_succ_of_le hPlen, hP⟩
    rcases hS a ha with hta | haC
    · apply skip_step
      rcases stepVal_triv_in hZ hd (Or.inl hta) with htc | he | he
      · left; exact htc
      · rw [eqZ_iff u hZ, hnorm_c] at he
        rcases hS a ha with hta2 | haC2
        · left; rw [he, normZ_trivW u hZ]; exact hta2
        · right; rw [he, (hS_norm a haC2).1]; exact haC2
      · rw [eqZ_iff u hZ, hnorm_c] at he
        rcases hS b hb with htb2 | hbC2
        · left; rw [he, normZ_trivW u hZ]; exact htb2
        · right; rw [he, (hS_norm b hbC2).1]; exact hbC2
    · rcases hS b hb with htb | hbC
      · apply skip_step
        rcases stepVal_triv_in hZ hd (Or.inr htb) with htc | he | he
        · left; exact htc
        · right; rw [eqZ_iff u hZ, hnorm_c] at he; rw [he, (hS_norm a haC).1]; exact haC
        · rw [eqZ_iff u hZ, hnorm_c] at he
          rcases hS b hb with htb2 | hbC2
          · left; rw [he, normZ_trivW u hZ]; exact htb2
          · right; rw [he, (hS_norm b hbC2).1]; exact hbC2
      · by_cases hab_eq : a = b
        · subst hab_eq
          apply skip_step
          cases u
          · have h01 : d = 0 ∨ d = 1 := by unfold opsCount at hd; dsimp at hd; omega
            rcases h01 with rfl | rfl
            · right; have he : c = normZ false Z a := by
                unfold c stepVal normZ opU
                have haeq : (a &&& a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and]
                simp [haeq]
              rw [he, (hS_norm a haC).1]; exact haC
            · right; have he : c = normZ false Z a := by
                unfold c stepVal normZ opU
                have haeq : (a ||| a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and, Nat.testBit_or]
                simp [haeq]
              rw [he, (hS_norm a haC).1]; exact haC
          · have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by unfold opsCount at hd; dsimp at hd; omega
            rcases h4 with rfl | rfl | rfl | rfl
            · right; have he : c = normZ true Z a := by
                unfold c stepVal normZ opU
                have haeq : (a &&& a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and]
                simp [haeq]
              rw [he, (hS_norm a haC).1]; exact haC
            · right; have he : c = normZ true Z a := by
                unfold c stepVal normZ opU
                have haeq : (a ||| a) &&& Z = a &&& Z := by
                  apply Nat.eq_of_testBit_eq; intro p; simp [Nat.testBit_and, Nat.testBit_or]
                simp [haeq]
              rw [he, (hS_norm a haC).1]; exact haC
            · left
              have hz : opU true 2 a a &&& Z = 0 := by
                unfold opU; simp only [ite_true]
                apply Nat.eq_of_testBit_eq; intro p; rcases Nat.lt_or_ge p 64 with hp | hp
                · simp [Nat.testBit_and, testBit_xor_full hp]
                · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
                  have hZp := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
                  simp [Nat.testBit_and, hZp]
              have hm0 : minComp Z 0 = 0 := by unfold minComp; simp
              unfold c stepVal normZ trivW; simp [hz, hm0]
            · left
              have hz : opU true 3 a a &&& Z = 0 := by
                unfold opU
                apply Nat.eq_of_testBit_eq; intro p; rcases Nat.lt_or_ge p 64 with hp | hp
                · simp [Nat.testBit_and, testBit_xor_full hp]
                · have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
                  have hZp := Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ64 (Nat.pow_le_pow_right (by decide) hp))
                  simp [Nat.testBit_and, hZp]
              have hm0 : minComp Z 0 = 0 := by unfold minComp; simp
              unfold c stepVal normZ trivW; simp [hz, hm0]
        · cases htc : trivW u Z c
          · by_cases hcm : c ∈ S_clean
            · exact skip_step (Or.inr hcm)
            · have hS2 : ∀ w ∈ c :: S_orig, trivW u Z w = true ∨ w ∈ c :: S_clean := by
                intro w hw; simp only [List.mem_cons] at hw
                rcases hw with rfl | hw
                · right; exact List.mem_cons_self
                · rcases hS w hw with ht | hm
                  · left; exact ht
                  · right; exact List.mem_cons_of_mem _ hm
              have hS2_norm : ∀ w ∈ c :: S_clean, normZ u Z w = w ∧ !trivW u Z w = true := by
                intro w hw; simp only [List.mem_cons] at hw
                rcases hw with rfl | hw
                · exact ⟨hnorm_c, by simp [htc]⟩
                · exact hS_norm w hw
              obtain ⟨P', hPlen, hP⟩ := ih hS2 hS2_norm hrest
              rcases Nat.lt_or_ge a b with hab_lt | hab_gt
              · refine ⟨(a, b, d) :: P', Nat.succ_le_succ hPlen, haC, hbC, hab_lt, hd, by show !trivW u Z c = true; simp [htc], hcm, hP⟩
              · have hba_lt : b < a := by omega
                have hfl : stepVal u Z (flipOp u d) b a = c := (stepVal_flip hZ hd).symm
                refine ⟨(b, a, flipOp u d) :: P', Nat.succ_le_succ hPlen,
                  hbC, haC, hba_lt, flipOp_lt u hd, by show !trivW u Z (stepVal u Z (flipOp u d) b a) = true; simp [hfl, htc], by simp [hfl, hcm], ?_⟩
                simpa [hfl] using hP
          · exact skip_step (Or.inl htc)

def isUsed (w T : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => w == T
  | (a, b, _) :: rest => a == w || b == w || isUsed w T rest

def dropUnused1 (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Option (List (Nat × Nat × Nat))
  | [] => none
  | (a, b, d) :: rest =>
    if rest.isEmpty then none
    else if !isUsed (stepVal u Z d a b) T rest then some rest
    else (dropUnused1 u Z T rest).map (fun r => (a, b, d) :: r)

def chopAtT (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (a, b, d) :: rest =>
    if stepVal u Z d a b == T then [(a, b, d)] else (a, b, d) :: chopAtT u Z T rest

def lastIsT (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => False
  | [(a, b, d)] => stepVal u Z d a b = T
  | (a, b, d) :: rest => stepVal u Z d a b ≠ T ∧ lastIsT u Z T rest

lemma chopAtT_clean {u : Bool} {Z T : Nat} {S : List Nat} {P : List (Nat × Nat × Nat)}
    (hTS : T ∉ S) (hc : CleanProg u Z S P T) :
    let Pc := chopAtT u Z T P
    Pc.length ≤ P.length ∧ CleanProg u Z S Pc T ∧ lastIsT u Z T Pc := by
  induction P generalizing S with
  | nil => simp [CleanProg] at hc; exact absurd hc hTS
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    rcases hc with ⟨ha, hb, hab, hd, hnt, hcm, hrest⟩
    let c := stepVal u Z d a b
    simp only [chopAtT]
    by_cases hcT : (stepVal u Z d a b == T) = true
    · have hcTeq : c = T := Nat.eq_of_beq_eq_true hcT
      simp only [hcT, ↓reduceIte, List.length_singleton, lastIsT]
      exact ⟨by simp, ⟨ha, hb, hab, hd, hnt, hcm, hcTeq ▸ List.mem_cons_self⟩, hcTeq⟩
    · simp only [hcT, Bool.false_eq_true, ↓reduceIte]
      have hcNe : c ≠ T := fun h => hcT (by simp [c, h])
      have hTS2 : T ∉ c :: S := by
        intro h; rcases List.mem_cons.mp h with rfl | h
        · exact hcNe rfl
        · exact hTS h
      obtain ⟨hl, hcl, hlt⟩ := ih hTS2 hrest
      refine ⟨Nat.succ_le_succ hl, ⟨ha, hb, hab, hd, hnt, hcm, hcl⟩, ?_⟩
      cases hcp : chopAtT u Z T rest with
      | nil => simp [hcp, lastIsT] at hlt
      | cons _ _ => simp only [lastIsT]; rw [← hcp]; exact ⟨hcNe, hlt⟩

lemma dropUnused1_preserves {u : Bool} {Z T : Nat} {S : List Nat} {P P' : List (Nat × Nat × Nat)}
    (hc : CleanProg u Z S P T) (hl : lastIsT u Z T P) (hd1 : dropUnused1 u Z T P = some P') :
    P'.length + 1 = P.length ∧ CleanProg u Z S P' T ∧ lastIsT u Z T P' := by
  induction P generalizing S P' with
  | nil => simp [dropUnused1] at hd1
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    rcases hc with ⟨ha, hb, hab, hd, hnt, hcm, hrest⟩
    unfold dropUnused1 at hd1
    split_ifs at hd1 with h1 h2
    · injection hd1 with hP'
      subst hP'
      have hl_rest : lastIsT u Z T rest := by
        cases hrc : rest with
        | nil => simp [hrc] at h1
        | cons _ _ => rw [hrc] at hl; simp only [lastIsT] at hl; exact hl.2
      suffices ∀ (P0 : List (Nat × Nat × Nat)) (S0 : List Nat) (x : Nat),
          x ∉ S0 → !isUsed x T P0 = true → CleanProg u Z (x :: S0) P0 T →
          CleanProg u Z S0 P0 T by
        exact ⟨rfl, this rest S (stepVal u Z d a b) hcm h2 hrest, hl_rest⟩
      intro P0
      induction P0 with
      | nil =>
        intro S0 x hxs hnu hcl
        simp [isUsed] at hnu
        simp [CleanProg] at hcl ⊢
        rcases hcl with rfl | h
        · exact absurd rfl hnu
        · exact h
      | cons g rs ihr =>
        intro S0 x hxs hnu hcl
        rcases g with ⟨ga, gb, gd⟩
        simp only [isUsed, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq, not_or] at hnu
        rcases hcl with ⟨hga, hgb, hgab, hgd, hgnt, hgc, hgr⟩
        simp only [List.mem_cons] at hga hgb
        have hx_ne_a : ga ≠ x := hnu.1.1
        have hx_ne_b : gb ≠ x := hnu.1.2
        have hsw : ∀ w, w ∈ stepVal u Z gd ga gb :: x :: S0 ↔ w ∈ x :: stepVal u Z gd ga gb :: S0 := by
          intro w; simp [List.mem_cons]; tauto
        refine ⟨hga.resolve_left hx_ne_a, hgb.resolve_left hx_ne_b, hgab, hgd, hgnt,
          fun h => hgc (List.mem_cons_of_mem _ h), ihr (stepVal u Z gd ga gb :: S0) x
          (fun h => by rcases List.mem_cons.mp h with he | he; exact hgc (he ▸ List.mem_cons_self); exact hxs he)
          (by simp [Bool.eq_false_iff.mpr hnu.2]) (by
            suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat), (∀ w, w ∈ A ↔ w ∈ B) →
                CleanProg u Z A Q T → CleanProg u Z B Q T from
              this rs _ _ hsw hgr
            intro Q
            induction Q with
            | nil => intro A B hAB hA; exact (hAB T).mp hA
            | cons q qs ihq =>
              rcases q with ⟨qa, qb, qd⟩
              intro A B hAB ⟨qaA, qbA, qab, qd', qnt, qcm, qr⟩
              exact ⟨(hAB qa).mp qaA, (hAB qb).mp qbA, qab, qd', qnt,
                fun h => qcm ((hAB _).mpr h),
                ihq _ _ (fun w => by simp [List.mem_cons, hAB w]) qr⟩)⟩
    · rcases hopt : dropUnused1 u Z T rest with _ | r'
      · rw [hopt] at hd1; simp at hd1
      · rw [hopt] at hd1; injection hd1 with hP'; subst hP'
        have hl_rest : lastIsT u Z T rest := by
          cases hrc : rest with
          | nil => simp [hrc] at h1
          | cons _ _ => rw [hrc] at hl; simp only [lastIsT] at hl; exact hl.2
        obtain ⟨hln, hrc, hrl⟩ := ih hrest hl_rest hopt
        have hr'_ne : r' ≠ [] := by
          intro he; subst he; simp [lastIsT] at hrl
        refine ⟨by simp; omega, ⟨ha, hb, hab, hd, hnt, hcm, hrc⟩, ?_⟩
        cases hrc2 : r' with
        | nil => exact absurd hrc2 hr'_ne
        | cons _ _ =>
          rw [← hrc2]; simp only [lastIsT]
          refine ⟨?_, hrl⟩
          cases hrest2 : rest with
          | nil => simp [hrest2] at h1
          | cons _ _ => rw [hrest2] at hl; simp only [lastIsT] at hl; exact hl.1

def pruneUnusedLoop (u : Bool) (Z T : Nat) : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, P => P
  | n + 1, P => match dropUnused1 u Z T P with | none => P | some P' => pruneUnusedLoop u Z T n P'

lemma pruneUnusedLoop_spec {u : Bool} {Z T : Nat} {S : List Nat} :
    ∀ (n : Nat) (P : List (Nat × Nat × Nat)),
      P.length ≤ n → CleanProg u Z S P T → lastIsT u Z T P →
      let P' := pruneUnusedLoop u Z T n P
      P'.length ≤ P.length ∧ CleanProg u Z S P' T ∧ lastIsT u Z T P' ∧ dropUnused1 u Z T P' = none := by
  intro n
  induction n with
  | zero =>
    intro P hlen hc hl
    have : P = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst this; simp [lastIsT] at hl
  | succ m ih =>
    intro P hlen hc hl
    simp only [pruneUnusedLoop]
    cases hopt : dropUnused1 u Z T P with
    | none => exact ⟨Nat.le_refl _, hc, hl, hopt⟩
    | some P1 =>
      dsimp only
      obtain ⟨hln, hc1, hl1⟩ := dropUnused1_preserves hc hl hopt
      obtain ⟨hl2, hc2, hl2', hd2⟩ := ih P1 (by omega) hc1 hl1
      exact ⟨by omega, hc2, hl2', hd2⟩

def AllUsed (u : Bool) (Z T : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (a, b, d) :: rest => (rest = [] ∨ isUsed (stepVal u Z d a b) T rest = true) ∧ AllUsed u Z T rest

lemma dropUnused1_none_allUsed {u : Bool} {Z T : Nat} (P : List (Nat × Nat × Nat))
    (h : dropUnused1 u Z T P = none) : AllUsed u Z T P := by
  induction P with
  | nil => simp [AllUsed]
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    unfold dropUnused1 at h
    split_ifs at h with h1 h2
    · exact ⟨Or.inl (List.isEmpty_iff.mp h1), ih (by simp [List.isEmpty_iff.mp h1, dropUnused1])⟩
    · have hrest_none : dropUnused1 u Z T rest = none := by
        cases hopt : dropUnused1 u Z T rest <;> simp_all
      exact ⟨Or.inr (by cases hv : isUsed (stepVal u Z d a b) T rest <;> simp_all), ih hrest_none⟩

def porSwap1 (u : Bool) (Z : Nat) : List (Nat × Nat × Nat) → Option (List (Nat × Nat × Nat))
  | [] => none
  | [_] => none
  | g1 :: g2 :: rest =>
    let c1 := stepVal u Z g1.2.2 g1.1 g1.2.1
    if g2.1 != c1 && g2.2.1 != c1 && stepLess g2 g1 then
      some (g2 :: g1 :: rest)
    else
      (porSwap1 u Z (g2 :: rest)).map (fun r => g1 :: r)

def invsAhead (g : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | h :: hs => (if stepLess h g then 1 else 0) + invsAhead g hs

def invCount : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | g :: gs => invsAhead g gs + invCount gs

lemma invCount_le_sq (P : List (Nat × Nat × Nat)) : invCount P ≤ P.length * P.length := by
  have hi : ∀ g l, invsAhead g l ≤ l.length := by
    intro g l; induction l with
    | nil => simp [invsAhead]
    | cons x xs ih => simp [invsAhead]; split_ifs <;> omega
  induction P with
  | nil => simp [invCount]
  | cons x xs ih =>
    simp only [invCount, List.length_cons]
    have h1 := hi x xs
    nlinarith

lemma invsAhead_cons_comm (g x y : Nat × Nat × Nat) (l : List (Nat × Nat × Nat)) :
    invsAhead g (x :: y :: l) = invsAhead g (y :: x :: l) := by
  simp [invsAhead]; omega

lemma stepLess_asymm {g1 g2 : Nat × Nat × Nat} (h : stepLess g2 g1 = true) :
    stepLess g1 g2 = false := by
  unfold stepLess at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, not_lt]
  rcases h with h1 | ⟨heq1, h2 | ⟨heq2, h3⟩⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
  · exact ⟨by omega, Or.inr ⟨by omega, Or.inr (by omega)⟩⟩

lemma invCount_porSwap1 {u : Bool} {Z : Nat} {P P' : List (Nat × Nat × Nat)}
    (h : porSwap1 u Z P = some P') : P'.length = P.length ∧ invCount P' + 1 ≤ invCount P := by
  induction P generalizing P' with
  | nil => simp [porSwap1] at h
  | cons g1 r1 ih =>
    cases r1 with
    | nil => simp [porSwap1] at h
    | cons g2 rest =>
      unfold porSwap1 at h
      dsimp only at h
      split_ifs at h with hcond
      · injection h with hP'; subst hP'
        simp only [Bool.and_eq_true] at hcond
        have hsl : stepLess g2 g1 = true := hcond.2
        have hn : stepLess g1 g2 = false := stepLess_asymm hsl
        simp only [invCount, invsAhead, List.length_cons, hsl, hn, invsAhead_cons_comm g1]
        have : ∀ l, invsAhead g1 (g2 :: l) = (if stepLess g2 g1 then 1 else 0) + invsAhead g1 l := fun _ => rfl
        simp [invsAhead, hsl, hn]
        omega
      · cases hopt : porSwap1 u Z (g2 :: rest) with
        | none => rw [hopt] at h; simp at h
        | some r2 =>
          rw [hopt] at h; injection h with hP'; subst hP'
          obtain ⟨hl, hi⟩ := ih hopt
          have hinvs_perm : ∀ (x : Nat × Nat × Nat) (A B : List (Nat × Nat × Nat)),
              porSwap1 u Z A = some B → invsAhead x B = invsAhead x A := by
            intro x A
            induction A with
            | nil => intro B hB; simp [porSwap1] at hB
            | cons a1 ar ihA =>
              intro B hB
              cases ar with
              | nil => simp [porSwap1] at hB
              | cons a2 as =>
                unfold porSwap1 at hB
                dsimp only at hB
                split_ifs at hB
                · injection hB with hB'; subst hB'; exact (invsAhead_cons_comm x a1 a2 as).symm
                · cases hopt2 : porSwap1 u Z (a2 :: as) with
                  | none => rw [hopt2] at hB; simp at hB
                  | some bs =>
                    rw [hopt2] at hB; injection hB with hB'; subst hB'
                    simp only [invsAhead, ihA bs hopt2]
          refine ⟨by simp [hl], ?_⟩
          change invsAhead g1 r2 + invCount r2 + 1 ≤ invsAhead g1 (g2 :: rest) + invCount (g2 :: rest)
          rw [hinvs_perm g1 (g2 :: rest) r2 hopt]
          omega

lemma porSwap1_preserves {u : Bool} {Z T : Nat} {S : List Nat} {P P' : List (Nat × Nat × Nat)}
    (hc : CleanProg u Z S P T) (hl : lastIsT u Z T P) (hau : AllUsed u Z T P)
    (hs : porSwap1 u Z P = some P') :
    CleanProg u Z S P' T ∧ lastIsT u Z T P' ∧ AllUsed u Z T P' := by
  induction P generalizing S P' with
  | nil => simp [porSwap1] at hs
  | cons g1 r1 ih =>
    cases r1 with
    | nil => simp [porSwap1] at hs
    | cons g2 rest =>
      rcases g1 with ⟨a1, b1, d1⟩
      rcases g2 with ⟨a2, b2, d2⟩
      rcases hc with ⟨ha1, hb1, hab1, hd1, hnt1, hc1, ha2, hb2, hab2, hd2, hnt2, hc2, hrest⟩
      unfold porSwap1 at hs
      dsimp only at hs
      split_ifs at hs with hcond
      · injection hs with hP'; subst hP'
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        have ha2_ne : a2 ≠ stepVal u Z d1 a1 b1 := hcond.1.1
        have hb2_ne : b2 ≠ stepVal u Z d1 a1 b1 := hcond.1.2
        simp only [List.mem_cons] at ha2 hb2 hc2
        have ha2S : a2 ∈ S := ha2.resolve_left ha2_ne
        have hb2S : b2 ∈ S := hb2.resolve_left hb2_ne
        have hc2_ne : stepVal u Z d2 a2 b2 ≠ stepVal u Z d1 a1 b1 := fun h => hc2 (Or.inl h)
        have hc2S : stepVal u Z d2 a2 b2 ∉ S := fun h => hc2 (Or.inr h)
        have ha1_ne2 : a1 ≠ stepVal u Z d2 a2 b2 := fun h => hc2S (h ▸ ha1)
        have hb1_ne2 : b1 ≠ stepVal u Z d2 a2 b2 := fun h => hc2S (h ▸ hb1)
        have hc1_not : stepVal u Z d1 a1 b1 ∉ stepVal u Z d2 a2 b2 :: S := by
          intro h; rcases List.mem_cons.mp h with h | h
          · exact hc2_ne h.symm
          · exact hc1 h
        have hsw : ∀ w, w ∈ stepVal u Z d1 a1 b1 :: stepVal u Z d2 a2 b2 :: S ↔
            w ∈ stepVal u Z d2 a2 b2 :: stepVal u Z d1 a1 b1 :: S := by
          intro w; simp [List.mem_cons]; tauto
        have hrest' : CleanProg u Z (stepVal u Z d1 a1 b1 :: stepVal u Z d2 a2 b2 :: S) rest T := by
          suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat), (∀ w, w ∈ A ↔ w ∈ B) →
              CleanProg u Z A Q T → CleanProg u Z B Q T from
            this rest _ _ (fun w => (hsw w).symm) hrest
          intro Q; induction Q with
          | nil => intro A B hAB hA; exact (hAB T).mp hA
          | cons q qs ihq =>
            rcases q with ⟨qa, qb, qd⟩
            intro A B hAB ⟨qaA, qbA, qab, qd', qnt, qcm, qr⟩
            exact ⟨(hAB qa).mp qaA, (hAB qb).mp qbA, qab, qd', qnt,
              fun h => qcm ((hAB _).mpr h),
              ihq _ _ (fun w => by simp [List.mem_cons, hAB w]) qr⟩
        have hrest_ne : rest ≠ [] := by
          intro hr_eq; subst hr_eq
          rcases hau.1 with he | hu
          · simp at he
          · simp [isUsed] at hu
            rcases hu with (h | h) | h
            · exact ha2_ne h
            · exact hb2_ne h
            · exact hl.1 h
        have hl1 : stepVal u Z d1 a1 b1 ≠ T := hl.1
        have hl2 : stepVal u Z d2 a2 b2 ≠ T := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => rw [hrc] at hl; exact hl.2.1
        have hlr : lastIsT u Z T rest := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => rw [hrc] at hl; exact hl.2.2
        have hlt_new : lastIsT u Z T ((a2, b2, d2) :: (a1, b1, d1) :: rest) := by
          cases hrc : rest with
          | nil => exact absurd hrc hrest_ne
          | cons _ _ => simp only [lastIsT]; rw [← hrc]; exact ⟨hl2, hl1, hlr⟩
        have hau1 : isUsed (stepVal u Z d1 a1 b1) T rest = true := by
          rcases hau.1 with he | hu
          · cases he
          · simp only [isUsed, Bool.or_eq_true, beq_iff_eq] at hu
            rcases hu with (h | h) | h
            · exact absurd h ha2_ne
            · exact absurd h hb2_ne
            · exact h
        have hau2 : isUsed (stepVal u Z d2 a2 b2) T ((a1, b1, d1) :: rest) = true := by
          rcases hau.2.1 with he | hu
          · exact absurd he hrest_ne
          · simp only [isUsed, Bool.or_eq_true, beq_iff_eq]
            exact Or.inr hu
        refine ⟨⟨ha2S, hb2S, hab2, hd2, hnt2, hc2S,
          List.mem_cons_of_mem _ ha1, List.mem_cons_of_mem _ hb1, hab1, hd1, hnt1, hc1_not, hrest'⟩,
          hlt_new, ⟨Or.inr hau2, ⟨Or.inr hau1, hau.2.2⟩⟩⟩
      · cases hopt : porSwap1 u Z ((a2, b2, d2) :: rest) with
        | none => rw [hopt] at hs; simp at hs
        | some r2 =>
          rw [hopt] at hs; injection hs with hP'; subst hP'
          have hl2 : lastIsT u Z T ((a2, b2, d2) :: rest) := hl.2
          obtain ⟨hc2', hl2', hau2'⟩ := ih ⟨ha2, hb2, hab2, hd2, hnt2, hc2, hrest⟩ hl2 hau.2 hopt
          have hc_eq_len := (invCount_porSwap1 hopt).1
          have hr2_ne : r2 ≠ [] := by intro he; rw [he] at hc_eq_len; simp at hc_eq_len
          have hau1_new : isUsed (stepVal u Z d1 a1 b1) T r2 = true := by
            suffices ∀ A B, porSwap1 u Z A = some B → ∀ x, isUsed x T A = isUsed x T B by
              rcases hau.1 with he | hu
              · cases he
              · rw [← this _ _ hopt]; exact hu
            intro A
            induction A with
            | nil => intro B hB; simp [porSwap1] at hB
            | cons u1 us ihA =>
              intro B hB x
              cases us with
              | nil => simp [porSwap1] at hB
              | cons u2 vs =>
                rcases u1 with ⟨u1a, u1b, u1d⟩
                rcases u2 with ⟨u2a, u2b, u2d⟩
                unfold porSwap1 at hB; dsimp only at hB
                split_ifs at hB
                · injection hB with hB'; subst hB'
                  apply Bool.eq_iff_iff.mpr; simp only [isUsed, Bool.or_eq_true]; tauto
                · cases ho : porSwap1 u Z ((u2a, u2b, u2d) :: vs) with
                  | none => rw [ho] at hB; simp at hB
                  | some bs =>
                    rw [ho] at hB; injection hB with hB'; subst hB'
                    change (u1a == x || u1b == x || isUsed x T ((u2a, u2b, u2d) :: vs)) =
                      (u1a == x || u1b == x || isUsed x T bs)
                    rw [ihA bs ho x]
          refine ⟨⟨ha1, hb1, hab1, hd1, hnt1, hc1, hc2'⟩, ?_, ⟨Or.inr hau1_new, hau2'⟩⟩
          cases hr2c : r2 with
          | nil => exact absurd hr2c hr2_ne
          | cons _ _ => rw [← hr2c]; simp only [lastIsT]; exact ⟨hl.1, hl2'⟩

def porSortLoop (u : Bool) (Z : Nat) : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, P => P
  | n + 1, P => match porSwap1 u Z P with | none => P | some P' => porSortLoop u Z n P'

lemma porSortLoop_spec {u : Bool} {Z T : Nat} {S : List Nat} :
    ∀ (n : Nat) (P : List (Nat × Nat × Nat)),
      invCount P ≤ n → CleanProg u Z S P T → lastIsT u Z T P → AllUsed u Z T P →
      let P' := porSortLoop u Z n P
      P'.length = P.length ∧ CleanProg u Z S P' T ∧ lastIsT u Z T P' ∧ AllUsed u Z T P' ∧ porSwap1 u Z P' = none := by
  intro n
  induction n with
  | zero =>
    intro P hi hc hl hau
    have h0 : invCount P = 0 := Nat.le_zero.mp hi
    have hn : porSwap1 u Z P = none := by
      cases hopt : porSwap1 u Z P with
      | none => rfl
      | some P1 =>
        have := (invCount_porSwap1 hopt).2
        omega
    exact ⟨rfl, hc, hl, hau, hn⟩
  | succ m ih =>
    intro P hi hc hl hau
    simp only [porSortLoop]
    cases hopt : porSwap1 u Z P with
    | none => exact ⟨rfl, hc, hl, hau, hopt⟩
    | some P1 =>
      obtain ⟨hln, hi1⟩ := invCount_porSwap1 hopt
      obtain ⟨hc1, hl1, hau1⟩ := porSwap1_preserves hc hl hau hopt
      obtain ⟨hl2, hc2, hl2', hau2, hn2⟩ := ih P1 (by omega) hc1 hl1 hau1
      exact ⟨hl2.trans hln, hc2, hl2', hau2, hn2⟩

lemma pairwise_eq_of_mem_iff {a b : List Nat} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact absurd ((h y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    cases b with
    | nil => exact absurd ((h x).mp List.mem_cons_self) (by simp)
    | cons y ys =>
      have hx_ne : x ∉ xs := fun hm => Nat.lt_irrefl x (List.rel_of_pairwise_cons ha hm)
      have hy_ne : y ∉ ys := fun hm => Nat.lt_irrefl y (List.rel_of_pairwise_cons hb hm)
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with rfl | hxs
        · rfl
        · have hyx : y ∈ x :: xs := (h y).mpr List.mem_cons_self
          rcases List.mem_cons.mp hyx with h1 | h2
          · exact h1.symm
          · have hlt1 := List.rel_of_pairwise_cons hb hxs
            have hlt2 := List.rel_of_pairwise_cons ha h2
            omega
      subst hxy
      congr 1
      apply ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
      intro z
      have hz := h z
      simp only [List.mem_cons] at hz
      constructor <;> intro hm
      · rcases hz.mp (Or.inr hm) with rfl | hy
        · exact absurd hm hx_ne
        · exact hy
      · rcases hz.mpr (Or.inr hm) with rfl | hx
        · exact absurd hm hy_ne
        · exact hx

lemma ne_of_stepLess_false {a1 b1 d1 a2 b2 d2 : Nat}
    (hne : ¬ (a1 = a2 ∧ b1 = b2 ∧ d1 = d2))
    (hns : stepLess (a2, b2, d2) (a1, b1, d1) = false) :
    stepLess (a1, b1, d1) (a2, b2, d2) = true := by
  unfold stepLess at hns ⊢
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, not_lt] at hns
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases Nat.lt_or_eq_of_le hns.1 with h1 | h1
  · exact Or.inl h1
  · right; refine ⟨h1, ?_⟩
    have hns2 : a2 ≠ a1 ∨ b1 ≤ b2 ∧ (b2 ≠ b1 ∨ d1 ≤ d2) := by
      rcases hns.2 with hn | ⟨hbe, hn2⟩
      · exact Or.inl hn
      · exact Or.inr ⟨hbe, hn2⟩
    rcases hns2 with hn | ⟨hble, hrest⟩
    · exact absurd h1.symm hn
    · rcases Nat.lt_or_eq_of_le hble with hb | hb
      · exact Or.inl hb
      · right; refine ⟨hb, ?_⟩
        rcases hrest with hn | hdle
        · exact absurd hb.symm hn
        · omega

lemma porClean_to_PORSteps {u : Bool} {Z T : Nat} :
    ∀ {P : List (Nat × Nat × Nat)} {S_pool : List Nat} (lkOut lkA lkB lkOp : Nat),
      S_pool.Pairwise (· < ·) → T ∉ S_pool →
      CleanProg u Z S_pool P T → lastIsT u Z T P → AllUsed u Z T P →
      porSwap1 u Z P = none →
      (P = [] ∨ lkOut = 0 ∨
        match P with
        | [] => True
        | (a, b, d) :: _ => lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
            lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d)))) →
      ∃ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
        S₀ = S_pool.filter (fun w => isUsed w T P) ∧
        PORSteps u Z T lkOut lkA lkB lkOp S₀ steps ∧ steps.length = P.length := by
  intro P
  induction P with
  | nil =>
    intro S_pool _ _ _ _ _ _ hc hl _ _ _
    simp [lastIsT] at hl
  | cons st rest ih =>
    intro S_pool lkOut lkA lkB lkOp hSpw hTS hc hl hau hp hlk
    rcases st with ⟨a, b, d⟩
    rcases hc with ⟨ha, hb, hab, hd, hnt, hcm, hrest⟩
    let c := stepVal u Z d a b
    let S₀ := S_pool.filter (fun w => isUsed w T ((a, b, d) :: rest))
    have hS0_pw : S₀.Pairwise (· < ·) := hSpw.filter _
    have haS0 : a ∈ S₀ := List.mem_filter.mpr ⟨ha, by simp [isUsed]⟩
    have hbS0 : b ∈ S₀ := List.mem_filter.mpr ⟨hb, by simp [isUsed]⟩
    have hcS0 : c ∉ S₀ := fun h => hcm (List.mem_filter.mp h).1
    have hpor_now : lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
        lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d))) := by
      rcases hlk with h | h | h
      · cases h
      · exact Or.inl h
      · exact h
    let ka := isUsed a T rest
    let kb := isUsed b T rest
    cases hrc : rest with
    | nil =>
      subst hrc
      have hcT : c = T := hl
      have hka_f : ka = false := by
        simp only [ka, isUsed, beq_eq_false_iff_ne]
        intro heq; subst heq; exact hTS ha
      have hkb_f : kb = false := by
        simp only [kb, isUsed, beq_eq_false_iff_ne]
        intro heq; subst heq; exact hTS hb
      have hnxt_eq : applyStep S₀ a b c ka kb = [T] := by
        apply pairwise_eq_of_mem_iff (pairwise_applyStep hS0_pw) (List.pairwise_singleton _ _)
        intro x
        rw [mem_applyStep, List.mem_singleton]
        constructor
        · rintro (rfl | ⟨hx, h1, h2⟩)
          · exact hcT
          · have hx_used := (List.mem_filter.mp hx).2
            simp only [isUsed, Bool.or_eq_true, beq_iff_eq] at hx_used
            rcases hx_used with (rfl | rfl) | rfl
            · rcases h1 with hne | hk
              · exact absurd rfl hne
              · rw [hk] at hka_f; cases hka_f
            · rcases h2 with hne | hk
              · exact absurd rfl hne
              · rw [hk] at hkb_f; cases hkb_f
            · exact rfl
        · intro rfl; left; exact hcT.symm
      refine ⟨S₀, [(a, b, d, ka, kb)], rfl, ?_, by simp⟩
      refine ⟨hS0_pw, haS0, hbS0, hab, hd, hnt, hcS0, hpor_now, ?_⟩
      simpa [PORSteps, c, hnxt_eq]
    | cons g2 rest2 =>
      subst hrc
      rcases g2 with ⟨a2, b2, d2⟩
      have hl_rest : lastIsT u Z T ((a2, b2, d2) :: rest2) := hl.2
      have hrest_por : porSwap1 u Z ((a2, b2, d2) :: rest2) = none := by
        unfold porSwap1 at hp; dsimp only at hp
        split_ifs at hp
        cases hopt : porSwap1 u Z ((a2, b2, d2) :: rest2) <;> simp_all
      have hcond2 : a2 = c ∨ b2 = c ∨
          (a < a2 ∨ (a = a2 ∧ (b < b2 ∨ (b = b2 ∧ d < d2)))) := by
        unfold porSwap1 at hp; dsimp only at hp
        split_ifs at hp with hcond
        have hnot : ¬ (a2 ≠ c ∧ b2 ≠ c ∧ stepLess (a2, b2, d2) (a, b, d) = true) := by
          intro hh
          have : (a2 != c && b2 != c && stepLess (a2, b2, d2) (a, b, d)) = true := by
            simp [hh.1, hh.2.1, hh.2.2]
          exact hcond this
        by_cases ha2c : a2 = c
        · exact Or.inl ha2c
        · by_cases hb2c : b2 = c
          · exact Or.inr (Or.inl hb2c)
          · right; right
            have hns : stepLess (a2, b2, d2) (a, b, d) = false := by
              cases hst : stepLess (a2, b2, d2) (a, b, d)
              · rfl
              · exact absurd ⟨ha2c, hb2c, hst⟩ hnot
            have hne : ¬ (a = a2 ∧ b = b2 ∧ d = d2) := by
              rintro ⟨rfl, rfl, rfl⟩
              exact hrest.2.2.2.2.2.1 List.mem_cons_self
            have hsl := ne_of_stepLess_false hne hns
            unfold stepLess at hsl
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsl
            exact hsl
      let S1 := insSort c S_pool
      have hS1_pw : S1.Pairwise (· < ·) := pairwise_insSort hSpw
      have hTS1 : T ∉ S1 := by
        intro hm; rw [mem_insSort] at hm
        rcases hm with rfl | h
        · exact hl.1 rfl
        · exact hTS h
      have hsw : ∀ w, w ∈ c :: S_pool ↔ w ∈ S1 := fun w => by rw [mem_insSort, List.mem_cons]
      have hrest_clean : CleanProg u Z S1 ((a2, b2, d2) :: rest2) T := by
        suffices ∀ (Q : List (Nat × Nat × Nat)) (A B : List Nat), (∀ w, w ∈ A ↔ w ∈ B) →
            CleanProg u Z A Q T → CleanProg u Z B Q T from
          this _ _ _ hsw hrest
        intro Q; induction Q with
        | nil => intro A B hAB hA; exact (hAB T).mp hA
        | cons q qs ihq =>
          rcases q with ⟨qa, qb, qd⟩
          intro A B hAB ⟨qaA, qbA, qab, qd', qnt, qcm, qr⟩
          exact ⟨(hAB qa).mp qaA, (hAB qb).mp qbA, qab, qd', qnt,
            fun h => qcm ((hAB _).mpr h),
            ihq _ _ (fun w => by simp [List.mem_cons, hAB w]) qr⟩
      obtain ⟨S1', steps', hS1'_eq, hpor', hslen'⟩ := ih c a b d hS1_pw hTS1 hrest_clean hl_rest hau.2 hrest_por
        (Or.inr (Or.inr (by dsimp only; exact Or.inr hcond2)))
      have hnxt_eq : applyStep S₀ a b c ka kb = S1' := by
        rw [hS1'_eq]
        apply pairwise_eq_of_mem_iff (pairwise_applyStep hS0_pw) (hS1_pw.filter _)
        intro x
        dsimp only [S1]
        rw [mem_applyStep]; rw [List.mem_filter]; rw [List.mem_filter, mem_insSort]
        simp only [isUsed, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro (rfl | ⟨hx, h1, h2⟩)
          · refine ⟨Or.inl rfl, ?_⟩
            rcases hau.1 with he | hu
            · contradiction
            · simpa [isUsed] using hu
          · rcases hx with ⟨hxP, hxU⟩
            refine ⟨Or.inr hxP, ?_⟩
            rcases hxU with (rfl | rfl) | hrem
            · rcases h1 with hne | hk
              · exact absurd rfl hne
              · simpa [ka, isUsed] using hk
            · rcases h2 with hne | hk
              · exact absurd rfl hne
              · simpa [kb, isUsed] using hk
            · exact hrem
        · rintro ⟨rfl | hxP, hxU⟩
          · left; rfl
          · right
            have hxa : x ≠ a ∨ ka = true := by
              by_cases he : x = a
              · subst he; right; simpa [ka, isUsed] using hxU
              · left; exact he
            have hxb : x ≠ b ∨ kb = true := by
              by_cases he : x = b
              · subst he; right; simpa [kb, isUsed] using hxU
              · left; exact he
            exact ⟨⟨hxP, Or.inr hxU⟩, hxa, hxb⟩
      refine ⟨S₀, (a, b, d, ka, kb) :: steps', rfl, ?_, by simp [hslen']⟩
      refine ⟨hS0_pw, haS0, hbS0, hab, hd, hnt, hcS0, hpor_now, ?_⟩
      simpa [c, hnxt_eq] using hpor'

lemma validProg_to_PORSteps {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    (hnt : !trivW u Z tab = true) (hTnot : normZ u Z tab ∉ varsSorted u Z)
    {P : List (Nat × Nat × Nat)} (hv : ValidProg u Z (varsOf u Z) P (normZ u Z tab)) :
    ∃ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
      (∀ w ∈ S₀, w ∈ varsSorted u Z) ∧ S₀.Pairwise (· < ·) ∧
      PORSteps u Z (normZ u Z tab) 0 0 0 0 S₀ steps ∧ steps.length ≤ P.length := by
  let ZV := varsSorted u Z
  let T := normZ u Z tab
  have hS : ∀ w ∈ varsOf u Z, trivW u Z w = true ∨ w ∈ ZV := fun w hw => Or.inr (mem_dedupSort.mpr hw)
  have hS_norm : ∀ w ∈ ZV, normZ u Z w = w ∧ !trivW u Z w = true := by
    intro w hw
    have hwv := mem_dedupSort.mp hw
    unfold varsOf at hwv
    rw [List.mem_filter, List.mem_map] at hwv
    rcases hwv with ⟨⟨x, _, rfl⟩, hntw⟩
    exact ⟨normZ_idem u hZ (Nat.and_self Z), hntw⟩
  have hnT : normZ u Z T = T := normZ_idem u hZ (Nat.and_self Z)
  have hntT : !trivW u Z T = true := by simpa [T, normZ_trivW u hZ] using hnt
  obtain ⟨P1, hPlen1, hc1⟩ := validProg_to_clean hZ hS hS_norm hntT hnT hv
  obtain ⟨hPlen2, hc2, hl2⟩ := chopAtT_clean hTnot hc1
  let P2 := chopAtT u Z T P1
  have hPr := pruneUnusedLoop_spec P2.length P2 (Nat.le_refl _) hc2 hl2
  let P3 := pruneUnusedLoop u Z T P2.length P2
  have hau3 := dropUnused1_none_allUsed P3 hPr.2.2.2
  have hPs := porSortLoop_spec (P3.length * P3.length) P3 (invCount_le_sq P3) hPr.2.1 hPr.2.2.1 hau3
  let P4 := porSortLoop u Z (P3.length * P3.length) P3
  obtain ⟨S₀, steps, hS0_eq, hpor, hslen⟩ := porClean_to_PORSteps 0 0 0 0
    (dedupSort_pairwise (varsOf u Z)) hTnot hPs.2.1 hPs.2.2.1 hPs.2.2.2.1 hPs.2.2.2.2 (Or.inr (Or.inl rfl))
  have hS0pw : S₀.Pairwise (· < ·) := by rw [hS0_eq]; exact (dedupSort_pairwise (varsOf u Z)).filter _
  have hS0mem : ∀ w ∈ S₀, w ∈ ZV := fun w hw => by rw [hS0_eq] at hw; exact (List.mem_filter.mp hw).1
  have hl1 : P4.length = P3.length := hPs.1
  have hl2_len : P3.length ≤ P2.length := hPr.1
  have hPlen2' : P2.length ≤ P1.length := hPlen2
  have hslen' : steps.length = P4.length := hslen
  exact ⟨S₀, steps, hS0mem, hS0pw, hpor, by omega⟩

def kpList : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

lemma lowU_to_circ_lb {u : Bool} {tab V : Nat} (hLow : LowU u full64 tab V)
    (hnt : !trivW u full64 tab = true) :
    ∀ C : Circuit, FanInTwo C →
      (u = false → ∀ g ∈ C.gates, isNotG g = false) →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x) →
      V ≤ C.gates.countP (fun g => !isNotG g) := by
  intro C hF hno hcmp
  obtain ⟨P, hPlen, hP⟩ := circuit_to_ValidProg hF hno hcmp hnt
  exact le_trans (hLow P hP) hPlen

abbrev GateList := List (Nat × Nat × Nat)

abbrev Position := List Nat × Nat × Nat × Nat × Nat

def excluded (Z tab budget : Nat) : Position → Prop
  | (state,o,a,b,d) => ∀ path, path.length ≤ budget →
      PORSteps true Z (normZ true Z tab) o a b d state path → False

def prefixPool (Z : Nat) (pool : List Nat) : GateList → List Nat
  | [] => pool
  | (a,b,d)::ds => prefixPool Z (stepVal true Z d a b :: pool) ds

def prefixOK (Z : Nat) (pool : List Nat) : GateList → Bool
  | [] => true
  | (a,b,d)::ds => pool.contains a && pool.contains b && decide (d < 4) &&
      prefixOK Z (stepVal true Z d a b :: pool) ds

lemma usePrefix (Z : Nat) (head : GateList) (pool : List Nat) (tail : GateList) (target : Nat)
    (h : prefixOK Z pool head = true)
    (hv : ValidProg true Z (prefixPool Z pool head) tail target) :
    ValidProg true Z pool (head ++ tail) target := by
  induction head generalizing pool with
  | nil => exact hv
  | cons g gs ih =>
    rcases g with ⟨a,b,d⟩
    simp only [prefixOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,ih _ h.2 hv⟩

def bankLower (Z tab : Nat) (pool : List Nat) (l : Nat) : Prop :=
  ∀ p, ValidProg true Z pool p (normZ true Z tab) → l ≤ p.length

lemma lift_restriction {Z tab small lower budget o a b d : Nat}
    {state pool : List Nat} {setup : GateList}
    (hz : Z ≤ full64) (hr : small ≤ full64) (hs : small &&& Z = small)
    (hnt : !trivW true small tab = true) (hbound : bankLower small tab pool lower)
    (hsetup : prefixOK small pool setup = true)
    (hcover : state.all (fun w => trivW true small w ||
      (prefixPool small pool setup).contains (normZ true small w)) = true)
    (hcost : budget + setup.length < lower + zCount state small) :
    excluded Z tab budget (state,o,a,b,d) := by
  intro path hlen hpor
  have ht : !trivW true small (normZ true Z tab) = true := by
    rw [← normZ_trivW true hr, normZ_idem true hr hs, normZ_trivW true hr]
    exact hnt
  have hsupply (w) (hw : w ∈ state) (hn : !trivW true small w = true) :
      normZ true small w ∈ prefixPool small pool setup := by
    have h := List.all_eq_true.mp hcover w hw
    have ht0 : trivW true small w = false := by cases eqn : trivW true small w <;> simp_all
    simpa [ht0] using h
  obtain ⟨p,hp,hv⟩ := validProg_proj_from_por hr hz hs hsupply hpor ht
  rw [normZ_idem true hr hs] at hv
  have requirement := hbound _ (usePrefix small setup pool p _ hsetup hv)
  have consumed := zCount_le_trivSteps hr hs ht hpor
  have counted := count_split_steps true Z small state path
  simp only [List.length_append] at requirement
  omega

def decodeSetup (Z : Nat) : List Nat → List Nat → GateList
  | _, [] => []
  | pool, code::codes =>
    let a := pool.getD (code % 32) 0
    let b := pool.getD (code / 32 % 32) 0
    let d := code / 1024
    (a,b,d)::decodeSetup Z (stepVal true Z d a b :: pool) codes

def pairCheck {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs, y::ys => f x y && pairCheck f xs ys
  | _,_ => false

lemma checked_member {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β}
    (h : pairCheck f xs ys = true) {x : α} (hx : x ∈ xs) : ∃ y, f x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons v vs ih =>
    cases ys with
    | nil => simp [pairCheck] at h
    | cons w ws =>
      simp only [pairCheck, Bool.and_eq_true] at h
      have hl := h
      rcases List.mem_cons.mp hx with eq | mem
      · subst v; exact ⟨w, hl.1⟩
      · exact ih hl.2 mem

def startAt (s : List Nat) : Position := (s,0,0,0,0)

def stepNumber (Z : Nat) (p : Position) (code : Nat) : Position :=
  let a := p.1.getD (code % 16) 0
  let b := p.1.getD (code / 16 % 16) 0
  let d := code / 256 % 4
  let c := stepVal true Z d a b
  (applyStep p.1 a b c (code.testBit 10) (code.testBit 11),c,a,b,d)

def ruler (stride : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^stride * ruler stride n + 1

lemma testBit_repeat (stride x : Nat) (hx : x < 2^stride) (n i j : Nat) (hj : j < stride) :
    (x * ruler stride n).testBit (stride*i+j) = if i < n then x.testBit j else false := by
  induction n generalizing i with
  | zero => simp [ruler]
  | succ n ih =>
    have he : x * ruler stride (n+1) = 2^stride * (x * ruler stride n) + x := by
      rw [ruler, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [he, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i =>
      have hi : ¬ stride*(i+1)+j < stride := by rw [Nat.mul_succ]; omega
      have ht : stride*(i+1)+j-stride = stride*i+j := by rw [Nat.mul_succ]; omega
      simpa only [hi, ite_false, ht, Nat.succ_lt_succ_iff] using ih i

def column64 : Nat := 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001

def column65 : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001

lemma column64_eq : column64 = ruler 64 65 := by decide +kernel

lemma column65_eq : column65 = ruler 65 64 := by decide +kernel

def leftRows (w : Nat) : Nat := (w % 2^64) * column64

def rightRows (w : Nat) : Nat := (w % 2^65) * column65

lemma tileAt (s n x i : Nat) (hs : 0 < s) :
    ((x % 2^s) * ruler s n).testBit i =
        if i/s < n then x.testBit (i%s) else false := by
  have e := testBit_repeat s (x % 2^s) (Nat.mod_lt _ (Nat.two_pow_pos _))
    n (i/s) (i%s) (Nat.mod_lt _ hs)
  rwa [Nat.div_add_mod, Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt _ hs),
    Bool.true_and] at e

lemma leftAt (w i : Nat) : (leftRows w).testBit i =
    if i/64 < 65 then w.testBit (i%64) else false := by
  rw [leftRows, column64_eq, tileAt _ _ _ _ (by decide)]

lemma rightAt (w i : Nat) : (rightRows w).testBit i =
    if i/65 < 64 then w.testBit (i%65) else false := by
  rw [rightRows, column65_eq, tileAt _ _ _ _ (by decide)]

def opposing (Z tab : Nat) : Nat :=
  leftRows (Z &&& tab) &&& rightRows (Z ^^^ (Z &&& tab))

def distinctPairs (w : Nat) : Nat := leftRows w ^^^ rightRows w

def coveredPairs : List Nat → Nat
  | [] => 0
  | w :: ws => distinctPairs w ||| coveredPairs ws

lemma memberPairs {w i : Nat} {ws : List Nat} (hw : w ∈ ws)
    (hd : (distinctPairs w).testBit i = true) : (coveredPairs ws).testBit i = true := by
  induction ws with
  | nil => simp at hw
  | cons a tl ih =>
    rw [coveredPairs, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hm
    · exact Or.inl hd
    · exact Or.inr (ih hm)

lemma separated_by_por {Z tab o a b d : Nat} {state : List Nat} {path}
    (hz : Z ≤ full64) (hp : PORSteps true Z (normZ true Z tab) o a b d state path) :
    opposing Z tab &&& coveredPairs state = opposing Z tab := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases row : (opposing Z tab).testBit i with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    simp only [opposing, Nat.testBit_and, leftAt, rightAt, Bool.and_eq_true] at row
    by_cases hi : i/64 < 65
    · by_cases hj : i/65 < 64
      · simp only [hi, hj, ite_true, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at row
        have hq : Z.testBit (i%65) = true ∧ tab.testBit (i%65) = false := by
          cases a : Z.testBit (i%65) <;> cases b : tab.testBit (i%65) <;> simp_all
        by_contra hn
        apply porSteps_pairFail hz rfl row.1.1 hq.1 row.1.2 hq.2 _ hp
        simp only [pairFail, ite_true, List.all_eq_true, beq_iff_eq]
        intro w hw
        by_contra ne
        apply hn
        apply memberPairs hw
        simp only [distinctPairs, Nat.testBit_xor, leftAt, rightAt, hi, hj, ite_true]
        cases he : w.testBit (i%64) <;> cases he' : w.testBit (i%65) <;> simp_all
      · simp [hj] at row
    · simp [hi] at row

lemma wireOfCovered {ws : List Nat} {i : Nat} (h : (coveredPairs ws).testBit i = true) :
    ∃ w ∈ ws, (distinctPairs w).testBit i = true := by
  induction ws with
  | nil => simp [coveredPairs] at h
  | cons a tl ih =>
    simp only [coveredPairs, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨w,hm,hw⟩ := ih ht
      exact ⟨w, List.mem_cons_of_mem _ hm, hw⟩

def restBits (ws : List Nat) (a b : Nat) : Nat :=
  coveredPairs (ws.filter (fun w => w != a && w != b))

def mergeBits (base va vb : Nat) (ka kb : Bool) : Nat :=
  (base ||| (if ka then va else 0)) ||| (if kb then vb else 0)

lemma merged_of_covered {ws : List Nat} {a b c i : Nat} {ka kb : Bool}
    (h : (coveredPairs (applyStep ws a b c ka kb)).testBit i = true) :
    (mergeBits (restBits ws a b ||| distinctPairs c) (distinctPairs a) (distinctPairs b) ka kb).testBit i = true := by
  obtain ⟨x,hx,hb⟩ := wireOfCovered h
  simp only [mergeBits, Nat.testBit_or, Bool.or_eq_true]
  rcases mem_applyStep.mp hx with rfl | ⟨hm,ha,hc⟩
  · exact Or.inl (Or.inl (Or.inr hb))
  · by_cases e : x = a
    · subst x
      have hk : ka = true := ha.resolve_left (by simp)
      exact Or.inl (Or.inr (by simpa [hk] using hb))
    · by_cases g : x = b
      · subst x
        have hk : kb = true := hc.resolve_left (by simp)
        exact Or.inr (by simpa [hk] using hb)
      · exact Or.inl (Or.inl (Or.inl (memberPairs (List.mem_filter.mpr ⟨hm, by simp [e,g]⟩) hb)))

lemma merged_mask {Z tab o la lb ld : Nat} {ws : List Nat} {a b c : Nat} {ka kb : Bool}
    {path} (hz : Z ≤ full64)
    (hp : PORSteps true Z (normZ true Z tab) o la lb ld (applyStep ws a b c ka kb) path) :
    opposing Z tab &&& mergeBits (restBits ws a b ||| distinctPairs c)
      (distinctPairs a) (distinctPairs b) ka kb = opposing Z tab := by
  have he := separated_by_por hz hp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hbit : (opposing Z tab).testBit i with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    apply merged_of_covered
    have v := congrArg (fun n : Nat => n.testBit i) he
    simpa only [Nat.testBit_and, hbit, Bool.true_and] using v

def wireMasks (ws : List Nat) : List (Nat × Nat) := ws.map (fun w => (w,distinctPairs w))

def excludeOperands (a b : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w,m) :: ws =>
    let rest := excludeOperands a b ws
    if w != a && w != b then m ||| rest else rest

lemma remainingMasks (a b : Nat) (ws : List Nat) :
    excludeOperands a b (wireMasks ws) = restBits ws a b := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : (w != a && w != b) = true
    · simpa [wireMasks,excludeOperands,restBits,List.filter_cons,h,coveredPairs] using
        congrArg (fun m => distinctPairs w ||| m) ih
    · simpa [wireMasks,excludeOperands,restBits,List.filter_cons,h] using ih

def keepLen (m : Nat) (ka kb : Bool) : Nat :=
  m - (if !ka then 1 else 0) - (if !kb then 1 else 0)

lemma lengthKept {s : List Nat} {a b c : Nat} {ka kb : Bool} (hs : s.Pairwise (· < ·)) (ab : a < b)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∉ s) :
    (applyStep s a b c ka kb).length - 1 = keepLen s.length ka kb := by
  unfold applyStep
  have fresh : c ∉ s.filter (fun w => (w != a || ka) && (w != b || kb)) :=
    fun h => hc (List.mem_filter.mp h).1
  rw [length_insSort_fresh fresh, Nat.add_sub_cancel]
  exact (length_filter_erase2 (nodup_of_pairwise hs) (Nat.ne_of_lt ab) ha hb _ _).1

def vectorNext (Z tab budget : Nat) : Position → List Position
  | (state, o, la, lb, ld) =>
    let mask := opposing Z tab
    let all := wireMasks state
    let m := state.length
    all.flatMap fun aw => all.flatMap fun bw =>
      let a := aw.1
      let b := bw.1
      if a < b then
        let rest := excludeOperands a b all
        (List.range 4).flatMap fun d =>
          let c := stepVal true Z d a b
          if !trivW true Z c = true ∧ c ∉ state ∧
              (o = 0 ∨ a = o ∨ b = o ∨ la < a ∨ (la = a ∧ (lb < b ∨ (lb = b ∧ ld < d)))) then
            let base := rest ||| distinctPairs c
            kpList.filterMap fun k =>
              if keepLen m k.1 k.2 ≤ budget ∧ mask &&& mergeBits base aw.2 bw.2 k.1 k.2 = mask
                then some (applyStep state a b c k.1 k.2,c,a,b,d) else none
          else []
      else []

lemma vector_complete {Z tab budget : Nat} {p : Position} (hz : Z ≤ full64)
    (hn : p.1 ≠ [normZ true Z tab])
    (children : ∀ q ∈ vectorNext Z tab budget p, excluded Z tab budget q) : excluded Z tab (budget+1) p := by
  obtain ⟨s,o,la,lb,ld⟩ := p
  intro path hlen hp
  cases path with
  | nil => exact hn hp
  | cons gate tail =>
    rcases gate with ⟨a,b,d,ka,kb⟩
    obtain ⟨hs,ha,hb,hab,hd,hnt,hnew,hprev,hr⟩ := hp
    let c := stepVal true Z d a b
    let nxt := applyStep s a b c ka kb
    have size : tail.length ≤ budget := by simpa using hlen
    have hc : keepLen s.length ka kb ≤ budget := by
      rw [← lengthKept (c := c) hs hab ha hb hnew]
      exact (porSteps_len_bound hr).trans size
    have hk : (ka,kb) ∈ kpList := by cases ka <;> cases kb <;> decide
    apply children (nxt,c,a,b,d) _ tail size hr
    simp only [vectorNext,List.mem_flatMap]
    refine ⟨(a,distinctPairs a),List.mem_map.mpr ⟨a,ha,rfl⟩,
      (b,distinctPairs b),List.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    simp only [hab,ite_true,List.mem_flatMap]
    refine ⟨d,List.mem_range.mpr hd,?_⟩
    rw [ite_eq_left ⟨hnt,hnew,hprev⟩,remainingMasks]
    exact List.mem_filterMap.mpr ⟨(ka,kb),hk,ite_eq_left ⟨hc,merged_mask hz hr⟩⟩

abbrev Ticket := Nat × Nat × Nat × List Nat

abbrev Descriptor := Nat × Nat × List Nat

abbrev Boundary := Nat × Position

def ticket (v : Descriptor) : Ticket :=
  let base := varsOf true v.1
  let setup := decodeSetup v.1 base v.2.2
  (v.1, v.2.1, setup.length, prefixPool v.1 base setup)

def basicTicket (Z tab : Nat) (v : Descriptor) : Bool :=
  let base := varsOf true v.1
  let setup := decodeSetup v.1 base v.2.2
  decide (v.1 ≤ full64) && (v.1 &&& Z == v.1) && !trivW true v.1 tab && prefixOK v.1 base setup

def ValidTicket (Z tab : Nat) (v : Ticket) : Prop :=
  v.1 ≤ full64 ∧ v.1 &&& Z = v.1 ∧ !trivW true v.1 tab = true ∧ LowU true v.1 tab v.2.1 ∧
  ∃ setup, prefixOK v.1 (varsOf true v.1) setup = true ∧ setup.length = v.2.2.1 ∧
    prefixPool v.1 (varsOf true v.1) setup = v.2.2.2

lemma ticket_valid {Z tab : Nat} {v : Descriptor}
    (basic : basicTicket Z tab v = true) (floor : LowU true v.1 tab v.2.1) :
    ValidTicket Z tab (ticket v) := by
  simp only [basicTicket, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at basic
  exact ⟨basic.1.1.1,basic.1.1.2,basic.1.2,floor,_,basic.2,rfl,rfl⟩

def tally (small : Nat) (pool : List Nat) (charge lower : Nat) : List Nat → Nat → Bool
  | [], lost => Nat.blt charge (lower + lost)
  | w :: ws, lost =>
    if trivW true small w then tally small pool charge lower ws (lost+1)
    else pool.contains (normZ true small w) && tally small pool charge lower ws lost

lemma tally_sound {small : Nat} {pool : List Nat} {charge lower : Nat} {ws : List Nat} {lost : Nat}
    (ok : tally small pool charge lower ws lost = true) :
    ws.all (fun w => trivW true small w || pool.contains (normZ true small w)) = true ∧
    charge < lower + lost + zCount ws small := by
  induction ws generalizing lost with
  | nil => simpa [tally,zCount,Nat.blt_eq] using ok
  | cons w ws ih =>
    cases hc : trivW true small w <;> simp only [tally, hc, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at ok
    · obtain ⟨holds, size⟩ := ih ok.2
      exact ⟨by simpa [List.all_cons, hc] using And.intro ok.1 holds,
        by simpa [zCount, List.filter_cons, hc] using size⟩
    · obtain ⟨holds, size⟩ := ih ok
      exact ⟨by simpa [List.all_cons, hc] using holds,
        by simpa [zCount,List.filter_cons,hc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
          using size⟩

def pays (k : Nat) (p : Position) (v : Ticket) : Bool :=
  tally v.1 v.2.2.2 (k + v.2.2.1) v.2.1 p.1 0

lemma paid {Z tab k : Nat} {p : Position} {v : Ticket} (hz : Z ≤ full64)
    (hv : ValidTicket Z tab v) (hs : pays k p v = true) : excluded Z tab k p := by
  obtain ⟨s,o,a,b,d⟩ := p
  rcases hv with ⟨hZ,sub,proper,price,ix,check,count,pool⟩
  obtain ⟨cover,bound⟩ := tally_sound hs
  apply lift_restriction hz hZ sub proper price check
  · simpa only [pool] using cover
  · simpa only [count, Nat.add_zero] using bound

def lookupBlock {α : Type} (blocks : List (List α)) (i : Nat) : Option α := do
  let b ← blocks[i/16]?
  b[i%16]?

lemma fromBlock {α : Type} {blocks : List (List α)} {i : Nat} {a : α}
    (h : lookupBlock blocks i = some a) : ∃ b ∈ blocks, a ∈ b := by
  unfold lookupBlock at h
  cases hb : blocks[i/16]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb] at h
    exact ⟨b,List.mem_of_getElem? hb,List.mem_of_getElem? h⟩

def checkChildren {α : Type} (f : α → List Nat → Option (List Nat)) :
    List α → List Nat → Option (List Nat)
  | [], tags => some tags
  | x :: xs, tags => (f x tags).bind (checkChildren f xs)

lemma checkedChild {α : Type} {f : α → List Nat → Option (List Nat)} {xs : List α} {pre post : List Nat}
    (h : checkChildren f xs pre = some post) {v : α} (hv : v ∈ xs) :
    ∃ a b, f v a = some b := by
  induction xs generalizing pre with
  | nil => simp at hv
  | cons x xs ih =>
    rw [checkChildren] at h
    cases hx : f x pre with
    | none => simp [hx] at h
    | some tail =>
      simp only [hx, Option.bind_some] at h
      rcases List.mem_cons.mp hv with rfl | hm
      · exact ⟨_,_,hx⟩
      · exact ih h hm

def selectTickets (bs : List (List Ticket)) (ids : List Nat) : List Ticket :=
  ids.filterMap (lookupBlock bs)

def unpaid (rs : List Ticket) (k : Nat) (ps : List Position) : List Position :=
  ps.filter fun p => !(rs.any (pays k p))

def packet (Z tab k : Nat) (bs : List (List Ticket)) (ports : List Boundary)
    (split : Position → List Nat → List Nat → Option (List Nat)) (p : Position) :
    List Nat → Option (List Nat)
  | 0 :: n :: tags =>
    if p.1 = [normZ true Z tab] then none else split p (tags.take n) (tags.drop n)
  | 1 :: i :: tags => if ports[i]? = some (k,p) then some tags else none
  | (i+3) :: tags => do
    let v ← lookupBlock bs i
    if pays k p v then some tags else none
  | _ => none

lemma packet_sound {Z tab k : Nat} {bs : List (List Ticket)} {ports : List Boundary} {split}
    (hz : Z ≤ full64) (hr : ∀ b ∈ bs, ∀ v ∈ b, ValidTicket Z tab v)
    (hp : ∀ q ∈ ports, excluded Z tab q.1 q.2)
    (hs : ∀ p ids a b, p.1 ≠ [normZ true Z tab] → split p ids a = some b → excluded Z tab k p)
    (p : Position) (pre post : List Nat) (h : packet Z tab k bs ports split p pre = some post) :
    excluded Z tab k p := by
  cases pre with
  | nil => simp [packet] at h
  | cons t tail =>
    rcases t with _ | t
    · cases tail with
      | nil => simp [packet] at h
      | cons n rest =>
        by_cases hn : p.1 = [normZ true Z tab]
        · simp [packet,hn] at h
        · exact hs p _ _ _ hn (by simpa [packet,hn] using h)
    · rcases t with _ | t
      · cases tail with
        | nil => simp [packet] at h
        | cons i rest =>
          by_cases ej : ports[i]? = some (k,p)
          · exact hp _ (List.mem_of_getElem? ej)
          · simp [packet,ej] at h
      · rcases t with _ | i
        · simp [packet] at h
        · cases e : lookupBlock bs i with
          | none => simp [packet,e] at h
          | some v =>
            by_cases yes : pays k p v = true
            · obtain ⟨b,hb,hv⟩ := fromBlock e
              exact paid hz (hr _ hb _ hv) yes
            · simp [packet,e,yes] at h

def paletteRun (Z tab : Nat) (bs : List (List Ticket)) (ports : List Boundary) :
    Nat → Position → List Nat → Option (List Nat)
  | 0 => packet Z tab 0 bs ports (fun _ _ tags => some tags)
  | k+1 => packet Z tab (k+1) bs ports (fun p ids tags =>
    let remain := unpaid (selectTickets bs ids) k (vectorNext Z tab k p)
    checkChildren (paletteRun Z tab bs ports k) remain tags)

lemma palette_sound {Z tab : Nat} {bs : List (List Ticket)} {ports : List Boundary} (hz : Z ≤ full64)
    (hr : ∀ b ∈ bs, ∀ v ∈ b, ValidTicket Z tab v)
    (hp : ∀ q ∈ ports, excluded Z tab q.1 q.2) (k : Nat) (p : Position) (pre post : List Nat)
    (h : paletteRun Z tab bs ports k p pre = some post) : excluded Z tab k p := by
  induction k generalizing p pre post with
  | zero =>
    apply packet_sound hz hr hp _ p pre post h
    intro p _ _ _ hn _
    rcases p with ⟨s,o,a,b,d⟩
    intro path size ok
    have e : path = [] := List.length_eq_zero_iff.mp (by omega)
    subst path
    exact hn ok
  | succ k ih =>
    apply packet_sound hz hr hp _ p pre post h
    intro p ids ts tail hn good
    apply vector_complete hz hn
    intro child hc
    by_cases can : (selectTickets bs ids).any (pays k child) = true
    · obtain ⟨v,hm,hv⟩ := List.any_eq_true.mp can
      obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp hm
      obtain ⟨b,hb,hvalid⟩ := fromBlock hit
      exact paid hz (hr _ hb _ hvalid) hv
    · have hm : child ∈ unpaid (selectTickets bs ids) k (vectorNext Z tab k p) :=
        List.mem_filter.mpr ⟨hc,by simpa using can⟩
      obtain ⟨a,b,e⟩ := checkedChild good hm
      exact ih child a b e

def digits (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x % 2^bits) :: digits bits n (x >>> bits)

def descend (Z : Nat) : Position → List Nat → Position
  | p, [] => p
  | p, code::tail => descend Z (stepNumber Z p code) tail

def expandSymbols (first : Nat) (rules : List (List (Nat × Nat))) : Nat → Nat → List Nat → List Nat
  | 0, sym, tail => sym :: tail
  | d+1, sym, tail =>
    if sym < first then sym :: tail else
      match lookupBlock rules (sym-first) with
      | some (a,b) => expandSymbols first rules d a (expandSymbols first rules d b tail)
      | none => sym :: tail

def decoded (first depth : Nat) (rules : List (List (Nat × Nat))) (words : List Nat) : List Nat :=
  words.foldr (expandSymbols first rules depth) []

abbrev ProofJob := Nat × Nat × Nat

abbrev Codebook := Nat × Nat × Nat × List (List (Nat × Nat))

def unpack (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => if v ≤ 1 then [] else (v % 2^bits) :: unpack bits n (v >>> bits)

def jobBoundary (Z budget : Nat) (roots : List (List Nat)) (j : ProofJob) : Boundary :=
  let steps := unpack 12 12 (j.1 >>> 6)
  (budget - steps.length, descend Z (startAt (roots.getD (j.1 % 64) [])) steps)

def jobAt (jobs : List (List ProofJob)) (i : Nat) : ProofJob :=
  (lookupBlock jobs i).getD (64,1,1)

def packetWords (g : Codebook) (j : ProofJob) : List Nat :=
  decoded g.1 g.2.1 g.2.2.2 (unpack g.2.2.1 4096 j.2.2)

def finishedJob (Z tab budget : Nat) (roots : List (List Nat)) (bs : List (List Ticket))
    (g : Codebook) (jobs : List (List ProofJob)) (i : Nat) : Bool :=
  let item := jobAt jobs i
  let pos := jobBoundary Z budget roots item
  let refs := unpack 16 4096 item.2.1
  refs.all (fun j => decide (j < i)) &&
    decide (paletteRun Z tab bs (refs.map (fun j => jobBoundary Z budget roots (jobAt jobs j)))
      pos.1 pos.2 (packetWords g item) = some [])

lemma checkedJobs {Z tab budget : Nat} {roots : List (List Nat)} {bs : List (List Ticket)}
    {g : Codebook} {jobs : List (List ProofJob)} {last : Nat} (hz : Z ≤ full64)
    (hr : ∀ b ∈ bs, ∀ v ∈ b, ValidTicket Z tab v)
    (good : ∀ i < last, finishedJob Z tab budget roots bs g jobs i = true) :
    ∀ i < last, excluded Z tab (jobBoundary Z budget roots (jobAt jobs i)).1
      (jobBoundary Z budget roots (jobAt jobs i)).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have data := good i hi
    simp only [finishedJob, Bool.and_eq_true, decide_eq_true_eq] at data
    apply palette_sound hz hr _ _ _ _ [] data.2
    intro p hp
    obtain ⟨j,hm,rfl⟩ := List.mem_map.mp hp
    have lt : j < i := of_decide_eq_true (List.all_eq_true.mp data.1 _ hm)
    exact ih j lt (Nat.lt_trans lt hi)

def SectionOK (f : Nat → Bool) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => f i = true ∧ SectionOK f (i+1) k

lemma sectionResult {f : Nat → Bool} {k i : Nat} (h : SectionOK f i k) :
    ∀ j, i ≤ j → j < i+k → f j = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    intro j lo hi
    by_cases eq : j = i
    · subst j
      exact h.1
    · exact ih h.2 j (by omega) (by omega)

lemma sectionAppend {f : Nat → Bool} {i a b : Nat} (h : SectionOK f i a)
    (rest : SectionOK f (i+a) b) : SectionOK f i (a+b) := by
  induction a generalizing i with
  | zero => simpa using rest
  | succ a ih =>
    rw [Nat.succ_add]
    exact ⟨h.1,ih h.2 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest)⟩

def ruleBlock (bits n word : Nat) : List (Nat × Nat) :=
  (digits (bits+bits) n word).map fun v => (v % 2^bits, v >>> bits)

def acceptsStarts (Z tab k : Nat) (roots : List (List Nat)) : Bool :=
  let inputs := varsSorted true Z
  decide (Z ≤ full64) && !trivW true Z tab && !(inputs.contains (normZ true Z tab)) &&
    inputs.sublists.all fun ws =>
      if ws.length - 1 ≤ k ∧ opposing Z tab &&& coveredPairs ws = opposing Z tab then roots.contains ws else true

lemma starts_bound {Z tab k : Nat} {roots : List (List Nat)}
    (test : acceptsStarts Z tab k roots = true)
    (good : ∀ s ∈ roots, excluded Z tab k (startAt s)) : LowU true Z tab (k+1) := by
  intro prog ok
  by_contra small
  simp only [acceptsStarts, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at test
  have hn : normZ true Z tab ∉ varsSorted true Z := by
    simpa [List.contains_iff_mem] using test.1.2
  have hZ := test.1.1.1
  have nt : !trivW true Z tab = true := by simp [test.1.1.2]
  obtain ⟨s,path,sub,sorted,valid,len⟩ := validProg_to_PORSteps (u := true) (tab := tab) hZ nt hn ok
  have order := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset
    (nodup_of_pairwise sorted) sub) sorted (dedupSort_pairwise (varsOf true Z))
  have checked := List.all_eq_true.mp test.2 s (List.mem_sublists.mpr order)
  have size := porSteps_len_bound valid
  have matchBits := separated_by_por hZ valid
  have cap : s.length - 1 ≤ k := by omega
  have mem : s ∈ roots := by simpa [cap,matchBits,List.contains_iff_mem] using checked
  exact good _ mem path (by omega) valid

def chooseMask : List Nat → Nat → List Nat
  | [], _ => []
  | w::ws, code =>
    let rest := chooseMask ws (code >>> 1)
    if code.testBit 0 then w :: rest else rest

def autoClose (Z tab : Nat) (prices : List Ticket) : Nat → Position → Bool
  | 0, p => p.1 != [normZ true Z tab]
  | k+1, p => p.1 != [normZ true Z tab] &&
    (prices.any (pays (k+1) p) || (vectorNext Z tab k p).all (autoClose Z tab prices k))

lemma auto_sound {Z tab : Nat} {prices : List Ticket} (hz : Z ≤ full64)
    (ready : ∀ v ∈ prices, ValidTicket Z tab v) (k : Nat) (p : Position)
    (done : autoClose Z tab prices k p = true) : excluded Z tab k p := by
  induction k generalizing p with
  | zero =>
    have ne : p.1 ≠ [normZ true Z tab] := by simpa [autoClose] using done
    rcases p with ⟨s,o,a,b,d⟩
    intro path size ok
    have e : path = [] := List.length_eq_zero_iff.mp (by omega)
    subst path
    exact ne ok
  | succ k ih =>
    simp only [autoClose, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at done
    rcases done.2 with hit | allDone
    · obtain ⟨v,mem,pass⟩ := List.any_eq_true.mp hit
      exact paid hz (ready _ mem) pass
    · apply vector_complete hz done.1
      intro q hq
      exact ih q (List.all_eq_true.mp allDone q hq)

abbrev DomainData := (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × List (List Nat) × List (List ProofJob)

abbrev Domains := List (List DomainData)

def domainAt (all : Domains) (i : Nat) : DomainData :=
  (lookupBlock all i).getD ((0,0),(0,0),(1,1),[],[])

def domainZ (d : DomainData) : Nat := d.1.1

def allowance (d : DomainData) : Nat := d.1.2

def firstJob (d : DomainData) : Nat := d.2.1.1

def jobCount (d : DomainData) : Nat := d.2.1.2

def rootsOf (d : DomainData) : List (List Nat) :=
  (unpack 6 64 d.2.2.1.1).map (chooseMask (varsSorted true (domainZ d)))

def lastJobs (d : DomainData) : List Nat := unpack 16 64 d.2.2.1.2

def rawTickets (d : DomainData) : List (List Nat) := d.2.2.2.1

def workList (d : DomainData) : List (List ProofJob) := d.2.2.2.2

def descriptorOf (ds : Domains) (code : Nat) : Descriptor :=
  let d := domainAt ds (code % 1024)
  (domainZ d, allowance d+1, unpack 12 12 ((code >>> 10)+1))

def validCode (ds : Domains) (tab i z code : Nat) : Bool :=
  decide (code % 1024 < i) && basicTicket z tab (descriptorOf ds code)

def graphTickets (ds : Domains) (d : DomainData) : List (List Ticket) :=
  (rawTickets d).map (List.map fun c => ticket (descriptorOf ds c))

def exitOK (d : DomainData) (s : List Nat) (j : Nat) : Bool :=
  decide (j < jobCount d) &&
    decide (jobBoundary (domainZ d) (allowance d) (rootsOf d) (jobAt (workList d) j) = (allowance d,startAt s))

def domainCheck (ds : Domains) (owners : List (List Nat)) (tab total i : Nat) : Bool :=
  let d := domainAt ds i
  acceptsStarts (domainZ d) tab (allowance d) (rootsOf d) &&
    (rawTickets d).all (fun block => block.all (validCode ds tab i (domainZ d))) &&
    (List.range (jobCount d)).all (fun j =>
      decide (firstJob d+j < total) && decide (lookupBlock owners (firstJob d+j) = some i)) &&
    (if jobCount d = 0 then (rootsOf d).all (fun s => autoClose (domainZ d) tab (graphTickets ds d).flatten (allowance d) (startAt s)) else
      pairCheck (exitOK d) (rootsOf d) (lastJobs d))

def globalJob (ds : Domains) (owners : List (List Nat)) (tab : Nat) (g : Codebook) (absolute : Nat) : Bool :=
  let i := (lookupBlock owners absolute).getD 0
  let d := domainAt ds i
  finishedJob (domainZ d) tab (allowance d) (rootsOf d) (graphTickets ds d) g
    (workList d) (absolute - firstJob d)

lemma starts_mask_bound {Z tab k : Nat} {rs : List (List Nat)} (hs : acceptsStarts Z tab k rs = true) :
    Z ≤ full64 := by
  simp only [acceptsStarts, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.1.1.1

lemma domainSound {ds : Domains} {owners : List (List Nat)} {tab : Nat} {g : Codebook} {total count : Nat}
    (hd : ∀ i < count, domainCheck ds owners tab total i = true)
    (hw : ∀ j < total, globalJob ds owners tab g j = true) :
    ∀ i < count, LowU true (domainZ (domainAt ds i)) tab (allowance (domainAt ds i)+1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    let d := domainAt ds i
    have hc := hd i hi
    simp only [domainCheck, Bool.and_eq_true] at hc
    have start : acceptsStarts (domainZ d) tab (allowance d) (rootsOf d) = true := hc.1.1.1
    have tickets : ∀ b ∈ graphTickets ds d, ∀ v ∈ b, ValidTicket (domainZ d) tab v := by
      intro b hb t ht
      obtain ⟨blk,hblk,rfl⟩ := List.mem_map.mp hb
      obtain ⟨code,hcode,rfl⟩ := List.mem_map.mp ht
      have cp := List.all_eq_true.mp (List.all_eq_true.mp hc.1.1.2 _ hblk) _ hcode
      simp only [validCode, Bool.and_eq_true, decide_eq_true_eq] at cp
      exact ticket_valid cp.2 (ih _ cp.1 (Nat.lt_trans cp.1 hi))
    have checks : ∀ j < jobCount d, finishedJob (domainZ d) tab (allowance d) (rootsOf d)
        (graphTickets ds d) g (workList d) j = true := by
      intro j hj
      have row := List.all_eq_true.mp hc.1.2 j (List.mem_range.mpr hj)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at row
      have tested := hw _ row.1
      simp only [globalJob, row.2, Option.getD_some] at tested
      simpa [d] using tested
    have fin := checkedJobs (starts_mask_bound start) tickets checks
    apply starts_bound start
    intro rs hmem
    by_cases auto : jobCount d = 0
    · have allDone : (rootsOf d).all (fun s => autoClose (domainZ d) tab (graphTickets ds d).flatten (allowance d) (startAt s)) = true := by
        simpa only [show jobCount (domainAt ds i) = 0 from auto, ite_true] using hc.2
      apply auto_sound (starts_mask_bound start) _ _ _ (List.all_eq_true.mp allDone _ hmem)
      intro v hv
      obtain ⟨b,hb,ht⟩ := List.mem_flatten.mp hv
      exact tickets _ hb _ ht
    · have joins : pairCheck (exitOK d) (rootsOf d) (lastJobs d) = true := by
        simpa only [show ¬ jobCount (domainAt ds i) = 0 from auto, ite_false] using hc.2
      obtain ⟨j,hj⟩ := checked_member joins hmem
      simp only [exitOK, Bool.and_eq_true, decide_eq_true_eq] at hj
      have closed := fin j hj.1
      rw [hj.2] at closed
      exact closed

lemma certifiedDomain {ds : Domains} {owners : List (List Nat)} {tab : Nat} {g : Codebook} {total count : Nat}
    (dc : SectionOK (domainCheck ds owners tab total) 0 count)
    (jc : SectionOK (globalJob ds owners tab g) 0 total) (i : Nat) (hi : i < count) :
    LowU true (domainZ (domainAt ds i)) tab (allowance (domainAt ds i)+1) := by
  apply domainSound (fun j hj => sectionResult dc j (Nat.zero_le _) (by simpa using hj))
      (fun j hj => sectionResult jc j (Nat.zero_le _) (by simpa using hj)) i hi

def target (x : Fin 6 → Bool) : Bool :=
  (4596679377998753786 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [17, 16]⟩,
    ⟨.and, [18, 11]⟩], 19⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma upper : HasCircuitSize 6 target 14 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

def book : Codebook := (1291,6,12,[ruleBlock 12 16 0x2651002902950e50e04e50c50b50e02650c02702700500002450d00400002450c00300050b50b001000002000000000,ruleBlock 12 16 0x200100300104e50d02b50d00450b05850b02650d05550c02703200350b02950b02450f05105100100105550d02750b,ruleBlock 12 16 0x500100350d00450c05805800150d05150b00750b02902700400150d50b02e02e02602403202702850c00550b02b50c,ruleBlock 12 16 0x400405550f00a50b00350c06d05b00600100300300650b00d50b02650f00b50b00850b00450d02451502b02b000001,ruleBlock 12 16 0x51650e00500500700100e50d51450b02951250b0270290801fa50d00c50b0170171fd1fd04e50f03203203b50c07a029,ruleBlock 12 16 0x1150c01350b05102e00850d00b50c03150b01150b02602600800102702b02f50c00950b50b05102702900550c007007,ruleBlock 12 16 0x4d04d01350d00250d00950c01450b00f50b53252900250b00750c02702e01001003b50d02850d1fa50c1fd50b009009,ruleBlock 12 16 0x1550b05852503b50b03303c02402600800800300450d00102f50d00d50c03050b02651f05102b00600607750c00a50c,ruleBlock 12 16 0x1601500251d02b50f04a50d00750d01450c02b50b12202905102700d00d00c50d00f50c00850c02f06d00950d00c50c,ruleBlock 12 16 0xb50d01250c02e50b03e50b01f50b01050b03403400a00100900107d51502451100e50c00250c02350b01b50b01a50b,ruleBlock 12 16 0x50e51801250d03050c01050c0321f307106f01401402851503850d04a50c03150c05102900b00159958302f51003050d,ruleBlock 12 16 0x3151000350f00650e02650b03003002f02f02b02700a00a00c00102b51705851200450e01050d03850c004005536001,ruleBlock 12 16 0x2702600900702d5231fa50f02d50c01350c51e50b01750b01650b52a51d03b50f02150d00d50d08008003303300c00c,ruleBlock 12 16 0x3e03e04e52302451751251200650d01950b01250b02b02901450f02d50d01550d1ee50c01550c08050b03250b058029,ruleBlock 12 16 0xa50d00550d05850c02550c00650c09109303b03b02f02400d0010245601fa51700b50e01450d02c50c03350b031051,ruleBlock 12 16 0x3103157300100e00103851000450f00750e01150d02250c01650c03750b01c50b03e08e0580720500501ee50d07750d,ruleBlock 12 16 0x2550d00f50d00150c50b06c03e05103803855854551851802c50d08050c12250b02850b02450b02150b02603d039039,ruleBlock 12 16 0x500700800352252e03a51303851304e51102851000c50f00a50e02f50b00e50b07a07a0270511fd02e02002053a574,ruleBlock 12 16 0x2850f02050d1f31f302905103602400b00b00800702951c1ee50f03550d02350d02150c02712224009505803e01b01a,ruleBlock 12 16 0x5a256204e52b12251201850b0511fd02411f09b02e03202e02e02b00b00a0275200245135195120145110555101f050f,ruleBlock 12 16 0x1150f00d50e00c50e06a50d02050b01e50b06d06d50b05802703403202b02902b50b02904d02902a01701601600e00e,ruleBlock 12 16 0x3950b03e03b02902e06a02c02802602402301501501101100500800300650b00452100150b0010245b003851111f510,ruleBlock 12 16 0x5802760c02601301301201200f00f00a00900300550e0045f25c205152707f51204a51002d50f00550e01a50d01850d,ruleBlock 12 16 0x8b51303651305850f1f050d1f050c06a50c01d50c01750c03a50b02250b08037306f06f02f03e0510340290311fd027,ruleBlock 12 16 0x350e16950d12b50d01a50c01d50b03e06c03e02701d01d01b01b50d01000401001400d00300b553589003526032514,ruleBlock 12 16 0x1850c03850b0271fd37206d05803002903002d02d02602b02f02705802600d01000d00b00500400f00102452b06a50f,ruleBlock 12 16 0x3301e0190190170120060076a765b53a53252952a02752802452300352102c51000250f02250d01f50d01d50d03550c,ruleBlock 12 16 0x2b54e03b51102651107751006f51008b50d03150d01f50c06550b03e2f912212206c08e083083205050587026025025,ruleBlock 12 16 0x4004003c03c03302e04e02b02a02a52002901402402302301a01a01101500d01500900a50e0055a364a0245b102856d,ruleBlock 12 16 0x2454102752408051903051704e51302351100950f00550f02050c05050b09b09b05108308e05805105802905802b04e,ruleBlock 12 16 0x2703b02e03802e03303203051202902902602002602402401701350e00d01300a00900850c00501000103f5a71fd555,ruleBlock 12 16 0x23c50f03550f02c50f01150e03e50d03250d01b50d01650d53050b02d50b20a20a02d08b50b07a02907a07207206f05b,ruleBlock 12 16 0x4002501f01f50e01a01401702801402601100f00e01000602857f00353802452d07751f07751552f51123c511014510,ruleBlock 12 16 0x1fd05103405103205102904d02703e03d03d08003102b03102b02a51402908002905002902e02907a026050026032026,ruleBlock 12 16 0xf50f03150e02750e01c50d03950c03650c02a50c01b50c03450b02550b00050b0711f31761461061065b606d027058,ruleBlock 12 16 0x1753d00452c03851f05151a02751907d5170125160065160805150395131fd51205851105551103a51102b51164550f,ruleBlock 12 16 0x3702602b02602702502802402202201101d50b01701301500400900300760867203962702e5ec6795d85375d4026549,ruleBlock 12 16 0x2b203b03203b50b03a03703903703703903451203207103204002b02002a01702a53002902902802802802e02703c026,ruleBlock 12 16 0x50d04f50c05f50b03550b02a50b02e1fd09b1f150b12205109508f08f02907205806d05b05b05b05851204d03403d,ruleBlock 12 16 0x2d54951451c51a51a02e5170075161f051300351100251106f50f03850f02250f01450e00f50e23d50d06750d01950d,ruleBlock 12 16 0x1701401301201101050b00d00c00901000850b00500600500c00352c00101600101100152f5d701f5a600d56a25754c,ruleBlock 12 16 0x50b04f02f03c00d03702603503e03302402f03e02e02b02e1fd02b02f02901702950d02702e02602d02607702402c01a,ruleBlock 12 16 0x24050c08b50c06750c02950c02350c02c50b0582a602723e5200c51fd08006c07154605b050056030055593052026051,ruleBlock 12 16 0x3451a07a51902b51902651702a51301a5131f351201751204a50f03950f03150f01a50f01250f01c50e01b50e00850e,ruleBlock 12 16 0x52600101300101200102378a5ae6cd14a6bf03968a0805ab59355603252502752503152303252203452002f51f5ff51a,ruleBlock 12 16 0x501205601101600f00800c50b00b01300b01100a01700900e00900300853400700c007013006004006005003004003,ruleBlock 12 16 0x2602c08002b04d02b02302a52702907202903b02902602951a02702802702a02601202505001f02601d01a01b018015,ruleBlock 12 16 0x7107103b06a05e05e02f05821205505205252405102904e50b04d50b03802903452203050b02f18e02f0b002f03b02e,ruleBlock 12 16 0x1c50c68050b56850b54f50b06d50b50e37207225702b1fd0501fc1f11f102e1f007212203b083058080200079027072,ruleBlock 12 16 0x3951103151157e5100d250f01650f00d50f00150f01650e01350e00e50e04750d03350d01750d25750c09050c02e50c,ruleBlock 12 16 0x457b00357702454c00f54700d54251453003852d02752705551f03251b00a5162c951551b51411a5140315131f7511,ruleBlock 12 16 0xd00850e00600d00600a00651600500a00500700500800400300201900101500101400181581902662861461b00e58b,ruleBlock 12 16 0x2a01d01301d01d01c01a01901101803d01701d01701201702801602901401601000b01000b00d50b00c00300c50e008,ruleBlock 12 16 0x1fe03337703258d03050b03002702f51202e02402c1f102b09b02903002907a02801702802302605b02303a02301e01e,ruleBlock 12 16 0x3e05803205803705550b05256805105105002e04e02404e02b04d02704d05b03e03c03d02b038203036039035032034,ruleBlock 12 16 0x57050b08e50b05b50b04550b04150b0272b503b2a324024086d1ff0321fd14a14a12e12e0240d20df08f02407707d06d,ruleBlock 12 16 0x95111f75101f750f02050f00850f00650f00050f58450e05850e02550e02450e05650d03750d59a50c1c350c04750c,ruleBlock 12 16 0x88251f6fc51c02751c14a51a07651a05051a03251a51651823c51700451605851503451504d51401c5130125131f0511,ruleBlock 12 16 0x11a6bd11a63c00c59f54b54b02454900a54800954800e54702753514653300453102b528592527533527029527526526,ruleBlock 12 16 0x1600d00e00c00d00c00900c00700a50e00900b00752c00502100501600500e00500c00400a0040170010307cb69d750,ruleBlock 12 16 0x2902401402001801805101702b01700901502701401301401201313501201601201501100301001900f00300f00c00e,ruleBlock 12 16 0x75803251b03251003205103103c03061202f50c02e02f02e03e02952202703b02701402626f02403b024038024030024,ruleBlock 12 16 0x2404a02704051403e03f03e5ed03d03e03d01703d02603c03a03a2b303903b03803203852f03653303403a0341fd033,ruleBlock 12 16 0x4d07a02707a07607606f06d52506c02606a03c06952505807a05804d0581f305108005103b05102b0512ae04d1fd04d,ruleBlock 12 16 0x2f2c402e2b32bf2a323f23f51e1fd0801fd6871f30271f103e1ee12211206c1061220bc12e09c03208e6e808012207f,ruleBlock 12 16 0x2a50d29750c1f750c03750c02750c00050c80c50b0ce50b07a50b05e50b05a50b05450b04e50b5cd3716172f92b42d1,ruleBlock 12 16 0x2e51226f5112575110d251100d51111751011750f03a50f01350f01050f04550e03750e01a50e05050d03950d02e50d,ruleBlock 12 16 0x55d51c1f351b01751a02e51902951903751706a51520e5131f751305851304051302851300351351b51203b512032512,ruleBlock 12 16 0xb56a00755c80d55454454a00454700654300553824052d03352761d52583d52410352306a52305152003d51f02851f,ruleBlock 12 16 0x7ad8f603378e0dd74f37368d0295e96fe5dd00c5d50245bd5295ad0335a802658700a58102457c06d57a03e56f02756c,ruleBlock 12 16 0x50f00503c00501500552100450d00401700400b00400600452100350b00301b00101a00101800191a96c96595883e91d,ruleBlock 12 16 0x50e01000901006500f00800f01500d02100b52100a50b00a55f00900600900a00850e00750c00701200600c006007006,ruleBlock 12 16 0xc01a50f0172af0172ad01700601750b01602901603d01402001402401301001300c0136ec011024011023011014011,ruleBlock 12 16 0x51702750c02705002751302607702602f02601d02601c02650e02404d02403c02350e02001b01e01c01d01401d00d01a,ruleBlock 12 16 0x290320330310260310500307b202f08e02f1c602e76b02d08b02d02c02c24002b03b02b00f02b01602a52e029026028,ruleBlock 12 16 0x50e03903403903903802d03802903803d03664903506403503a03503503401403451a03207903206d03202e03202a032,ruleBlock 12 16 0x2e05104f04e02804e02304e04b04a02904903f04606d0431fa04002504051203e04d03e50b03b02903b03b03a02903a,ruleBlock 12 16 0x61006d5b506d54606d8e506c51406c51206c00f06702305b5db05851c0580800580720588ea0550550550260550b0051,ruleBlock 12 16 0x290e102f0e074c0d706a0d250b0c50c50c503209303908b08a08a03808304e08003108002708002607a2f307203c06f,ruleBlock 12 16 0x9de20c0291fd51b1fb1fc1fa18e1f31ef1ef74c1c302e16c19e12e6101225241222f312210611f59311a03e11a01f106,ruleBlock 12 16 0x55050b51950b2a650b08350b07350b05650b04750b04350b5203f351a33858932202e2d02a62a60242a302725a96b259,ruleBlock 12 16 0x23b50f1f950f09250f09050f02f50f02e50f01550f00750f50d50e06a50e03b50e05250d04d50d23b50c06f50c7d550b,ruleBlock 12 16 0x2b51301451301151300b51300251314a5120345121ee5110155110015111f051008b51003d51003051026f50f23d50f,ruleBlock 12 16 0x50e52002651c44a51b44951b20051b12251b55a518a0a51703451601c51600351604e51502d51502f51423c513055513,ruleBlock 12 16 0x5953c03253c5345340055310035311fd52803b5280345285af52752252701e52600452652452451452407752303e522,ruleBlock 12 16 0x105e60555d65295d12a35b25745ad0275a151459703258d04a57f00357602456d2b555505854b00754700d543008542,ruleBlock 12 16 0x3a87b958d7736de76d2a373b52f7081f36fba106e70516cb0d26ca8b16c41f0688a5e66763665c6b664805863b54561b,ruleBlock 12 16 0x50f00350e00300f00300600201c0015fea6d3729ea0519db51996aa6f9684548ad02e8a203287b7d97d872b7d11467ca,ruleBlock 12 16 0x500957d00853f00702a00701c00700d00753900651600600b00600900601400553900452600401500401000400e004,ruleBlock 12 16 0x50b00f03200f01d00f00d00f00a00f57d00e01200e01700d00e00b02d00a01900a01000a00d00a57700901300900d009,ruleBlock 12 16 0x50e01750d01703801702901702601702601601d0160560140180145b401351101204001203701202601201f012017011,ruleBlock 12 16 0x502202102106d02002202002102000402007201f00f01e04001c03701c00301c00301a041019024018012018514017,ruleBlock 12 16 0x53d02751102750f02725a02702602751c02650e02623e02621002601002600302504a02402202458702302702359d022,ruleBlock 12 16 0x2403153703002f0300110306bc02f80602e50d02e24002e03402e02e02d01b02c50c02b03402b05002a05b02904e028,ruleBlock 12 5 0x2e034017034034033051032040032])

def d0 : DomainData := ((4369,2),(0,0),(67,1),[],[])

def d1 : DomainData := ((0x4444,2),(0,0),(67,1),[],[])

def d2 : DomainData := ((0x44440000,2),(0,0),(67,1),[],[])

def d3 : DomainData := ((0x4444000000000000,2),(0,0),(67,1),[],[])

def d4 : DomainData := ((0x5050000000000000,2),(0,0),(67,1),[],[])

def d5 : DomainData := ((0xa0a0000000000000,2),(0,0),(67,1),[],[])

def d6 : DomainData := ((0x3333,3),(0,0),(71,1),[[0]],[])

def d7 : DomainData := ((0x33cc,3),(0,0),(71,1),[],[])

def d8 : DomainData := ((0x3c3c,3),(0,0),(71,1),[],[])

def d9 : DomainData := ((0xc3c3,3),(0,0),(71,1),[],[])

def d10 : DomainData := ((0xcc33,3),(0,0),(71,1),[],[])

def d11 : DomainData := ((0xcccc,3),(0,0),(71,1),[[1]],[])

def d12 : DomainData := ((0x333300,3),(0,0),(71,1),[],[])

def d13 : DomainData := ((0xcccc00,3),(0,0),(71,1),[],[])

def d14 : DomainData := ((0x3033030,3),(0,0),(71,1),[],[])

def d15 : DomainData := ((0xc0cc0c0,3),(0,0),(71,1),[],[])

def d16 : DomainData := ((0x11111111,3),(0,0),(71,1),[[0]],[])

def d17 : DomainData := ((0x11441144,3),(0,0),(71,1),[],[])

def d18 : DomainData := ((0x41414141,2),(0,0),(4550,1),[],[])

def d19 : DomainData := ((0x44114411,2),(0,0),(4550,1),[],[])

def d20 : DomainData := ((0x44444444,2),(0,0),(4550,1),[[1]],[])

def d21 : DomainData := ((0x50500505,3),(0,0),(71,1),[],[])

def d22 : DomainData := ((0x55000055,3),(0,0),(71,1),[],[])

def d23 : DomainData := ((0x55550000,3),(0,0),(71,1),[[2]],[])

def d24 : DomainData := ((0x84848484,3),(0,0),(71,1),[],[])

def d25 : DomainData := ((0x88448844,3),(0,0),(71,1),[],[])

def d26 : DomainData := ((0x90909090,3),(0,0),(71,1),[],[])

def d27 : DomainData := ((0x99009900,3),(0,0),(71,1),[],[])

def d28 : DomainData := ((0x99990000,4),(0,0),(71,1),[],[])

def d29 : DomainData := ((0xaa550000,3),(0,0),(71,1),[],[])

def d30 : DomainData := ((0xc0c00c0c,3),(0,0),(71,1),[],[])

def d31 : DomainData := ((0xc3c30000,3),(0,0),(71,1),[],[])

def d32 : DomainData := ((0xcc0000cc,3),(0,0),(71,1),[],[])

def d33 : DomainData := ((0xcc330000,3),(0,0),(71,1),[],[])

def d34 : DomainData := ((0xcccc0000,3),(0,0),(71,1),[[2]],[])

def d35 : DomainData := ((0xf000f000,2),(0,0),(71,1),[],[])

def d36 : DomainData := ((0xf00f0000,2),(0,0),(71,1),[],[])

def d37 : DomainData := ((0x3300000033,2),(0,0),(71,1),[],[])

def d38 : DomainData := ((0x33000000cc,2),(0,0),(71,1),[],[])

def d39 : DomainData := ((0x3300003300,3),(0,0),(71,1),[],[])

def d40 : DomainData := ((0x3300330000,2),(0,0),(71,1),[],[])

def d41 : DomainData := ((0x3c0000003c,2),(0,0),(71,1),[],[])

def d42 : DomainData := ((0x6600000066,2),(0,0),(71,1),[],[])

def d43 : DomainData := ((0xaa00000055,3),(0,0),(71,1),[],[])

def d44 : DomainData := ((0x30300003030,3),(0,0),(71,1),[],[])

def d45 : DomainData := ((0xc0c0000c0c0,3),(0,0),(71,1),[],[])

def d46 : DomainData := ((0x111100001111,3),(0,0),(71,1),[[0]],[])

def d47 : DomainData := ((0x111100004444,3),(0,0),(71,1),[[1]],[])

def d48 : DomainData := ((0x111111110000,2),(0,0),(71,1),[],[])

def d49 : DomainData := ((0x114400001144,3),(0,0),(71,1),[],[])

def d50 : DomainData := ((0x141400001414,3),(0,0),(71,1),[],[])

def d51 : DomainData := ((0x222200001111,4),(0,0),(71,1),[[0]],[])

def d52 : DomainData := ((0x303000000303,3),(0,0),(71,1),[],[])

def d53 : DomainData := ((0x303000003030,2),(0,0),(71,1),[],[])

def d54 : DomainData := ((0x30300000c0c0,2),(0,0),(71,1),[],[])

def d55 : DomainData := ((0x330000000033,3),(0,0),(71,1),[],[])

def d56 : DomainData := ((0x333300000000,3),(0,0),(71,1),[],[])

def d57 : DomainData := ((0x3c3c00000000,3),(0,0),(71,1),[],[])

def d58 : DomainData := ((0x414100004141,3),(0,0),(71,1),[],[])

def d59 : DomainData := ((0x441100004411,3),(0,0),(71,1),[],[])

def d60 : DomainData := ((0x444400004444,3),(0,0),(71,1),[[1]],[])

def d61 : DomainData := ((0x444444440000,3),(0,0),(71,1),[[2]],[])

def d62 : DomainData := ((0x666600000000,3),(0,0),(71,1),[],[])

def d63 : DomainData := ((0xa0a000005050,3),(0,0),(71,1),[],[])

def d64 : DomainData := ((0xa0a0a0a00000,4),(0,0),(71,1),[],[])

def d65 : DomainData := ((0xc0300000c030,2),(0,0),(71,1),[],[])

def d66 : DomainData := ((0xc0c0c0c00000,2),(0,0),(71,1),[],[])

def d67 : DomainData := ((0xcc3300000000,3),(0,0),(71,1),[],[])

def d68 : DomainData := ((0x3003000030030,2),(0,0),(71,1),[],[])

def d69 : DomainData := ((0x11002200110022,2),(0,0),(71,1),[],[])

def d70 : DomainData := ((0x11110000111100,3),(0,0),(71,1),[],[])

def d71 : DomainData := ((0x22001100220011,2),(0,0),(71,1),[],[])

def d72 : DomainData := ((0x22002200110011,2),(0,0),(4549,1),[],[])

def d73 : DomainData := ((0x30000300300003,2),(0,0),(71,1),[],[])

def d74 : DomainData := ((0x30300000303000,2),(0,0),(71,1),[],[])

def d75 : DomainData := ((0x33000000330000,2),(0,0),(71,1),[],[])

def d76 : DomainData := ((0x33000000cc0000,2),(0,0),(71,1),[],[])

def d77 : DomainData := ((0x33330000000000,3),(0,0),(71,1),[],[])

def d78 : DomainData := ((0x3c0000003c0000,2),(0,0),(71,1),[],[])

def d79 : DomainData := ((0x44004444004400,3),(0,0),(71,1),[],[])

def d80 : DomainData := ((0x50005050005000,3),(0,0),(71,1),[],[])

def d81 : DomainData := ((0x55000055000000,3),(0,0),(71,1),[],[])

def d82 : DomainData := ((0x5500aa00000000,2),(0,0),(71,1),[],[])

def d83 : DomainData := ((0x55550000000000,3),(0,0),(71,1),[],[])

def d84 : DomainData := ((0x66000000660000,3),(0,0),(71,1),[],[])

def d85 : DomainData := ((0x66006600000000,3),(0,0),(71,1),[],[])

def d86 : DomainData := ((0xa000a0a000a000,3),(0,0),(71,1),[],[])

def d87 : DomainData := ((0xaa000000550000,3),(0,0),(71,1),[],[])

def d88 : DomainData := ((0xaa0000aa000000,3),(0,0),(71,1),[],[])

def d89 : DomainData := ((0xc000c0c000c000,2),(0,0),(71,1),[],[])

def d90 : DomainData := ((0xcc0000cc000000,3),(0,0),(71,1),[],[])

def d91 : DomainData := ((0xcc003300000000,2),(0,0),(71,1),[],[])

def d92 : DomainData := ((0xcccc0000000000,3),(0,0),(71,1),[],[])

def d93 : DomainData := ((0xf00000000f0000,2),(0,0),(71,1),[],[])

def d94 : DomainData := ((0xf00000f0000000,2),(0,0),(4547,1),[],[])

def d95 : DomainData := ((0xf0000f00000000,2),(0,0),(71,1),[],[])

def d96 : DomainData := ((0xf0f00000000000,2),(0,0),(71,1),[],[])

def d97 : DomainData := ((0xff000000000000,2),(0,0),(71,1),[],[])

def d98 : DomainData := ((0x101010110101010,3),(0,0),(71,1),[],[])

def d99 : DomainData := ((0x101101001011010,3),(0,0),(71,1),[],[])

def d100 : DomainData := ((0x303303000000000,3),(0,0),(71,1),[],[])

def d101 : DomainData := ((0x404040440404040,2),(0,0),(4549,1),[],[])

def d102 : DomainData := ((0x404404004044040,3),(0,0),(71,1),[],[])

def d103 : DomainData := ((0xc0c0000c0c00000,3),(0,0),(71,1),[],[])

def d104 : DomainData := ((0x1010101010101010,2),(0,0),(71,1),[],[])

def d105 : DomainData := ((0x1010101040404040,3),(0,0),(71,1),[],[])

def d106 : DomainData := ((0x1020102010201020,2),(0,0),(71,1),[],[])

def d107 : DomainData := ((0x1100110000110011,3),(0,0),(71,1),[],[])

def d108 : DomainData := ((0x2020101020201010,2),(0,0),(71,1),[],[])

def d109 : DomainData := ((0x2020202010101010,3),(0,0),(71,1),[],[])

def d110 : DomainData := ((0x2020202080808080,3),(0,0),(71,1),[],[])

def d111 : DomainData := ((0x2222000011110000,3),(0,0),(71,1),[],[])

def d112 : DomainData := ((0x2222000088880000,3),(0,0),(71,1),[],[])

def d113 : DomainData := ((0x2222111100000000,3),(0,0),(71,1),[],[])

def d114 : DomainData := ((0x30003000c000c000,2),(0,0),(71,1),[],[])

def d115 : DomainData := ((0x3030000000003030,3),(0,0),(71,1),[],[])

def d116 : DomainData := ((0x30300000c0c00000,2),(0,0),(4547,1),[],[])

def d117 : DomainData := ((0x3030c0c000000000,2),(0,0),(71,1),[],[])

def d118 : DomainData := ((0x4040404004040404,3),(0,0),(71,1),[],[])

def d119 : DomainData := ((0x4040404010101010,3),(0,0),(71,1),[],[])

def d120 : DomainData := ((0x4040404080808080,2),(0,0),(71,1),[],[])

def d121 : DomainData := ((0x4141414100000000,3),(0,0),(71,1),[],[])

def d122 : DomainData := ((0x4400004444000044,3),(0,0),(71,1),[],[])

def d123 : DomainData := ((0x4400440000440044,2),(0,0),(4549,1),[],[])

def d124 : DomainData := ((0x4411000044110000,3),(0,0),(71,1),[],[])

def d125 : DomainData := ((0x4444000044440000,2),(0,0),(4550,1),[[2]],[])

def d126 : DomainData := ((0x4444111100000000,3),(0,0),(71,1),[[3]],[])

def d127 : DomainData := ((0x4444444400000000,3),(0,0),(71,1),[[3]],[])

def d128 : DomainData := ((0x5050000050500000,3),(0,0),(71,1),[[4]],[])

def d129 : DomainData := ((0x5050505000000000,3),(0,0),(71,1),[[4]],[])

def d130 : DomainData := ((0x50a0000050a00000,3),(0,0),(71,1),[],[])

def d131 : DomainData := ((0x50a050a000000000,3),(0,0),(71,1),[],[])

def d132 : DomainData := ((0x5500000000550000,3),(0,0),(71,1),[],[])

def d133 : DomainData := ((0x6060000060600000,3),(0,0),(71,1),[],[])

def d134 : DomainData := ((0x6060606000000000,3),(0,0),(71,1),[],[])

def d135 : DomainData := ((0x6666000000000000,4),(0,0),(71,1),[[3]],[])

def d136 : DomainData := ((0x8020802080208020,2),(0,0),(71,1),[],[])

def d137 : DomainData := ((0x8040804080408040,3),(0,0),(71,1),[],[])

def d138 : DomainData := ((0x8484000084840000,2),(0,0),(4550,1),[],[])

def d139 : DomainData := ((0x8844000088440000,2),(0,0),(4550,1),[],[])

def d140 : DomainData := ((0x8844884400000000,3),(0,0),(71,1),[],[])

def d141 : DomainData := ((0x8888222200000000,3),(0,0),(71,1),[],[])

def d142 : DomainData := ((0x9000900090009000,2),(0,0),(4550,1),[],[])

def d143 : DomainData := ((0x9090000090900000,3),(0,0),(71,1),[],[])

def d144 : DomainData := ((0x9090909000000000,3),(0,0),(71,1),[],[])

def d145 : DomainData := ((0x9900990000000000,3),(0,0),(71,1),[],[])

def d146 : DomainData := ((0x9999000000000000,3),(0,0),(71,1),[],[])

def d147 : DomainData := ((0xa00000a0a00000a0,3),(0,0),(71,1),[],[])

def d148 : DomainData := ((0xa000a00050005000,2),(0,0),(71,1),[],[])

def d149 : DomainData := ((0xa0500000a0500000,3),(0,0),(71,1),[],[])

def d150 : DomainData := ((0xa050a05000000000,3),(0,0),(71,1),[],[])

def d151 : DomainData := ((0xa0a000000a0a0000,3),(0,0),(71,1),[[5]],[])

def d152 : DomainData := ((0xa0a00000a0a00000,3),(0,0),(71,1),[[5]],[])

def d153 : DomainData := ((0xa0a0a0a000000000,3),(0,0),(71,1),[[5]],[])

def d154 : DomainData := ((0xaa0000aa00000000,3),(0,0),(71,1),[],[])

def d155 : DomainData := ((0xaa55000000000000,3),(0,0),(71,1),[],[])

def d156 : DomainData := ((0xaaaa000000000000,3),(0,0),(71,1),[[5]],[])

def d157 : DomainData := ((0xc000c00030003000,2),(0,0),(71,1),[],[])

def d158 : DomainData := ((0xc0c000000c0c0000,3),(0,0),(71,1),[],[])

def d159 : DomainData := ((0xc0c00c0c00000000,3),(0,0),(71,1),[],[])

def d160 : DomainData := ((0xc0c0303000000000,3),(0,0),(71,1),[],[])

def d161 : DomainData := ((0xc0c0c0c000000000,2),(0,0),(71,1),[],[])

def d162 : DomainData := ((0xc3c3000000000000,3),(0,0),(71,1),[],[])

def d163 : DomainData := ((0xcc0000cc00000000,2),(0,0),(71,1),[],[])

def d164 : DomainData := ((0xcccc000000000000,3),(0,0),(71,1),[[3]],[])

def d165 : DomainData := ((0xf00000f000000000,3),(0,0),(71,1),[],[])

def d166 : DomainData := ((0xf000f00000000000,2),(0,0),(71,1),[],[])

def d167 : DomainData := ((0xf00f000000000000,2),(0,0),(71,1),[],[])

def d168 : DomainData := ((0x11331133,4),(0,0),(79,1),[[16]],[])

def d169 : DomainData := ((0x33113311,4),(0,0),(79,1),[[16]],[])

def d170 : DomainData := ((0x33331111,4),(0,0),(79,1),[[16]],[])

def d171 : DomainData := ((0x33333030,3),(0,0),(79,1),[[14]],[])

def d172 : DomainData := ((0x33333300,3),(0,0),(79,1),[[12]],[])

def d173 : DomainData := ((0x50505555,4),(0,0),(79,1),[[0]],[])

def d174 : DomainData := ((0x55005555,4),(0,0),(79,1),[[0]],[])

def d175 : DomainData := ((0x55115511,4),(0,0),(79,1),[[16]],[])

def d176 : DomainData := ((0x55445544,4),(0,0),(79,1),[[1]],[])

def d177 : DomainData := ((0x55555050,4),(0,0),(79,1),[[23]],[])

def d178 : DomainData := ((0x8888cccc,5),(0,0),(79,1),[[1]],[])

def d179 : DomainData := ((0x88cc88cc,3),(0,0),(79,1),[[25]],[])

def d180 : DomainData := ((0x8c8c8c8c,3),(0,0),(79,1),[[24]],[])

def d181 : DomainData := ((0xaaff0000,3),(0,0),(79,1),[[29]],[])

def d182 : DomainData := ((0xafaf0000,3),(0,0),(79,1),[],[])

def d183 : DomainData := ((0xb0b0b0b0,3),(0,0),(79,1),[[26]],[])

def d184 : DomainData := ((0xbb00bb00,3),(0,0),(79,1),[[27]],[])

def d185 : DomainData := ((0xbbbb0000,4),(0,0),(79,1),[[28]],[])

def d186 : DomainData := ((0xc0ccc0cc,3),(0,0),(79,1),[],[])

def d187 : DomainData := ((0xc4c4c4c4,4),(0,0),(79,1),[[1]],[])

def d188 : DomainData := ((0xcc0ccc0c,3),(0,0),(79,1),[],[])

def d189 : DomainData := ((0xccccc0c0,5),(0,0),(79,1),[[2,15]],[])

def d190 : DomainData := ((0xcccccc00,5),(0,0),(79,1),[[2,13]],[])

def d191 : DomainData := ((0xd0d0d0d0,3),(0,0),(79,1),[[26]],[])

def d192 : DomainData := ((0xdd00dd00,3),(0,0),(79,1),[[27]],[])

def d193 : DomainData := ((0xf000ff00,3),(0,0),(79,1),[[35]],[])

def d194 : DomainData := ((0xf030f030,3),(0,0),(79,1),[[35]],[])

def d195 : DomainData := ((0xf0c0f0c0,3),(0,0),(79,1),[[35]],[])

def d196 : DomainData := ((0xf0f0f000,3),(0,0),(79,1),[[35]],[])

def d197 : DomainData := ((0xf300f300,3),(0,0),(79,1),[[35]],[])

def d198 : DomainData := ((0xf3f30000,3),(0,0),(79,1),[[31]],[])

def d199 : DomainData := ((0xf500f500,3),(0,0),(79,1),[[35]],[])

def d200 : DomainData := ((0xfa00fa00,3),(0,0),(79,1),[[35]],[])

def d201 : DomainData := ((0xfc00fc00,3),(0,0),(79,1),[[35]],[])

def d202 : DomainData := ((0xff00f000,3),(0,0),(79,1),[[35]],[])

def d203 : DomainData := ((0xff330000,3),(0,0),(79,1),[[33]],[])

def d204 : DomainData := ((0x3300003333,5),(0,0),(79,1),[[0,39,37]],[])

def d205 : DomainData := ((0xaa000000ff,3),(0,0),(79,1),[[43]],[])

def d206 : DomainData := ((0xbb000000bb,3),(0,0),(79,1),[[37]],[])

def d207 : DomainData := ((0xee000000ee,3),(0,0),(79,1),[],[])

def d208 : DomainData := ((0xf0000000ff,3),(0,0),(79,1),[],[])

def d209 : DomainData := ((0xf00000f0f0,3),(0,0),(79,1),[],[])

def d210 : DomainData := ((0xf3000000f3,3),(0,0),(79,1),[[37]],[])

def d211 : DomainData := ((0xff00000055,3),(0,0),(79,1),[[43]],[])

def d212 : DomainData := ((0xff000000cc,3),(0,0),(79,1),[],[])

def d213 : DomainData := ((0x222200003333,5),(0,0),(79,1),[[0]],[])

def d214 : DomainData := ((0x303000003333,5),(0,0),(79,1),[[0,52,53]],[])

def d215 : DomainData := ((0x30f0000030f0,3),(0,0),(79,1),[[53]],[])

def d216 : DomainData := ((0x333300000033,5),(0,0),(79,1),[[56,37,55]],[])

def d217 : DomainData := ((0x333300001111,5),(0,0),(79,1),[[0,56]],[])

def d218 : DomainData := ((0x333300003030,5),(0,0),(79,1),[[56,53,44]],[])

def d219 : DomainData := ((0x33ff00000000,4),(0,0),(79,1),[[56]],[])

def d220 : DomainData := ((0x44440000cccc,4),(0,0),(79,1),[[11]],[])

def d221 : DomainData := ((0x44cc000044cc,4),(0,0),(79,1),[[60]],[])

def d222 : DomainData := ((0x4c4c00004c4c,4),(0,0),(79,1),[[60]],[])

def d223 : DomainData := ((0x55ff00000000,3),(0,0),(79,1),[],[])

def d224 : DomainData := ((0xa0a0a0a0a0a0,4),(0,0),(79,1),[[64]],[])

def d225 : DomainData := ((0xbbbb00000000,4),(0,0),(79,1),[[56]],[])

def d226 : DomainData := ((0xc0c00000cccc,4),(0,0),(79,1),[[11]],[])

def d227 : DomainData := ((0xccff00000000,3),(0,0),(79,1),[[67]],[])

def d228 : DomainData := ((0xe0e00000e0e0,3),(0,0),(79,1),[],[])

def d229 : DomainData := ((0xeeee00000000,4),(0,0),(79,1),[[62]],[])

def d230 : DomainData := ((0xf0f00000c0c0,3),(0,0),(79,1),[],[])

def d231 : DomainData := ((0xf3f300000000,4),(0,0),(79,1),[[56]],[])

def d232 : DomainData := ((0xf5f500000000,3),(0,0),(79,1),[],[])

def d233 : DomainData := ((0x22002200330033,2),(0,0),(75,1),[[72]],[])

def d234 : DomainData := ((0x33000033330000,3),(0,0),(79,1),[[75]],[])

def d235 : DomainData := ((0x50005050505050,4),(0,0),(79,1),[[80]],[])

def d236 : DomainData := ((0x55000055550000,5),(0,0),(79,1),[[2,81]],[])

def d237 : DomainData := ((0x5500ff00000000,3),(0,0),(79,1),[],[])

def d238 : DomainData := ((0x55555500000000,3),(0,0),(79,1),[[83]],[])

def d239 : DomainData := ((0x77007700000000,3),(0,0),(79,1),[[85]],[])

def d240 : DomainData := ((0xa000a0a0a0a0a0,3),(0,0),(79,1),[[86]],[])

def d241 : DomainData := ((0xaa0000aaaa0000,3),(0,0),(79,1),[[88]],[])

def d242 : DomainData := ((0xc000c0c0c0c0c0,3),(0,0),(79,1),[],[])

def d243 : DomainData := ((0xcc00ff00000000,3),(0,0),(79,1),[],[])

def d244 : DomainData := ((0xcccccc00000000,3),(0,0),(79,1),[[92]],[])

def d245 : DomainData := ((0xee000000ee0000,3),(0,0),(79,1),[[84]],[])

def d246 : DomainData := ((0xee00ee00000000,3),(0,0),(79,1),[[85]],[])

def d247 : DomainData := ((0xf00000f0f00000,2),(0,0),(71,1),[[94]],[])

def d248 : DomainData := ((0xf3000000f30000,3),(0,0),(79,1),[[75]],[])

def d249 : DomainData := ((0xf300f300000000,3),(0,0),(79,1),[],[])

def d250 : DomainData := ((0xff005500000000,3),(0,0),(79,1),[[97]],[])

def d251 : DomainData := ((0xff00cc00000000,3),(0,0),(79,1),[[97]],[])

def d252 : DomainData := ((0xff00f000000000,3),(0,0),(79,1),[[97]],[])

def d253 : DomainData := ((0x333000003330000,3),(0,0),(79,1),[[75]],[])

def d254 : DomainData := ((0xfff000000000000,3),(0,0),(79,1),[[97]],[])

def d255 : DomainData := ((0x1010111110101111,4),(0,0),(79,1),[[46]],[])

def d256 : DomainData := ((0x1010303010103030,3),(0,0),(79,1),[[53]],[])

def d257 : DomainData := ((0x1050105010501050,3),(0,0),(79,1),[[104]],[])

def d258 : DomainData := ((0x1100111111001111,4),(0,0),(79,1),[[46]],[])

def d259 : DomainData := ((0x1111000011111111,4),(0,0),(79,1),[[16]],[])

def d260 : DomainData := ((0x1111101011111010,3),(0,0),(79,1),[[99]],[])

def d261 : DomainData := ((0x1111110011111100,3),(0,0),(79,1),[[70]],[])

def d262 : DomainData := ((0x1133000011330000,3),(0,0),(79,1),[[75]],[])

def d263 : DomainData := ((0x1133113300000000,3),(0,0),(79,1),[],[])

def d264 : DomainData := ((0x1155115500000000,3),(0,0),(79,1),[],[])

def d265 : DomainData := ((0x2020202030303030,3),(0,0),(79,1),[[109]],[])

def d266 : DomainData := ((0x2222000033330000,3),(0,0),(79,1),[[111]],[])

def d267 : DomainData := ((0x2233000022330000,3),(0,0),(79,1),[[75]],[])

def d268 : DomainData := ((0x3000303030003030,3),(0,0),(79,1),[[53]],[])

def d269 : DomainData := ((0x3010301030103010,3),(0,0),(79,1),[[104]],[])

def d270 : DomainData := ((0x3030000030303030,3),(0,0),(79,1),[[115]],[])

def d271 : DomainData := ((0x3030303010101010,3),(0,0),(79,1),[[109]],[])

def d272 : DomainData := ((0x3033000030330000,3),(0,0),(79,1),[[75]],[])

def d273 : DomainData := ((0x3300333300000000,4),(0,0),(79,1),[[56]],[])

def d274 : DomainData := ((0x3333000000330000,3),(0,0),(79,1),[[75]],[])

def d275 : DomainData := ((0x3333330000000000,4),(0,0),(79,1),[[77]],[])

def d276 : DomainData := ((0x4040404044444444,4),(0,0),(79,1),[[1]],[])

def d277 : DomainData := ((0x4444004444440044,4),(0,0),(79,1),[[2]],[])

def d278 : DomainData := ((0x4444404044444040,4),(0,0),(79,1),[[2]],[])

def d279 : DomainData := ((0x5040504050405040,3),(0,0),(79,1),[],[])

def d280 : DomainData := ((0x5050000055550000,5),(0,0),(79,1),[[4,2]],[])

def d281 : DomainData := ((0x5050505000005050,5),(0,0),(79,1),[[4]],[])

def d282 : DomainData := ((0x5050505010101010,5),(0,0),(79,1),[[4,119,104]],[])

def d283 : DomainData := ((0x5050555500000000,5),(0,0),(79,1),[[4]],[])

def d284 : DomainData := ((0x5055505500000000,4),(0,0),(79,1),[[129]],[])

def d285 : DomainData := ((0x5454000054540000,5),(0,0),(79,1),[[3,128,2]],[])

def d286 : DomainData := ((0x5454545400000000,5),(0,0),(79,1),[[3,129]],[])

def d287 : DomainData := ((0x5511000055110000,3),(0,0),(79,1),[[124]],[])

def d288 : DomainData := ((0x5555000011110000,5),(0,0),(79,1),[[4,3]],[])

def d289 : DomainData := ((0x5555111100000000,5),(0,0),(79,1),[[4,3]],[])

def d290 : DomainData := ((0x55ff000000000000,5),(0,0),(79,1),[[4,3]],[])

def d291 : DomainData := ((0x7777000000000000,5),(0,0),(79,1),[[4,3]],[])

def d292 : DomainData := ((0x8080a0a08080a0a0,3),(0,0),(79,1),[],[])

def d293 : DomainData := ((0x8080c0c08080c0c0,3),(0,0),(79,1),[],[])

def d294 : DomainData := ((0x80c080c080c080c0,3),(0,0),(79,1),[[137]],[])

def d295 : DomainData := ((0x8888aaaa00000000,3),(0,0),(79,1),[[141]],[])

def d296 : DomainData := ((0x88cc000088cc0000,2),(0,0),(78,1),[[139]],[])

def d297 : DomainData := ((0x88cc88cc00000000,3),(0,0),(79,1),[[140]],[])

def d298 : DomainData := ((0x8c8c00008c8c0000,2),(0,0),(78,1),[[138]],[])

def d299 : DomainData := ((0x8c8c8c8c00000000,3),(0,0),(79,1),[],[])

def d300 : DomainData := ((0xa000a0a0a000a0a0,3),(0,0),(79,1),[[147]],[])

def d301 : DomainData := ((0xa0a0a000a0a0a000,4),(0,0),(79,1),[[152]],[])

def d302 : DomainData := ((0xa0a0a0a000a000a0,4),(0,0),(79,1),[[153]],[])

def d303 : DomainData := ((0xa0a0f0f000000000,4),(0,0),(79,1),[[153]],[])

def d304 : DomainData := ((0xa0f0a0f000000000,5),(0,0),(79,1),[[5,0x508896,150]],[])

def d305 : DomainData := ((0xaa00aaaa00000000,3),(0,0),(79,1),[[154]],[])

def d306 : DomainData := ((0xaaff000000000000,5),(0,0),(79,1),[[5,97,155]],[])

def d307 : DomainData := ((0xafaf000000000000,5),(0,0),(79,1),[[5]],[])

def d308 : DomainData := ((0xb000b000b000b000,2),(0,0),(78,1),[[142]],[])

def d309 : DomainData := ((0xb0b0b0b000000000,5),(0,0),(79,1),[[5,0x510890,144]],[])

def d310 : DomainData := ((0xbb00bb0000000000,3),(0,0),(79,1),[[145]],[])

def d311 : DomainData := ((0xc040c040c040c040,3),(0,0),(79,1),[[137]],[])

def d312 : DomainData := ((0xc0c0cccc00000000,4),(0,0),(79,1),[[161,159]],[])

def d313 : DomainData := ((0xc0c0f0f000000000,4),(0,0),(79,1),[[161,160]],[])

def d314 : DomainData := ((0xc0f0c0f000000000,3),(0,0),(79,1),[[161]],[])

def d315 : DomainData := ((0xc4c4c4c400000000,5),(0,0),(79,1),[[3,161]],[])

def d316 : DomainData := ((0xcc0ccc0c00000000,3),(0,0),(79,1),[],[])

def d317 : DomainData := ((0xcc44cc4400000000,5),(0,0),(79,1),[[3,0x50888c,140]],[])

def d318 : DomainData := ((0xccccc0c000000000,5),(0,0),(79,1),[[3,161]],[])

def d319 : DomainData := ((0xcccccc0000000000,5),(0,0),(79,1),[[3,92]],[])

def d320 : DomainData := ((0xd000d000d000d000,2),(0,0),(78,1),[[142]],[])

def d321 : DomainData := ((0xd0d0d0d000000000,5),(0,0),(79,1),[[4,161,144]],[])

def d322 : DomainData := ((0xdd00dd0000000000,3),(0,0),(79,1),[[145]],[])

def d323 : DomainData := ((0xe0e0e0e000000000,5),(0,0),(79,1),[[5,161,134]],[])

def d324 : DomainData := ((0xeeee000000000000,5),(0,0),(79,1),[[5,3]],[])

def d325 : DomainData := ((0xf000f0f000000000,4),(0,0),(79,1),[[166,165]],[])

def d326 : DomainData := ((0xf000ff0000000000,3),(0,0),(79,1),[[166]],[])

def d327 : DomainData := ((0xf030f03000000000,3),(0,0),(79,1),[[166]],[])

def d328 : DomainData := ((0xf050f05000000000,5),(0,0),(79,1),[[4,166,150]],[])

def d329 : DomainData := ((0xf0a0f0a000000000,5),(0,0),(79,1),[[5,166,131]],[])

def d330 : DomainData := ((0xf0f0c0c000000000,5),(0,0),(79,1),[[4,161,5]],[])

def d331 : DomainData := ((0xf0f0f00000000000,5),(0,0),(79,1),[[4,166,5]],[])

def d332 : DomainData := ((0xf0ff000000000000,5),(0,0),(79,1),[[4,97,5]],[])

def d333 : DomainData := ((0xf500f50000000000,3),(0,0),(79,1),[[166]],[])

def d334 : DomainData := ((0xfcfc000000000000,5),(0,0),(79,1),[[4,164,5]],[])

def d335 : DomainData := ((0xff33000000000000,3),(0,0),(79,1),[],[])

def d336 : DomainData := ((0x99999999,6),(0,0),(79,1),[[0,26,27,28,0x70041a,0x51081a,0x51081c,0x61081a,0x61081b]],[])

def d337 : DomainData := ((0xaaaa5555,5),(0,0),(79,1),[[0,1]],[])

def d338 : DomainData := ((0xc3c3c3c3,5),(0,0),(79,1),[[9,31,18]],[])

def d339 : DomainData := ((0xcc33cc33,5),(0,0),(79,1),[[10,33,19]],[])

def d340 : DomainData := ((0xcccc3333,5),(0,0),(79,1),[[0,34]],[])

def d341 : DomainData := ((0x33330000cccc,5),(0,0),(79,1),[[56,47,11,54,38]],[])

def d342 : DomainData := ((0x333333330000,5),(0,0),(79,1),[[56,40,48]],[])

def d343 : DomainData := ((0x3c3c00003c3c,5),(0,0),(79,1),[[57,50,8,53,41]],[])

def d344 : DomainData := ((0x666600006666,5),(0,0),(79,1),[[1,62,42]],[])

def d345 : DomainData := ((0xaaaa00005555,6),(0,0),(79,1),[[1,0,43,63,51,0x707c3f,0x50842b,0x707c2b,0x608433,0x60843f,0x70842b]],[])

def d346 : DomainData := ((0xcc330000cc33,5),(0,0),(79,1),[[67,59,10,65,37]],[])

def d347 : DomainData := ((0xcccccccc0000,5),(0,0),(79,1),[[34,61,66,0x60043d]],[])

def d348 : DomainData := ((0xf0f0f0f00000,5),(0,0),(79,1),[[64]],[])

def d349 : DomainData := ((0x33330000333300,5),(0,0),(79,1),[[12,70,77,74,75]],[])

def d350 : DomainData := ((0x55005555005500,5),(0,0),(79,1),[[80,81,79]],[])

def d351 : DomainData := ((0xcc00cccc00cc00,5),(0,0),(79,1),[[90,79,89,0x50044f]],[])

def d352 : DomainData := ((0xf000f0f000f000,5),(0,0),(79,1),[[80,94,35,89,86]],[])

def d353 : DomainData := ((0xff0000ff000000,5),(0,0),(79,1),[[90,81,94,0x500051,88,97,0x508458,0x500058]],[])

def d354 : DomainData := ((0xffff0000000000,5),(0,0),(79,1),[[77,83,92,96,97]],[])

def d355 : DomainData := ((0x303303003033030,5),(0,0),(79,1),[[100,99,14,53,68]],[])

def d356 : DomainData := ((0xc0c0c0cc0c0c0c0,5),(0,0),(79,1),[[103,45,101]],[])

def d357 : DomainData := ((0x1111111144444444,5),(0,0),(79,1),[[1,105,2]],[])

def d358 : DomainData := ((0x2222111122221111,5),(0,0),(79,1),[[0,113,108,71]],[])

def d359 : DomainData := ((0x30303030c0c0c0c0,5),(0,0),(79,1),[[116,105,114,54,110]],[])

def d360 : DomainData := ((0x3030c0c03030c0c0,4),(0,0),(79,1),[[117]],[])

def d361 : DomainData := ((0x33330000cccc0000,5),(0,0),(79,1),[[2,116,0x607c70,76,112,0x610e07c70,0x608470]],[])

def d362 : DomainData := ((0x4444444411111111,6),(0,0),(79,1),[[3,119,0]],[])

def d363 : DomainData := ((0x5050050550500505,5),(0,0),(79,1),[[4,21]],[])

def d364 : DomainData := ((0x5050505005050505,5),(0,0),(79,1),[[4,118]],[])

def d365 : DomainData := ((0x5050505050505050,5),(0,0),(79,1),[[281]],[])

def d366 : DomainData := ((0x5555555500000000,5),(0,0),(79,1),[[283]],[])

def d367 : DomainData := ((0x5555aaaa00000000,6),(0,0),(79,1),[[4,3,82]],[])

def d368 : DomainData := ((0x6666000066660000,6),(0,0),(79,1),[[2,133,135,84,0x700885,0x710885,0x610854,0x610887,0x410885,0x700854,0x600887,0x500487]],[])

def d369 : DomainData := ((0x6666666600000000,6),(0,0),(79,1),[[3,62,85,134,135,0x710886,0x500886,0x610855,0x610887,0x600855,0x510855,0x500855,0x410886,0x600886]],[])

def d370 : DomainData := ((0x8844884488448844,5),(0,0),(79,1),[[140,137,25,139]],[])

def d371 : DomainData := ((0x9090909090909090,5),(0,0),(79,1),[[26,143,142,0x510890,144,104,0x51081a]],[])

def d372 : DomainData := ((0x9999999900000000,5),(0,0),(79,1),[[145,144,146]],[])

def d373 : DomainData := ((0xa0a05050a0a05050,5),(0,0),(79,1),[[5,108]],[])

def d374 : DomainData := ((0xa0a0a0a050505050,6),(0,0),(79,1),[[5,63,109,148,0x50846d,0x60846d]],[])

def d375 : DomainData := ((0xaa550000aa550000,5),(0,0),(79,1),[[155,149,29,139]],[])

def d376 : DomainData := ((0xaaaa000055550000,6),(0,0),(79,1),[[5,2,111,87,0x60846f,0x70fc6f]],[])

def d377 : DomainData := ((0xaaaa555500000000,5),(0,0),(79,1),[[5,113]],[])

def d378 : DomainData := ((0xc0c0c0c00c0c0c0c,5),(0,0),(79,1),[[158,118,161,0x50fc76]],[])

def d379 : DomainData := ((0xc0c0c0c030303030,5),(0,0),(79,1),[[119,161,157]],[])

def d380 : DomainData := ((0xc3c3c3c300000000,5),(0,0),(79,1),[[162,121,161,0x500879]],[])

def d381 : DomainData := ((0xcccc333300000000,6),(0,0),(79,1),[[160,56,164,141,126,0x507c8d,0x507c7e,0x607c8d,0x607c7e,91,0x60848d,0x50848d]],[])

def d382 : DomainData := ((0xf0f000000000f0f0,5),(0,0),(79,1),[[4,115,5]],[])

def d383 : DomainData := ((0xf0f000000f0f0000,5),(0,0),(79,1),[[4,158,151]],[])

def d384 : DomainData := ((0xf0f00f0f00000000,5),(0,0),(79,1),[[4,159,5]],[])

def d385 : DomainData := ((0xfcfc303000000000,7),(0,11),(95,0x1000a),[[334,4,164,5,3,160,0x61094e,0x40894e,0x70894e,0x51901094e,0x510c0894e,0x51094e,0x41094e,0x6004a4,0x71094e,0x40094e],[0x4004a4,0x510c0094e,0x60094e,0x50854e,0x60894e,0x51100894e,0x4000a0,0x50894e,0x6000a4,0x40054e,0x510c0054e,0x60054e,0x51900054e,0x70014e,0x71120894e,0x510e1094e],[0x510c1094e,0x510e0894e,0x4000a4,0x6000a0,0x40810854e]],[[(0x68824400,1,0x152c7dd58500554200652164195552950c),(0x68864400,1,0x153f0045c8a5b00b548536),(0x64ca4400,1,0x154301600800665954254253e),(0x64400,0x1000200010000,0x197b58566d66d52a7dd58500551654253e0046778b0015a565395395168b50065a58b000653651d007526a8f641a9900d5165395165780065a58b052100752965e50b53953964179300d53f006551004543539711),(0x44800,1,0x101c53e53601d53e8497e05c853f95650b5210110067e05c800f53e5a50036475e55260067e05c800364771157da9260584752153657d540007543830526a99659006521006521536711),(0x64800,1,0x153601d53e8497e05c853f9567940115430116b75165755345e55c80075c8a8f641a9900d51653952154352157da9260584752153654000754362253650e0185e553953653250c),(0x78840,1,0x100553f7dd53f53f00584a68152c5215c85c857d00b6b75165c8847661a4052154353653f0045c800865900b548536536),(0x64c80,1,0x101b5395d200d0040085d200653482300774301655a02300d0160066595c70255e553f0067e054382382353453f95495453e),(0x74840,1,0x100b5c80075c884752c00d53f7bb53902100c5c8647a56a56006521a8f641a9900da93521539536),(0x78c40,1,0x152ca9851800402353453f60e0215210116b75165c877e56957855a54354353e53e),(64,0x10007000900060008000500040003,0x1a996625210066050075c80087dc53f58553e5450060160236620165166b751697b55a00d02301653f00853653a5a50036475c80075c860553902100301850e53e00655a53e71157471153e00255c9549545ad50f606)]])

def d386 : DomainData := ((0xff0000ff00000000,5),(11,0),(79,1),[[154,165,163,0x6004a5]],[])

def d387 : DomainData := ((0x5555000055570000,6),(11,0),(95,1),[[236]],[])

def d388 : DomainData := ((0x5555004055550000,6),(11,0),(95,1),[[236]],[])

def d389 : DomainData := ((0xa0ffa0ff00000000,7),(11,9),(95,0x10008),[[153,304,5,237,97,243,251,249,252,0x508499,250,91,0x500499,0x508930,0x5088ef,0x511208530],[0x511008530,0x508896,0x600499,0x510508930,0x5108fb,0x608896,82,246,239,150,0x608530,0x408530,0x708530,0x507d30,0x501008530,0x510c08530],[0x508530,0x501308530]],[[(0x65000,1,0x162000800e00851600e55f011576677a5700855f62000800e6ef55f98b01356901157552c57501550e98b57856457500f7e85578b85765640115ba0110145765647e200556a00256a7e282170756901250e77e5645645f9005002825),(0x6cc40,1,0x19830037bc5f901d01f54353e00601d6ef51666100953f00a65562201d59b6efa93a5c01b003a5c84877a55a01959e544a5c5bc6610036580035c851150c),(0x7cc80,1,0x150b66d01aa4100301b66d01a52100601951801c006a5c01b61383901959e),(0x710c0,1,0x157d5165c802253e01d95501c01b85b00958501750e58500951656400900501e6ee59e),(0x74c00,1,0x100698253f00655f00da9455100253157d003551578008002538),(0x69000,1,0x100955f56b53f8d55319785aa010a1aa1a578578578),(0x7d0c0,1,0x101e52153901f50e01f54354060e59600555f00562f53e),(0x7cc00,1,0x160553f00354353e62000664b67359e),(64,0x100060003000200010005000000070004,0x155851601e95501b60069384b00053801d521a5c00d53902359d59653e54550b74301c00f54200900358b01859e0200006aa0026aa53a54398153f00384150b01950c53201000559e52950b53f57d62000600e5165c800559e59950d51d59e)]])

def d390 : DomainData := ((0xccddffaa00000000,7),(20,23),(95,0x10016),[[319,164,3,0x51093f,83,82,0x500453,0x60893f,0x500053,92,0x60811093f,0x61011093f,0x700053,295,0x50893f,0x510d0893f],[0x700d0893f,0x700453,0x60810893f,0x51120893f,0x40810893f,0x4000a4,0x70893f,0x40853f,0x60853f,0x510c0853f,0x51820893f,0x40893f,0x50093f,0x60093f,141,0x607c8d],[0x700d0093f,0x507c8d,0x70090093f,0x51820093f,0x51020093f,0x608e0093f,0x608a0093f,0x408e0093f,0x408a0093f,0x50853f,0x50130853f,0x60053f,0x50130053f,0x70853f,0x50053f,0x60013f],[0x50013f,0x50100853f,0x50120853f,0x70820853f,0x710d0893f,0x40053f,0x70053f,0x40093f,0x40013f,0x70013f,0x50100013f,0x50130013f]],[[(0x6c424c00,1,0x150e98284b01465855f56900c74401251861354550c),(0x78864c00,1,0x101551658550e5346055e4578),(0x64824c00,1,0x150e54056474470756250c),(0x64c29000,1,0x1a5853f58553f55651b63551b6ef9a2538),(0x64c6c840,1,0x15ba01c8a301255a66b),(0x6442c840,1,0x1009a8901457601451800358c),(0x64c24c40,1,0x150e5405645ef011744578),(0x58c64c40,1,0x150e02c71860001b518),(0x64c00,0x1000100020000,0x17e052c58a52c53e00552657801701852c57853e540578007a5801100955a53e53401155f8230070116f05645f950e53462a5e400553478600755b50ea5800853f0055340117bb52a00801253f011a570070115165bb00e59e),(0x6c840,0x100040005,0x167300c55a75251603102002f6ce0096ce02c00a02d51859c52157803067550e55f66b0205c550e02e84602c00a02d51800501a00355a02c71860001b55a7bd00a55151d55f66b6b152a65e578),(0x64c40,0x100070006,0x10335bc6736220045ef03200400a51802051654854854001a5c384602c00365851d69200a5407bd68e62201ba4101753100501a5c35ba01b54057801b98454003068e62201e0035648b500e62f50b52a65e578),(0x69000,0x10003,0x102951602b51600700d53100753f028a975ce01000765660553f53401053461c97f01099f007a9801065602078652061c51897451b56751602851861c0095c754565e5160075c75ef0040236e301d538),(0x78c80,1,0x15167865180105345ce5a501002c52101a69a0055baa4002c71860001b5ba52152103550e5215ef00367303250c0026aa),(0x68c00,1,0x17948b57860070025315c35348b57866228c35408300115786ce00a00c51857851659656401d00b5ef01d00455c578),(0x64800,1,0x153e8be57500b5380086057bb55b55a5437bb74383600ca4400358e98355a6220035f6711),(0x74800,1,0x100d53152162253400153157d50e52654300551654800a51879253157852c55b79351800553460500753453e00459e)],[(0x65000,1,0x158575653801f00760e0230215f953f60d00701053460d5a6a9801f50e89071989002150e56702068101455159d60d60d02251601f5f901c538),(0x7cc80,1,0x101053488a5a501001a69a52102c50e52103700050e50d53400554860500754802d51600a70754802d66073402d59e),(0x70c80,1,0x197255a01055b01003052101b69aa407bc01753103450e52100701055a53400a0110045b081e),(0x74c80,1,0x157052101b00755a69a58069a5215217b500853f66b5340085c300801e0047b7),(0x7d080,1,0x100752155b98a52155b51854498997f55a62102c53800d59e),(0x74c00,1,0x153400d5315be01b00701a52c54866d59b7bd52c57852c578578),(64,0x100140011000c00130012000a0009000b0010000d00150008000f000e,0x10036055a558453402154065803b53800d59e5a554478658478600d59e018a9f01154800967303a50c00d59e5f25a500798453400a7e00025815c27d661453a00759c54453401a01e65568c62b52c0165317bc52c578011578a6650c50c)]])

def d391 : DomainData := ((0x5555ffff,5),(43,0),(95,1),[[173]],[])

def d392 : DomainData := ((0x55ff55ff,5),(43,0),(95,1),[[168]],[])

def d393 : DomainData := ((0x77777777,5),(43,0),(95,1),[[168]],[])

def d394 : DomainData := ((0xbbbbbbbb,7),(43,21),(95,0x10014),[[185,6,170,168,169,16,336,0x618d50,184,0,0x5108a8,0x5108a9,0x508410,0x518d50,0x6101108a8,0x7088b9],[0x709118d50,0x608108410,0x719a11218118d50,0x711608d18d50,14,0x509118d50,0x618118d50,0x511218118d50,0x508d18d50,0x6108a8,0x6108a9,0x608410,0x518218d50,0x711118218d50,0x411118218d50,0x708d1081b],[0x508e1081a,0x7084b9,0x5084b9,0x409218d50,0x5088b9,0x709218d50,0x609218d50,0x509218d50,0x708e18d50,0x408e18d50,0x608e18d50,0x508e18d50,0x5013084b9,0x70041b,183,0x5088a8],[0x5088a9,0x610d50,0x500410,0x510d50,0x700d088a8,0x700d088a9,0x701110d50,0x511701110d50,0x719611701110d50,0x509110d50,0x709210d50,0x708d10d50,0x711209110d50,12,0x508d10d50,0x6088aa],[0x6088a8,0x6088a9,0x600410,0x520210d50,0x711520210d50,0x411520210d50,0x708d1081a,0x409210d50,0x609210d50,0x509210d50,0x500f088b9,0x70041a,0x408e10d50,0x708e10d50,0x608e10d50,0x508e10d50],[0x700d50,0x600d50,0x407ca8,28,0x500d50,0x500950,0x600950,0x500550,0x600550,0x610950,0x710950,0x410950,26,0x700950,0x700550,0x519010950],[0x510950,0x709110950,0x70fca8,0x51070fca8,0x409110950,0x707ca8,0x709210950,0x507ca8,0x708d10950,0x408d10950,27,0x708210950,0x409210950,0x708310950,0x408f10950,0x400950],[0x7000a9,0x709200550,0x400550,0x708f10950,0x708e00950]],[[(0x64828400,1,0x101f71902565889055101f61361368102351865665602150e6565445ba54a518613),(0x64428800,1,0x10460465ba04650b51b5e465804651854a5ba51804950e049518a4fa14a1404850e0475186136b1),(0x68c34840,1,0x1516613004a44),(0x64c34840,1,0x16605218a18a1613),(0x4d474840,1,0x150b54000ba2100b069539),(0x74840,0x1000400020003,0x106306350b74356b51854a5ba68c5bf95568c57d5ef743565a5600606b84906b56506c00b77c06806b56557d7397395c852a50b54306450b54306456506703154306850b0315396c206650b0645655bb02e00853b511),(0x68400,0x10000,0x15c35ef01c5ba5805c550b6f352702d59402577b01c02b69a02c01e5ef01e02ba4083067777b02950e7f177b02601c518600a415845167bd78465e79501b894),(0x68800,0x10001,0x15a450b0435166f304f50d87550e9d150d04f8877390345ba91e57a50b67704050d04b50b03d8f950d04303d69a04a565a1304403d0038a304350e04458451604350e68c03653b02e042894),(0x64400,1,0x157050e53601959b5b452600352950d88a6595e400153101754201600b5187995bf58a5b4a4f58c50e54200d01156468c6590125bf5405425845648a164158c),(0x64800,1,0x103603650b5dc5365650405dc03f03151803e02452603b61803450e03d58c02f516a2052654468258c5650325165650325160338930325848ab03751603158c),(0x5d040,1,0x100b06050e56b51854a50e06900601252607454006954304e05b05a51653651806052601252655f54005ca2263552601252667700155c),(0x5d000,1,0x105b05a0065bf0255360590580555bf0275365bf0065bf68c5268a100768c5265848a352668c58c),(0x70840,1,0x18080620628a303161361300900b51600181b05f05f97f003529008a25),(0x55000,1,0x10560569a253657d50e01253650e5430065845165430558935c858451800668c0535f9),(0x5d080,1,0x173956b51854a50e0760060245260770310765c80300590585165365180615260245266f305e618),(0x78840,1,0x105c05c50e74374354006f50b03106b50d06e00950e54a56706e06d51865706354400454a58e)],[(0x7c840,1,0x105d05d50e56507150b06da2206d61807077805ca225c874354354306395700381b),(0x7d040,1,0x100b0720315186355260125bf03105a00b05b54004d50e03105d618),(0x7cc40,1,0x155f6570685405bf03106d05a5ef03106000458400306a55c),(0x70c40,1,0x150e56507356506056592068c95700558e),(64,0x1000e0011000a001200130010000f0005000c000b000d0007000900060008,0x156b0310757e605803105956502f50e00b05e61860805b06150e54a5f953607554052568c00305e001a250615bf00b05f05873997458400305c55c06154052568c95700581b67258550e5360605bc50d07250e56556592068c00305d56250f7d683c5ad513824)]])

def d395 : DomainData := ((0xdddddddd,7),(64,6),(95,0x10005),[[23,11,190,174,177,189,173,187,176,16,175,28,192,0x5108b0,0,0x5108af],[0x5108bb,0x5108ad,0x6108b1,0x508410,0x608108410,0x5108b1,0x6088ae,191,0x5088ae,0x5088b0,0x5088af,0x5088bb,0x500410,0x700900410,0x700d088af,0x6108ad],[0x5008ad,0x5008ae,34,0x5008b1,188,186,26,0x5084bd,179,0x510d108bd,0x510d088be,0x5000af,0x7000b0,180,0x70041a,0x5000b0],[0x5004ad,0x7000af,1,0x5000ad]],[[(0x74840,1,0x102b8e30155766a260f79602e51b02e59b8e360f00970260f70259b8e351b02555a01402d02c6606d15640115ba024001026000027513),(0x70840,1,0x102851861352400d5ef63559155b00600c541),(0x64400,1,0x100454a0150185575260140130165d301857600f01359a71750ea88557),(0x64800,1,0x100400700401552959f59b59b00999da6101e01f0158d9718557),(0x78840,1,0x152064371803100d54003100d58059084e02a57d00c00051f),(64,0x100040000000100030002,0x18c9aa67a36210065d6aa68e301557655b00956b68300a02800157700458c69f03055101a03000d54079252d59453c01a0308e301557601a54400903250cae28be51200b752531a4e5cb02850e03300a5a800602754157452a50b0250260205310250035cf02500489302585eacb57751d5135366e3)]])

def d396 : DomainData := ((0xf0f0ffff,6),(70,0),(95,1),[[6,35,173,11,21]],[])

def d397 : DomainData := ((0xf0fff0ff,5),(70,0),(95,1),[[35,186]],[])

def d398 : DomainData := ((0xf3f3f3f3,6),(70,0),(95,1),[[6,35,16,198,9,0x608410,0x600410]],[])

def d399 : DomainData := ((0xf5f5f5f5,6),(70,0),(95,1),[[23,35,187,16,174,173,24]],[])

def d400 : DomainData := ((0xfcfcfcfc,7),(70,6),(95,0x10005),[[34,11,190,189,187,1,201,35,0x5108bb,8,183,0x5088bb,196,0x6108c2,194,188],[0x4084bd,195,186,0x5084bd,179,0x700808,0x700008,180,0x7004c2,0x7004bb,0x7000bb]],[[(0x54c40,1,0x162952600755f01759b0075e401201153601258a55162b50eab255c00967457254400e55c),(0x54c00,1,0x16b10075848935445f958489358468c5f9),(0x78840,1,0x150b01374401a59b59601256454a5e654400f62a50f),(0x7c840,1,0x150b58a01754255b58a6d0011536957596),(0x74840,1,0x101700c0120195e401859601753401259654401362a50f),(64,0x100000003000200040001,0x155b0095d358481e00701a00701754a55795700753101a01d01a53e99b8c65310148cf53600557701759b00a6479590175a257b6745725745d159697f59153654a00a71365f79200e55c52600558195995900c52654458c95975155c00267450f)]])

def d401 : DomainData := ((0xff00ffff,6),(76,0),(95,1),[[6,35,174,11,22]],[])

def d402 : DomainData := ((0xff0fff0f,5),(76,0),(95,1),[[35,188]],[])

def d403 : DomainData := ((0xff33ff33,6),(76,0),(95,1),[[6,35,175,203,10,0x6108a8,0x6088a8]],[])

def d404 : DomainData := ((0xff55ff55,6),(76,0),(95,1),[[1,35,23,169,25]],[])

def d405 : DomainData := ((0xffccffcc,7),(76,5),(95,0x10004),[[34,11,190,189,187,176,1,184,35,7,0x5108b0,0x5108bb,200,0x6108c5,197,0x5084c8],[193,195,0x5088b0,0x5088bb,0x5108c8,0x5008b0,186,0x4084bd,0x5004b0,0x5000b0,0x7000b0,202,0x5084bd,179,0x700007,0x700407],[188,180,17,201]],[[(0x54c80,1,0x100768c0077bd65600301962f014a965446190075e50226180110235e500c014544019618),(0x54c00,1,0x16b101858489301858468c58489358468c5e6),(0x74840,1,0x10207e700802254802001200701c01957600802100f01950e95701c58e),(0x7c840,1,0x150b8575165766ac585022618003529016896),(64,0x10000000300020001,0x158500a61c50e5845cf00802401c02000a536aa654400454a56a52900f01460e01261c60d58400568402566158e98c5368436ae52a50b59d6f355758502359d54a55795756751d56784b5c353654a007aab65f01400b5e684c52600c0085f60085f66635e65700048ab56250c7920085f600266150f)]])

def d406 : DomainData := ((0xffff3333,6),(81,0),(95,1),[[6,34,16,182,181]],[])

def d407 : DomainData := ((0xff0000ffff,6),(81,0),(95,1),[[204]],[])

def d408 : DomainData := ((0x55ff000055ff,6),(81,0),(95,1),[[0,208,223,221,0x6088dd,0x70fcdd,0x4108dd]],[])

def d409 : DomainData := ((0xccff0000ccff,6),(81,0),(95,1),[[11,60,210,67,0x60043c,0x40843c,208]],[])

def d410 : DomainData := ((0xeeee0000eeee,6),(81,0),(95,1),[[60,11,229,228,207]],[])

def d411 : DomainData := ((0xf0f0f0f0f0f0,6),(81,0),(95,1),[[35,53,224,0x51095c,230,209,0x5084e0,0x50095c,0x4088e0]],[])

def d412 : DomainData := ((0xf5f50000f5f5,6),(81,0),(95,1),[[0,209,232,60,0x40843c,0x60043c]],[])

def d413 : DomainData := ((0xfcfc0000fcfc,6),(81,0),(95,1),[[11,60,215,57,0x40843c,0x60043c,209]],[])

def d414 : DomainData := ((0xffff000000ff,6),(81,0),(95,1),[[216]],[])

def d415 : DomainData := ((0xffff00005555,6),(81,0),(95,1),[[345]],[])

def d416 : DomainData := ((0xffff0000cccc,6),(81,0),(95,1),[[11,60,219,230,212,231,0x6100db]],[])

def d417 : DomainData := ((0x33003333333333,6),(81,0),(95,1),[[204]],[])

def d418 : DomainData := ((0x55005555555555,7),(81,0),(95,1),[[0,235,1,0x6088ec,80,350,236,0x5084ec,0x6084ec,0x510e088ec]],[])

def d419 : DomainData := ((0x5500ff005500ff,5),(81,0),(95,1),[[37,237,208,69]],[])

def d420 : DomainData := ((0x55555500555555,5),(81,0),(95,1),[[46]],[])

def d421 : DomainData := ((0xee00ee00ee00ee,5),(81,0),(95,1),[[84,207,246]],[])

def d422 : DomainData := ((0xf000f0f0f0f0f0,6),(81,0),(95,1),[[235,242,247,209,0x618560,196,194,0x408560]],[])

def d423 : DomainData := ((0xf300f300f300f3,5),(81,0),(95,1),[[37,248,249]],[])

def d424 : DomainData := ((0xff00cc00ff00cc,5),(81,0),(95,1),[[75,251]],[])

def d425 : DomainData := ((0xff00f000ff00f0,5),(81,0),(95,1),[[252,68,248]],[])

def d426 : DomainData := ((0xff00ff000000ff,5),(81,0),(95,1),[[237,208,252,251,250,210]],[])

def d427 : DomainData := ((0xff00ff00330033,5),(81,0),(95,1),[[37,252,250]],[])

def d428 : DomainData := ((0xff00ff00550055,5),(81,0),(95,1),[[237,43,252,251,250,249]],[])

def d429 : DomainData := ((0xffffff00000000,6),(81,0),(95,1),[[56,252,82,244,238,77,249]],[])

def d430 : DomainData := ((0x1133113311331133,6),(81,0),(95,1),[[104,37,168,255,73,261,0x408902,263,106,258,262,0x600902,0x707ca8]],[])

def d431 : DomainData := ((0x1155115511551155,6),(81,0),(95,1),[[16,46,257,264,17,0x40842e,0x60042e,0x608811]],[])

def d432 : DomainData := ((0x1313131313131313,5),(81,0),(95,1),[[255]],[])

def d433 : DomainData := ((0x3033303330333033,5),(81,0),(95,1),[[37,256,272]],[])

def d434 : DomainData := ((0x3131313131313131,5),(81,0),(95,1),[[255]],[])

def d435 : DomainData := ((0x3311331133113311,5),(81,0),(95,1),[[169]],[])

def d436 : DomainData := ((0x3333000033333333,6),(81,0),(95,1),[[6,75,259,270,0x600903,0x608503,0x600503]],[])

def d437 : DomainData := ((0x33330000ffff0000,6),(81,0),(95,1),[[34,23,75,116,0x500417,0x610169,182,0x400422]],[])

def d438 : DomainData := ((0x3333111133331111,6),(81,0),(95,1),[[46,75,104,113,170,0x4088ff,0x600902]],[])

def d439 : DomainData := ((0x3333330033333300,6),(81,0),(95,1),[[77,234,261,12,275,253,272,267,0x710910,0x71090b,0x508913,0x408108913,0x40855d,0x50855d,0x60055d,0x70855d],[0x50055d]],[])

def d440 : DomainData := ((0x3333333330303030,6),(81,0),(95,1),[[218]],[])

def d441 : DomainData := ((0x33ff33ff00000000,6),(81,0),(95,1),[[219,273,252,82,264,0x5100db,0x608911,0x400911,251,249,246]],[])

def d442 : DomainData := ((0x4444444455555555,6),(81,0),(95,1),[[362]],[])

def d443 : DomainData := ((0x4444cccc4444cccc,5),(81,0),(95,1),[[220]],[])

def d444 : DomainData := ((0x4455445544554455,5),(81,0),(95,1),[[276]],[])

def d445 : DomainData := ((0x44cc44cc44cc44cc,5),(81,0),(95,1),[[221]],[])

def d446 : DomainData := ((0x5050505055555555,7),(81,0),(95,1),[[0,4,365,276,280,0x408914,364,0x70896d]],[])

def d447 : DomainData := ((0x5050555550505555,7),(81,0),(95,1),[[0,4,365,0x70896d,104,60,283,363]],[])

def d448 : DomainData := ((0x5151515151515151,7),(81,0),(95,1),[[0,4,365,0x70896d,121,279,0x70016d]],[])

def d449 : DomainData := ((0x5454545454545454,7),(81,0),(95,1),[[1,365,0x70896d,257,286,285,50,0x60016d]],[])

def d450 : DomainData := ((0x5500555555005555,5),(81,0),(95,1),[[174]],[])

def d451 : DomainData := ((0x5511551155115511,5),(81,0),(95,1),[[175]],[])

def d452 : DomainData := ((0x5544554455445544,6),(81,0),(95,1),[[60,127,17,279,176,276,278]],[])

def d453 : DomainData := ((0x5555505055555050,7),(81,0),(95,1),[[3,365,260,236,129,257,0x60016d]],[])

def d454 : DomainData := ((0x5555555500550055,7),(81,0),(95,1),[[4,3,107,283,132,286,123,289,238,0x510921,264,0x50051b,0x70110051b,0x71006b]],[])

def d455 : DomainData := ((0x5555555511111111,7),(81,0),(95,1),[[16,282,0x710920,127,0x70891a,288,366,362]],[])

def d456 : DomainData := ((0x5555ffff00000000,7),(81,0),(95,1),[[3,129,56,283,367,286,237]],[])

def d457 : DomainData := ((0x55ff000055ff0000,7),(81,3),(95,0x10002),[[387,23,290,3,236,128,280,2,285,0x708d83,0x700480,75,262,0x408d83,0x711717d83,0x708882],[0x7088f5,0x720408d83,0x71170fd83,0x718408d83,0x500417,0x7088f8,0x711708983,0x500f08d83,0x400480,0x510f08d83,0x500017,0x711708583,97,0x717d83,130,245],[248,0x70fd83,4,0x408480,0x718410983,0x6111084ec,0x710f0fd83,0x710983,0x610983,0x410983,0x510983,0x701610983,0x700882,93,0x720b01610983,0x718610983],[0x510e10983,0x708983,0x608983,0x708583,0x408983,0x508983,76,0x508583,0x701508583,0x700017,0x510f0fd83,0x700508583,0x608583]],[[(0x6d000,1,0x101d01e01369300d5aa59059162259659655a5d30135d30145b754854800b57200d62001862259600e54201750e00a5c350e00a5bf00a57200400b58f596),(0x6cc40,1,0x16410080295260065260295260085488435c80285c70076035c76ae959),(64,0x100010000,0x100756600600b5725c300556669300d5aa00a56600b60300803600f02200303952600600c57203697758000858500a6396b76e200800b5315f95c70225310305630285c702f5a803156397f00b78000f00a02100479381a00851d68e01e6095d9008002a23)]])

def d458 : DomainData := ((0x55ff55ff00000000,7),(84,0),(95,1),[[129,127,263,290,131,223,237,283,0x70110051e,0x508522,286,249,252,0x700508922,0x600883,0x60047f]],[])

def d459 : DomainData := ((0x7777000077770000,7),(84,3),(95,0x10002),[[291,236,280,387,128,2,285,368,0x700480,253,272,0x708d83,0x700918,0x7008ec,23,234],[0x70091d,0x700d70,0x408d83,0x70930051d,0x711717d83,0x4004fd,267,0x709600970,75,0x700854,0x600923,0x720408d83,0x500b0091d,0x500f008ec,0x408923,274],[0x608923,0x601308d83,0x600f0091d,0x601300d70,0x708523,0x711708983,0x511308d83,0x508f00918,0x71170fd83,0x709600570,0x600523,0x718408d83,0x508523,0x500b00918,0x500f00d70,0x500f08d83],[0x700885,0x40091d,0x711708583,0x508b0091d,0x608523,0x510923,0x510918,0x710918,0x6084ec,0x710983,0x510983,84,0x510118,0x610983,0x50851d,0x40051d],[0x70051d,0x510970,0x610118,0x619317d83,0x717d83,0x70fd83,0x610923,0x410983,0x710118,0x60851d,0x610970,0x718810918,0x6111084ec,0x701610983,0x408480,0x720b01610983],[0x728b01610983,0x508210923,0x508210983,0x410118,0x718610983,0x720610983,0x519219200923,0x50880051d,0x608e10923,0x608e10970,0x510e10923,0x600970,0x519317d83,0x720410983,0x510e00923,0x710f17d83],[0x50011d,0x508923,0x6004ec,0x708983,0x508983,0x50051d,0x40851d,0x70851d,0x500970,0x608983,0x5088ec,0x708583,0x408983,0x60051d,0x600570,0x601200523],[0x400970,0x700970,133,0x500118,0x701508583,0x7011000ec,0x508b00918,0x709300118,0x70110011d,0x709100118,0x500918,0x500570,0x608583]],[[(0x6d000,1,0x103702c03501c6199b969a02c81a02e70101058e02355a02a50e7f158f0255c701c0236b173801d6c301d01300f01f71801463500d6aa00d6586475d38d052101182100c00b5f9),(0x78840,1,0x104d05c00953153e01b53e7eb53153e04304250b53e8b50548b004f50e05350b6e10525359d952103a009046606),(64,0x100010000,0x167507100f02c06001850f07502f0086aa02c06001850f07407391e07253e00653807056f06c06a06e03e0065e400356406f01002003b73a05e06e00654806d52106906881606906854806906b50b06654406258f009062703060a150477788876930040166e351d0120425c304804450d0155389c200403b65f004511002005511)]])

def d460 : DomainData := ((0x7777777700000000,7),(87,0),(95,1),[[129,56,3,283,291,85,286,135]],[])

def d461 : DomainData := ((0xa0a0a0a0aaaaaaaa,5),(87,0),(95,1),[[224]],[])

def d462 : DomainData := ((0xa0a0aaaaa0a0aaaa,5),(87,0),(95,1),[[224]],[])

def d463 : DomainData := ((0xa0a0f0f0a0a0f0f0,6),(87,0),(95,1),[[152,53,303,0x708498,209,293]],[])

def d464 : DomainData := ((0xa0aaa0aaa0aaa0aa,5),(87,0),(95,1),[[224]],[])

def d465 : DomainData := ((0xa2a2a2a2a2a2a2a2,5),(87,0),(95,1),[[224]],[])

def d466 : DomainData := ((0xa8a8a8a8a8a8a8a8,5),(87,0),(95,1),[[224]],[])

def d467 : DomainData := ((0xaaa0aaa0aaa0aaa0,5),(87,0),(95,1),[[224]],[])

def d468 : DomainData := ((0xaaaa0000aaaaaaaa,5),(87,0),(95,1),[[152]],[])

def d469 : DomainData := ((0xaaaa0000ffff0000,7),(87,8),(95,0x10007),[[376,23,152,34,185,156,241,0x400422,0x4008b9,151,87,0x408498,0x708498,0x700498,0x707c57,0x6008b9],[2,0x600422,5,0x500017,0x700017,0x710200422,0x400022,0x4004b9,0x6004b9,0x600022,0x6012004b9,0x600e00022,0x708008498,0x700417,0x7088b9,0x5084b9],[0x7084b9,0x400498,0x710000498,203,181,266,0x5088b9,0x500417,0x508a0849c,198,0x50009c]],[[(0x6d040,1,0x102298c61a0068ab54a00d5475167760035f701158a6630065265435c35e40015470105c85c800602600652600701052600602854300754300451ba8c539),(0x550c0,1,0x179300602d0220055d202875d79302202d01652c02802d54302854302d50e54300d54701c00560002852c52c52c6000135a95b9),(0x60c00,1,0x101952c00859b01a7bb59b01950e6b96f16028c960250e62062000255c00559e),(0x78c80,1,0x154302b52c02b52c95554301552c52c01c01558a52c9ab65900e6580045b97db5a9),(0x6c800,1,0x171764701659a50e5bc01255100d01452600952a50f0105a90015a90025b7),(0x68c40,1,0x152c6585268bf6055c857d5cb5510045905440026e4),(0x6c840,1,0x1543016022a567df00952600f55154a00358b00800a547),(64,0x10001000300000005000600020004,0x100553900d02c00784354054a7dc02550f5450050230287df00459b6347db5f702300799a52600854a002ad050f53a0286b700400a5a95320105a90035a95290035a952a5396a05a90035a90105a90105a98ce5a95bb980540a9e7e45480075818c95725bc59e54453a003783)]])

def d470 : DomainData := ((0xaaaa8888aaaa8888,5),(95,0),(95,1),[[152]],[])

def d471 : DomainData := ((0xaaaaa0a0aaaaa0a0,5),(95,0),(95,1),[[224]],[])

def d472 : DomainData := ((0xaaaaaa00aaaaaa00,5),(95,0),(95,1),[[301]],[])

def d473 : DomainData := ((0xaaaaaaaa0000aaaa,5),(95,0),(95,1),[[153]],[])

def d474 : DomainData := ((0xaaaaaaaa00aa00aa,5),(95,0),(95,1),[[302]],[])

def d475 : DomainData := ((0xaaaaaaaa22222222,5),(95,0),(95,1),[[153]],[])

def d476 : DomainData := ((0xaaaaaaaaa0a0a0a0,5),(95,0),(95,1),[[224]],[])

def d477 : DomainData := ((0xaaaaffff00000000,7),(95,10),(95,0x10009),[[377,153,303,229,56,225,156,219,231,223,0x517d79,295,0x50fd2f,0x607d79,0x70fd2f,0x608499],[0x4088e5,0x6000db,0x507d79,0x507d2f,0x5000e7,0x5000db,0x707d2f,0x707d79,0x6000e7,0x617d79,67,0x51092f,0x508499,0x61092f,0x7084e5,0x5100db],[0x6100db,0x7084e7,5,0x6088e1,0x51021092f,0x6088e7,0x7180db,0x60fd79,0x717d79,0x50892f,0x500499,0x60892f,0x51820892f,0x70890849c,0x508579,0x5084e1],[0x70009c]],[[(0x65040,1,0x162255102a58e02202e60e02502251692a8b502502250e00b54859d00c58a59650e00a5ba8225247b559d00a0235165485c369668100a02251679b84c54883000a92a53e),(0x5d0c0,1,0x1534033681aca033681aca0330225160330220215186f850e03302251675650e02a62f6ae),(0x71080,1,0x166c6930056cf7435658b4005029548013003548015a89622006538),(0x74c80,1,0x101d8b402268175658058075650e6ae52152102050e656007603),(0x7d000,1,0x198101884900901850e97c52c01c54801c66c003548006545606),(0x64840,1,0x102460e02273702001c58e85b02099f62201e6ef54481a53e),(0x7c800,1,0x101054800362258a00a0146f077f01252101252100c532895),(0x5d000,1,0x15e501a01850e5e500964700901871801850e56b00752950c),(0x68c40,1,0x152c0098c550e8b5830006733004002895),(64,0x1000100020003000000080005000400070006,0x101daca8b400966c6cf74300460356269e53e8c35658b4a910150036220046975588b46cf74352161c6606035450076030046036b50046038b5029548004603004603a685a200460900a01054800a5456e4544545606)]])

def d478 : DomainData := ((0xbbbb0000bbbb0000,6),(105,0),(95,1),[[152,75,156,185,143]],[])

def d479 : DomainData := ((0xbbbbbbbb00000000,7),(105,0),(95,1),[[56,156,153,310,309,0x610935,372,0x510935,263,0x708535,275,0x408535,0x518d74,0x600974,0x400974,0x700974]],[])

def d480 : DomainData := ((0xc0c0c0c0cccccccc,7),(105,6),(95,0x10005),[[378,34,226,189,276,187,11,1,242,0x50fd14,0x5088bb,294,89,0x4108e2,66,186],[161,188,0x4084bd,120,0x5084bd,179,118,0x7108e2,0x700926,0x5084be,0x51891817a,0x708914,180,0x6084be,0x400022,311],[2,0x7000bb,0x410914,190,0x408914,0x5108bb,0x4080108e2,0x400422,0x7004bb,0x7080108e2,0x4008e2,0x6008bb,0x51817a,0x710914,0x4180008e2,0x4010004e2],[0x6013004e2]],[[(0x74c00,1,0x155b00857500f5400055bc00401e67601d84b00f01da8901260057059c01259001a52600757501457501977e67654001100b5e2),(0x70c00,1,0x100f01250e7e801157500b61901600864c84ba9052c01601454a5670125b7),(0x60c40,1,0x169065500851b52601b5e559c02301557202058b00400c5720190030248c86e5),(0x78c00,1,0x17e80115d277e0180160085d27e86d158e58555901879058e01400873a),(0x7cc00,1,0x19875400075bcac301f99f60488a59000801901a57601795a),(64,0x100020004000300000001,0x155b5595cc02784300e5e000b6085de8d801863900c6e201f00b00857500b59654a00c6e202f02d61801959653254a59601857502201800856900f5968cd02370301c57200f67656798757500401900857296200759f00c57200f00d57584e00f575974596544572)]])

def d481 : DomainData := ((0xc0c0ccccc0c0cccc,6),(111,0),(95,1),[[11,60,312,242,30]],[])

def d482 : DomainData := ((0xc0ccc0ccc0ccc0cc,5),(111,0),(95,1),[[242,186,66,89,120]],[])

def d483 : DomainData := ((0xc0f0c0f0c0f0c0f0,5),(111,0),(95,1),[[242,314,293,65]],[])

def d484 : DomainData := ((0xcccc00cccccc00cc,5),(111,0),(95,1),[[277]],[])

def d485 : DomainData := ((0xccccc0c0ccccc0c0,7),(111,0),(95,1),[[2,294,0x50893e,102,318,189,0x51093e,293,0x71093e,0x6084bd,0x5084bd,311,242,0x51111093e,0x40811093e,0x50100853e],[0x5010084bd,0x510c0853e,0x50853e,0x60853e,0x50130853e,0x5013084bd,0x70830853e,0x7083084bd,0x40053e,0x50130053e,0x70013e]],[])

def d486 : DomainData := ((0xccccffff00000000,7),(111,0),(95,1),[[3,56,313,243,317,316,0x710139,295,318,0x40853d,161,0x500139,0x50853d,0x60853d,381,0x50893d]],[])

def d487 : DomainData := ((0xccff0000ccff0000,5),(111,0),(95,1),[[34]],[])

def d488 : DomainData := ((0xccffccff00000000,7),(111,0),(95,1),[[3,161,67,249,318,312,316,317,0x50853b,315,0x40853d,0x60853d,297,319,252,244],[0x50893d,0x508929,0x400938,0x40853f,0x50853d]],[])

def d489 : DomainData := ((0xdddddddd00000000,7),(111,0),(95,1),[[319,0x510921,321,0x510941,289,0x51093f,372,0x408110941,238]],[])

def d490 : DomainData := ((0xeeeeeeee00000000,8),(111,23),(95,0x10016),[[324,323,318,317,369,229,0x510943,246,0x51093e,156,0x51093d,153,127,3,0x518d71,0x410944],[0x51093f,0x408944,0x6088e5,0x60093d,0x610d71,0x610944,0x410d71,0x610971,0x410971,0x510944,295,0x618118d71,0x5084e5,0x510e10944,0x600d71,0x608944],[0x400d71,0x600971,0x400971,0x40853e,244,0x70853e,0x508944,0x400944,0x608118d71,0x700944,0x40811093d,0x408110943,62,0x40811093e,0x600944,0x608110943],[0x60811093e,0x408118d71,0x510e00944,0x710e00944,0x508544,161,0x708544,0x4011084e5,319,0x710943,0x71093e,0x71093d,305,0x718d71,316,0x510971],[0x710971,0x50853f,0x50013d,0x60013d,0x518318d71,0x710944,0x60853f,5,0x50893e,0x50893d,0x510d71,0x508543,0x509110d71,0x400543,0x700543,0x608543],[0x519600971,0x510d0893e,0x5182088e5,0x51110853e,0x520209110d71,0x510f08544,0x51130853e,0x50047f,0x500944,0x500543,0x709110d71,0x600543,0x70890893d,0x501309110d71,0x508110d71,0x608544],[0x600499,0x608110d71,0x400943,0x400544,0x600943,0x60810893d,0x600544,0x60810893e,0x408110d71,0x50893f,0x40853f,0x60093b,0x60893d,0x508943,315,0x500d71],[0x50853e,0x50853d,0x500499,0x60853e,0x41093e,0x61093e,0x50053b,0x60053b,0x509510971,0x511008543,0x511208543,0x509600971,0x509400971,0x60853d,0x509610971,0x408544],[0x708d00d71,0x509400571,0x50053e,0x70053d,0x40853d,0x70053e,0x509100d71,0x40053e,297,0x500b00944,0x508d00d71,0x708944,0x709100d71,0x500d00d71,0x50013e,0x70013b],[0x700544,0x70013e,0x40013e,0x500571,0x608943,0x518200d71,0x510d0893d,0x508929,0x521518200d71,0x511118200d71,0x519200d71,0x619200d71,0x508e00d71,0x500943,0x50093e,0x50093d],[0x700d71,0x700943,0x70093e,0x70093d,135,0x519210971,0x509110971,0x408543,0x519200971,0x508110971,0x600571,0x400571,0x608110971,0x500971,0x700971,0x508210971],[0x608210971,0x708543,0x509210971,0x619200971,0x508e10971,0x510c10944,0x508c10971,0x701508e10971,0x60853b,0x700571,0x709100971,0x509000971,0x510c08543,0x508f00571,0x408d00571,0x500d00971],[0x700d00971,0x518200971,0x708d00571,0x508c00571,0x618200971,0x509200971,0x501500571,0x508e00971,0x700508e00971,0x701508e00971,0x510000944,0x510000543,0x500f00971,0x501300543,0x50130053e,0x50130053d],[0x70847f,0x701500971,0x500b00543,0x701600971,0x50893b,0x701101500571,0x60047f,0x511000943,0x508d08544,0x608108943,0x401100571,0x601100571,0x601500571,0x520201500571,0x708943,0x701500571],[0x501008543,0x50100853e,0x501801100571,0x501100571,0x701100571,0x501308543,0x50130853e,0x501b01100571,0x70853b,0x508308544,0x500143,0x500544,0x500f0013d,0x500b01100571,0x500b00544,299],[134]],[[(0x58824c00,1,0x102208750b0876ce5595b902201508507250b00602201508350d0065c70720039ed03e50c50b07370608408303908207250b055a1f03e07a50c07a01203800c511),(0x450f8840,1,0x10b70040bb04e02050e0ba04b6ab0b452c0416566310040b76310410b4ac56ce0b40418c307050b02006306367f07001d6ab0b76c204106c07702051661c07507551804c04c06c06c63102003e618),(0x64c78c40,1,0x10c40510ae0bc0500bc04150e5340c60c5073a16055a1f6310410bc88604162962904f07050c),(0x58824c14c80,1,0x150e5250765ba0c90c976607d51605803755a07c6a9),(0x64c14c80,0x10003,0x105750d0da07505750d0c907250d0c90c90db0db07205750c0da02f05a0da61701c58100504b04c0c907c50b07008550e07c03705807050b07006c51603707c06c07080107600050e00107d50b0730548015168f20d776860107d63150e61c07507551804c04c06c06c63107203401c06d511),(0x74c14c80,1,0x10960650650370b906c5a60770b95a60de50e6016010dd03a6010b76c204106c07750b07003400d01c50f),(0x74c54c80,1,0x10510960960500e60960bf8770c00500c56e109650b0c10b90b70bd50d0730960bf50b01f03701f03703504b50c),(0x78c54c80,1,0x10de0510c550b90851605109609605004e09650b09650b0c60c500563101f03701f037035779),(0x64c00,0x10000,0x100307254400854408708006f50d09308707050b07f50b08f69709004806d6e301f03703807d076a160720039ed03e50c90807380108f08e02607604107950d00c00206d50f54458508c00307e07f07250d02c08307250c0065f453b08101802007063107570604100507a50d01d0780080720039ed03e50c87b03e50f07b01c07a079078585077005a166fc54407607050d04160f07a07907807704107c02807a50d04106d07207050f06d00500c783),(0x78840,0x10001,0x10b700403804109707050e6310070736095dd5d459600404102607350d0b65c30707aa07350c87554803e77900454870602655e0500b504152c00a53507304d50c0260b407304b50c50b0800065280b305202655e0070730267e17060510070b20078867e104b03e50c0a803e56600801897253f62901768e03e001513),(0x74400,1,0x16630375ce00b6b102600a03a9725f902703760103850e92f682601ac15810330360355a659002f5aa00a02853f6d66b19ab01f51f85b6625165590205a66936b152167400c8955d20155be8307e2012008984000a9100d005513),(0x78c40,0x10002,0x10240ca5480870cc55e0870040cb50b6e107102407161504e0056a907007d50e58aa1f04907a7be00700204f50f0c802408500702201550e0c802402258a08350d00e0bc98352c03ba5d5c705200788656350b0c705202655e0070730267e170600562207370602803e00165e5d20035b900803804f5c9),(0x54c80,0x10007000600050004,0x10960070967dd5900050e780a00409100407150b01f0ea51663100204b7096b40dd0050b95160410bf80103a68207101f0e550b0e450b03700501c0e050c04f00270907350e07603553106d00d709037063063615a1607680106306367f61c63107061550e0388200340948255bb037536),(0x74c80,1,0x10960386bb0e75850b1025a2307603807304ea160de0520510070730267e17060760520760735480070500e607604e6290705720380dd0040b10045850736ab096065097048a220c90c90d7a1507d05479403807007d50e07d52c63109707050e6310470487090080c907587750d07a0497be04906d00504851100100206e50f),(0x74c40,1,0x100e0b06f30b00b056350b7065780960500870500800ad5dd0875960710bc88656350b0766300c30510ae07301b00804603e97e0500c20c207307662959605109609605005256350b02607650b0c10b90b70bd50d03856380107650b0bd07663100507d66d63106e04b50c0bc98356350b70653900803804b007784),(0x64800,1,0x104d82002f0675aa06404b82006104855c00300e00305750d05788b0530536ce5b902204d51605950b05750b05750e055a1f6b105150d01204704f04951104f04d50b04b51658572750b04b50b04704b04950f04904a53a047513)],[(0x74840,1,0x100a600a1e67600407050d0af55b05007662962900707097e0500ac0ac0730766295960a803e6180285960ab07a0790410500aa02800704f07050f0500a907a04b070a230a803e56652162900801c00303f071001007a37),(0x74c00,1,0x107200c0710050966b152107006e0346af00c5f40240056b103905597201278150e62952100804650d0786b107897107455c06d000674511),(0x68c00,1,0x102100c071615a1607680103707003706e09450c00c09e02007063107900301806009403e50f09d07a07909703e01906007151161550e03882005188b04888b003094000783),(0x7c400,1,0x1040601601038049601601ac158150b03c01800861904800353f00e04701d04604501d0410050417c154403c00d9c8005513),(0x7d080,1,0x109600a08700a0806296290ea50d0070f050d05e0435210080845770250e70e70040f050b02501d6290595727e15aa),(0x75040,1,0x105e0cf0cf0960050ad00500a0516296290599760960aa05e0cf55905950d0c907c50b07008550b05958100e629590),(64,0x10014000d000c0015000b000e00090010001200110008000f0013000a,0x15f262a00b58b00700c58359e5c25ae0b000400e54458502108850c08808c08c0d60d107250d02100900b50f0065440080d400c0d158a00a0d10055665aa5a300968ea8a62956664a6140a700d56600c88b61b01764b00052a93604d59002f5aa04b06e50e0556b10475a906e98306d5445f904b67488b5ad004539511)]])

def d491 : DomainData := ((0xf000f0f0f000f0f0,6),(134,0),(95,1),[[325,53,147,35,209,165,0x708893]],[])

def d492 : DomainData := ((0xf030f030f030f030,5),(134,0),(95,1),[[35,53]],[])

def d493 : DomainData := ((0xf0c0f0c0f0c0f0c0,5),(134,0),(95,1),[[293,35,279,66]],[])

def d494 : DomainData := ((0xf0f00000f0f0f0f0,6),(134,0),(95,1),[[4,35,152,270]],[])

def d495 : DomainData := ((0xf0f0f0f00000f0f0,7),(134,0),(95,1),[[4,53,166,153,328,209,314,0x508548,325,382,313,281,0x708919]],[])

def d496 : DomainData := ((0xf0f0f0f030303030,7),(134,0),(95,1),[[4,53,166,153,379,314,328,313,0x508548,0x40097b,325,282,0x70891a]],[])

def d497 : DomainData := ((0xf0f0f0f050505050,7),(134,0),(95,1),[[5,235,166,63,161,328,271,313,365,0x40050f,4,325,105]],[])

def d498 : DomainData := ((0xf0f0ffff00000000,8),(134,23),(95,0x10016),[[304,283,331,330,329,323,309,384,0x71811b,159,0x508530,0x508980,219,0x708980,0x608980,0x608530],[0x718138,0x408980,0x607d30,0x407d30,67,4,56,0x400580,0x600580,0x400949,223,0x400930,0x400943,225,0x400935,229],[231,303,153,0x518580,0x51011b,0x718580,0x618580,0x71011b,95,0x418580,0x718a1011b,0x51094a,0x610930,0x518318138,0x51831811b,0x510930],[0x508930,0x508580,0x50011b,0x6100db,0x508b1811b,0x510e00580,0x708580,0x70011b,0x5100db,0x708b1811b,0x51094b,0x708a1011b,0x710d1831811b,0x41011b,0x51091b,0x61011b],[0x71091b,0x508499,0x51092f,0x40854a,0x70854a,313,0x510935,0x519000930,0x519000949,0x600945,0x519000935,0x519000943,0x40009f,0x50894a,0x40854b,0x60854b],[0x608580,0x50931811b,0x508935,0x60009f,166,312,0x510138,0x70891011b,0x619000930,0x710c00580,0x61900094a,0x600930,0x60901094a,0x41094a,0x61094a,327],[0x610138,0x408530,0x708530,326,0x400938,0x600938,0x700580,0x700138,328,0x510c00580,0x7084e7,0x508b0011b,314,0x7180db,0x40051b,0x70051b],[129,0x618b0011b,0x710930,0x51900094b,0x708930,0x500499,0x608930,0x50091b,0x511000930,0x511000943,0x611000930,0x51100094a,0x51100094b,0x50894b,0x60854a,0x40011b],[321,0x500541,0x50051b,0x60051b,0x600541,0x608535,0x510949,0x510943,0x70091091b,5,0x40094b,0x619000949,0x700519000943,0x61091b,0x610949,0x610943],[0x610935,0x510210930,0x50821091b,0x510210949,0x510210935,0x700d0821091b,0x518219000930,0x518219000949,0x518219000935,0x70091b,0x70894b,0x50921091b,0x619000943,0x619000935,0x71094a,0x710949],[0x710943,0x710935,0x500b1091b,325,0x508949,0x508943,0x70090091b,0x511000935,0x511000949,0x40094a,0x4088e5,0x6000db,0x60091b,0x41091b,0x400535,0x700535],[0x60894b,0x608935,0x608949,0x608943,0x51820894b,0x518208949,0x518208930,0x520211000949,0x520211000930,0x51900094a,0x611000935,0x611000943,0x611000949,0x708949,0x708943,0x708935],[0x500b0091b,0x50854a,0x400543,0x700543,0x51800094b,0x510000930,0x51000094b,0x510000949,0x7084e1,0x500e000db,0x500481,0x510000948,0x710000930,0x71000094b,0x5000db,0x500e088e5],[0x408543,0x50100051b,0x60094a,0x700949,0x700930,0x700943,0x700935,0x70094b,0x70094a,0x500580,0x408549,0x408535,0x50080051b,0x60011b,0x501008549,0x501008530],[0x501008543,0x501008535,0x510c08549,0x510c08530,0x508549,0x508543,0x508535,0x608549,0x608543,0x500a0051b,0x708549,0x708543,0x708535]],[[(0x4d034800,1,0x10578d05bd03b6c203b0578ca06406105f50d00d05f50d06206205906106061903b58877805e03e01e05750d5f405d50b05d50b01f02105a05a70400605a8c70515f455e5f451605a88861205a88803d612056057002022511),(0x6d034800,1,0x16c203b01900d58803b58803b58800605a8c70515f455e5f451657d05450c056513),(0x74c5cc00,1,0x18f208000c5a753508058807807d07f50e07f58806703807550c00c055052781),(0x41474c40,1,0x10ac07f57501d07a7aa06c50b59006707f50e04f7aa50b06406d50caa851807800c09950c75661c6feaaa0ae0ad00f0ae50e01d07558b),(0x74800,0x100010000,0x159162205801998806505a62200f05800f0580655485fa98805805a5485fa06867606805e04201e5120676760670276ae57d0278c76dd00f54805104f67606777e05a05200f82259000602701a88803d76850d61200f027abf05b50e03a50d03a50d5bb02705905902d59c01e01a73059e02705905902d59c01e01a73059e022054510513),(0x51040,1,0x107a0049e450b03501a9e450b0a900c06450f07050e9e404f5fb03504f50b01a9e484d0a906450f0cf09000f0420d250e01e067090575022016064a2406705d0d10cf0d250e05d0d150b0677560195e004f0ce0cc50b0cd0cc0a950b0c87aa0cb0cb5e00156020670676feaaa0ae0ad00f0ae50e08e52608e52601d88d9e400f01a5de01a5de790780),(0x7cc00,1,0x101603a00d06406103b0030590628d05bd05f50d03a01206500a5bd05801600401604f06350f00406206200f06100f06000a52305e58805e06800f77801606503750f01e05d00f58801e06705d5750160647800068f208000c5a753508058807807d07f50e07f58806703807550c00c0550527810065590160847686b1004042521022067a24022037016006a3b),(0x7c400,1,0x10568cd0565678cd01f01c6d201b04c01e50f6358fd05200962300563554403a60279303200367604e04d04c04304b01a04c88b04903304855172501d03260f796a240320030095de0095de5440160346ee03403182667800c56953c0037b50320035c60335805e060f88d0136767de0025de0168d550f),(0x5cc00,0x10002,0x101603a06103b0030590628d05bd05505f50c03a06206206106003e06206305980105500a50f06803e58803b05f03e58806801e88e06705d03b01e58805d03b01e58806703a6ae00653b8f281604602f04450b05b0380418e454460b02e65702f5bd06a03a01501607476854407450b06a0225de00906e03800a573055826022002878000513),(0x7c800,1,0x15426c254205801906506650b0190580686b906804005e01e02750d0676b906702a6ae57d02a00902d55e03455e906aaa03606750b52100f03601366a81f00602a05b59b60f61202a00305b59b60f03a50d00f06a06a022002027000ad905905902d59c01e01a73059e022063926513),(0x74c40,0x10003,0x100456b0550a80060330a708057500c03406c50e06e0006230b254a0b104e58b0585dd07a6e103455105506d50c0af07b0ab00407faaa07a65809c5cc03407701f60905200400f77a00f69600f07504c50c00f0095de0330a70a600c6e407758b),(0x74840,1,0x100454403208900504a04b09002204308908902603e60208dac70040416c308e52601d0416026d301a04150d54460b02e65788d08b5dc60f08808982603e602),(0x78840,1,0x106159007006100f57505d5758cd0705755e009309309e09e06105157509d08059000557d88d0940980980960095bd88d88d),(0x74c00,1,0x156b58407100c06c50ca8d00c063043a8a03506406684803606c50d06f07001503506501203602304352300906e03800a573055826032000826),(0x54c00,1,0x100900303506484803606c50d06f01503503501606f04360201603250c02501f01c03501b60255900906e03800a573055826032000826),(0x78c80,1,0x10120ea01705801600403a88e0ec0590628d05bd01605450c0120ec5d30ec05906259a5b2054602006083826)],[(0x70c80,1,0x10640dd0e60545950088cd0e20d40d40e104805558ba8d77703550e5510df043055054a8a06e549),(0x59040,1,0x100407205e03506884d06550c8cd07007103501b00f06884d0d206550f067ac901e00408a0a9623536),(0x71040,1,0x154a0ac00f06501e92270454a0ac00f0d301f07a84d0d150d7375855d9003790780),(0x7cc40,1,0x15850040770c00580c654a0c507e58b00354a0030550c16230060770c00c005504500c511099055623),(0x7d000,1,0x100408352606250d08488e0859760870046825fa01508300604877c0225de),(0x5c400,1,0x100963501701663501500e00f01071450f00b79800e5c358b5d9894),(64,0x1000f00100011001200050013000a000c000b001400060008000d000e0009000400070015,0x10096340030650ed00f00600f584aa377777700a52605506250c06f52378f00300d0e705800406500468205400c00aa8a0826026ed71901c97001e50f0070030240210088260016028bb59a6ee0710bc0430410bb0ba70300c5de88d5ae0060750a255b0045590a40a30750a20660a20a36230406025a35a200556283c5d175101658e88d0045d959a52658350c)]])

def d499 : DomainData := ((0xf0fff0ff00000000,7),(157,0),(95,1),[[389]],[])

def d500 : DomainData := ((0xf3f30000f3f30000,6),(157,0),(95,1),[[4,75,152,0x708498,31]],[])

def d501 : DomainData := ((0xf3f3f3f300000000,8),(157,19),(95,0x10012),[[331,304,330,329,328,323,321,309,231,0x510930,0x51094a,273,249,56,0x510949,0x510948],[129,4,0x510943,0x510941,0x510935,0x51094b,0x710930,0x508499,0x51092f,0x610930,0x40854a,0x608911,0x70854a,0x600948,0x608d7c,0x40094b],[0x519000949,0x519000948,0x400911,121,0x519000930,0x519000943,0x519000941,0x409110930,380,5,0x608110930,0x608110941,0x600911,0x518d7c,0x61094a,275],[162,0x610949,0x610948,0x610943,0x610941,0x610935,0x50894b,0x6088e7,0x510210930,0x510210949,0x510210948,0x510210935,0x71094a,0x710949,0x710948,0x710943],[0x710941,0x710935,153,0x508911,0x608530,0x408530,0x508d7c,314,0x708530,0x407d30,0x607d30,0x4088e7,0x508530,0x711108d7c,0x51170897c,303],[0x600930,0x600941,0x7084e7,0x400930,0x400949,0x400935,0x400943,113,313,0x508930,0x519920208d7c,0x520208d7c,0x50894a,0x708930,0x500499,0x50892f],[0x40854b,0x60854b,0x608930,0x508935,0x508941,0x511608d7c,166,161,0x510c08530,0x41094a,0x600541,325,0x500541,0x608535,327,0x600879],[0x508949,263,0x508948,0x508943,0x511000949,0x511000948,0x511000930,0x40094a,0x511000943,0x511000941,0x51100094b,0x410930,0x400535,0x700535,0x608108948,0x608108930],[0x60894b,0x608935,0x608949,0x608948,0x608943,0x608941,0x7088e7,0x518208930,0x518208943,0x518208941,0x518208935,0x51820894b,0x518208949,0x518208948,160,0x708949],[0x708948,0x708943,0x708941,0x708935,0x50854a,0x510c0854a,0x60854a,0x708d7c,0x40897c,0x400948,0x400941,0x408543,0x500930,0x500949,0x500948,0x500943],[0x500941,0x500935,0x600949,0x600943,0x600935,0x51820094b,0x518200948,0x408541,0x708541,0x51820094a,0x60094a,0x700930,0x700949,0x700948,0x700943,0x700935],[0x700941,0x50897c,0x60897c,0x50017c,0x408549,0x408548,0x408535,0x501008530,0x501008549,0x501008548,0x501008543,0x501008541,0x501008535,0x408545,0x410139,0x718511],[0x601008530,0x601008543,0x601008541,0x70897c,0x700510c08541,0x510c08549,0x510c08548,0x700510c08548,0x508549,0x508548,0x508543,0x508541,0x508535,0x608548,0x608549,0x608543],[0x608541,0x710e08548,0x500710e08548,0x708549,0x708548,0x708543,0x708535,0x500543,0x500535,0x70017c,0x40017c,0x500148,0x507d30]],[[(0x74428800,1,0x10338bf01f01e00b01d01458c02000cac95e003370404e01e05e5420200046008bf01f01d03305e0186040175cc05c05b00b04e05d75405c05b05d50e8d8604),(0x58868800,1,0x100904f66004804f05b82004b60d9017b800782004b00998506650d04b06960d0215445e002000c62b015733007066824),(0x64430c40,1,0x10c091e02105b01b7b85160ba07279400d7b8),(0x68800,0x100010000,0x15c30040525be00907006f06406e77c0075b800975200455f00b01e5f600505b04c7b804c06f50b04c06f07006f02198570403106e01b06650c65400406d52606d63504c50d04b5ef06c04c73302104c50b06950e06773304d00902104776e0027b851d00a5cc0390045ec06304e0687780545480637e65ab01b56a5be00304201000d5216180426ed513),(0x70c40,0x10002,0x104d56b5947f800904c50b04809850d00f0b504e04e77c04e04509850c0480b850b048a140b704756671406650d04e06658b50b06b50b06b00e04e04e77c07400b7b804e00b53155f00855f04807404d55f6ef00904800b62304756687255963502306650c01d03201d5ce02c68f02f06765f0ba0bc50b0ba50b0bb0ba0bc0720bb03073300b05889600200d06750f),(0x74c00,1,0x15be5c300b00f06400f06302160400b5b854803962004905256a05c07300402603967366a00b58b08055b07f00b06050c5759e406791e04902177804e58205400a00b5bf06350b66a06304903988e054aa606377802106498306362000f06304e9ca88e00b01303307807d50b04e03350e07605c02205e6ee011566),(0x78800,1,0x15cc00b03201c69198505b66c5a688800703360d5e056797a00a5cc0390045ec06304e0687780545480637e65ab01b56a7dc03300400b01d00b04e04e05e54201d01205e8d56230175cc05c05b00b04e05d75405c05b05d50e00c56a78c),(0x78840,1,0x10090425b78be5758c00b25310b500404f66052604f77c50e04b02b50e04a7b80070b50b504f82000904b59406900f00500b04c02804750f82104b06902b62000e02b00402b00c06650c00c5bf5e08c4000066a31),(0x74400,1,0x100c5e157050d78c00c02c00f5e002000c62b01573301158100c01102000400c5265e000f0137f1776604024022011017581ac500cac95e002000460001878c001011825),(0x7cc40,1,0x100904b67300900498204d56b04c00f00b69702b00e77c56b04850d54550c0d975277c56b5260690c3048adf00904b59404f00b01c02804850f0d700f0d600b03255904800b06750f),(0x74c40,1,0x101300465404c50d65404c50d06d04f04f50b52602b00b03100b06c00b04c50c04f05a5a500f04f7aa50b0b504f5755ce06d00e81600e0710b104c50c0cc00f0cb00904800b62304c581),(0x78c40,1,0x190750d90750d04771403a0b250d0d00740d171406650d03a06658b00a00704c06f02b07007080250b03163506650c50e04707406658100f04d56b04c00f01a56668e044566),(0x74840,1,0x15d902b64b04d0090476350027b80b602600454550f0070b500e0665580b15110b500f06661800f52669d7b862004d0667b800c0668248c400000c066001513),(0x64800,1,0x100a0565be04505905905701005354900a0465815be8c260475254a00d04d50c00d88b04a04d56b04c04a01a5815440105f250f),(0x79000,1,0x10a60260a50530ab7286910a60ad00b0aa05454005150d5d902600e0aa00e0ac50b0190040a800c5b704500d5b7),(0x71000,1,0x109d03309c09d07a00b04b03205369109d07a00b09e05900a0330045ec54088f58584700401300d04250c)],[(0x7cc80,1,0x10425b706f50b02b06a04c06f02e00b06650f04700e06a0b577c00b06c02304c62300500b02300763a),(0x7cc00,1,0x100806009209509504e09900e04e66c03206d00403a00e04e09550d09402f623011002825),(64,0x100100009000b000a00040007000c000e000f0011000500060003000d0008,0x100a56b00a02b00a5be00903200b04897e5ce0080425b70425b760867500e84356e00152d0077e202b5be0040260046040066727d600400d77997300d04250c55800d7b754553a95a54495a95a95a5320056b45be04505905905700b05a0535235440455be78c6ed82551d01904000600b00001100b50f03300f03203100b62000355995a00b02f01160952950d)]])

def d502 : DomainData := ((0xf5f5f5f500000000,7),(176,0),(95,1),[[4,3,328,366,232,315,325,303]],[])

def d503 : DomainData := ((0xfcfcfcfc00000000,8),(176,9),(95,0x10008),[[334,328,385,318,286,329,304,309,164,325,57,244,0x518d81,4,5,3],[303,127,0x508981,0x608981,153,96,0x50047f,0x519608981,129,0x508499,0x51092f,0x61092f,0x511208981,0x508530,0x608530,166],[319,312,0x510138,327,161,314,0x508929,0x508548,0x500499,0x50892f,0x500481,0x60892f,0x717d2f,0x510d81,0x508581,316],[0x510d10981,0x510e08981,0x50853e,297,0x508549,317,0x501608981,323]],[[(0x54424800,1,0x101457b00d60f00d59101366b59101b5ee01b01363583659150e6815695ceaba02502701063000d63055050e5706ad5695ce02201f68f511),(0x64800,0x10000,0x16f266b01b5ee01300d02e00d56e00b5707e656902295f0145816f201457b01657b0030175165ef5a502959c00baa302901f57b00d02101f50f55050e570019aa359c01302660f02400b02300a01602751198f5425e559177b95f00a00d609021001825),(0x74400,1,0x159101361900701201401c5fa00900e59a00d01159150d00d56900e02295f7e558101402101f00d5678d901f00d56701359150d01b84e56969f5be01a58f00f00d77b01385795f7e601b7e501364795f5cb00000a00e00f511),(0x74840,1,0x16350147e450f00e00d03260f7170260320285fa5425760146aa69251402503301400a01101f51150b0145607540326c300e00d0140320136305505635d354d52e50c7fe59598f56959150d7e558101f00d014032001513),(0x78840,1,0x101b6f20277765b400d5820226f202f7b60135dc02660f0266d671656079a86602300a99968f02684e02756002f59500c5a584e51600e95f00801402fa31),(0x78c40,1,0x103669254259c01402767800d0240346ad02157601f0236e279a86602300a50f0360145426416c300c57601401f03650d5b400c79500a50f00801400301fa38),(0x74c40,1,0x156360401859501400e03263001768f8d384e58200d0286307170265769bb0285fa55079702852251201f01102750f02356a6d301201d709),(0x74800,1,0x10075ee03100d5769c000d57b57600d57b00c7e55815915915ee5ec03250e5dc5695ce01f581030003021581),(64,0x10005000600040003000700010002,0x100a0146aa6920146aa0048d456900b0147e402551179a71b0275fa7170265769bb0285fa02779a01359102400851002402e00a98b51179a00a51079a6415100377e450f01b01700679a00a5f779aa9f51000157b009a6b01058f5595d100300e02000f0097da93e004511)]])

def d504 : DomainData := ((0xff00ffff00000000,7),(185,14),(95,0x1000d),[[386,325,219,273,56,231,229,225,310,166,0x510982,227,305,223,333,0x610982],[0x5100db,165,0x708545,0x500545,0x7180db,326,0x608982,0x718511,0x4088e1,322,0x6000db,0x708982,0x608911,0x510e10982,0x508582,0x600982],[0x518000982,0x500982,154,0x600545,0x5084e1,0x5084e5,0x60849a,0x6100db,232,0x400945,0x600945,0x400982,0x409200982,0x7084e5,0x7084e7,0x609000982],[0x6004a5,0x710982,0x7084e1,0x707ce1,0x5000db,0x400911]],[[(0x59040,1,0x103156592b02d03051600f52c03350e02d58000883058002200c5f602203200901d70168102202e68173153e),(0x68840,1,0x1004656a400097375ba02952602851b6cf51b0265e45f901f53f7eaac0618),(0x74800,1,0x100f01000e57501356967800c5ba5446ce52154a5788a1002577),(0x51040,1,0x156558092b00902c03051b00573858000883058002e00c5f602f5a801000c538),(0x5cc80,1,0x177701351882255100660a50e0315655658228bf56900c02d618),(0x78840,1,0x153f52600853f00f92a0086cf51b5265856cf73802950d77e02b00f529538),(0x79040,1,0x100957502250e58066d0080096ce5165420345c700f8cc68e02a572),(0x71040,1,0x102c50e03084b58000851653059600403058093d00b661007623),(0x7cc00,1,0x101c00952ca8e60d52c01f00465665552c01d58a003566),(0x790c0,1,0x18be60d52152c5215ef00969a54463100601950c),(0x7d080,1,0x16cf00400f0220035c70055400227b600455155184c5d5590),(0x7cc80,1,0x1009516569030009030010540009004a8b620019538),(0x71000,1,0x150b56b5c352600f02358c00f6ad75658c00c577),(64,0x10009000a000b0004000600000007000300050001000c00080002,0x15c20095ae95500f57502e03051b5260195f250f5a300951d54756283c0090145586e300969e51867451601059050e5a500602257700b52c5d25bf5bf60e00f5ce5d150b00901b54001901758c00457750e5d200f0045d258a0065b4562573583606)]])

def d505 : DomainData := ((0xff0fff0f00000000,5),(199,0),(95,1),[[166,316]],[])

def d506 : DomainData := ((0xff330000ff330000,5),(199,0),(95,1),[[274,33,287,335,267]],[])

def d507 : DomainData := ((0xff33ff3300000000,6),(199,0),(95,1),[[56,166,275,67,263,335]],[])

def d508 : DomainData := ((0xff55ff5500000000,7),(199,0),(95,1),[[3,328,155,0x409110948,0x710948,0x408110948,286,0x510948,0x400948,317,238,0x700548,0x510921,289]],[])

def d509 : DomainData := ((0xffff000033330000,7),(199,4),(95,0x10003),[[290,288,332,164,306,334,307,0x410920,234,0x710920,0x71854c,0x410922,0x510922,0x40894e,0x70894e,0x610310920],[0x610933,0x610932,4,0x61094e,0x40fd32,0x610922,0x719008520,75,0x708b10920,0x50854e,0x508533,0x508b10920,0x508920,0x608920,0x511008520,0x511208520],[0x610d08920,0x600d08920,0x50894e,0x508933,0x708908920,0x40854c,0x60894e,0x608933,0x518208933,274,0x700920,335,253,0x408922,0x608922,0x608932],[0x600f00920,0x708522,0x709300520,0x508932,0x508f00920,0x50894c,0x500f09100520,0x508522,0x500b00920,0x70894c,0x709300120,0x508b00920,0x608522,0x408520,0x508520,0x608520],[0x701208520,0x510e10922,0x510c0894e,0x510e10933,0x508a08520,0x508922,0x700520,0x500520,0x600520,0x701100520,0x700120,0x400520,0x60854c,0x501200520,0x500120,0x50854c],[0x508532,0x701100120,0x600120]],[[(0x6cc00,1,0x100903e01d03e01d03c03877b6935a803801997e0310375c702566a5a803703603556703302a03364303459402954762171702d01100b02e5a500202a5c9),(0x64800,1,0x100963402a75e59402800973801f534005025ab651b005731ab179800d5b9ab10177985b90035a9),(0x6c400,1,0x16ef01e01d01b56755b01a01700c01960471700c620ab179800d5b900800200389a),(64,0x1000000010002,0x156b01d05401d05405302ca9200b02f05277b01904e01750f69305401d01968301701954e97b9bb02800404d00b59456eadd05064359400854700304889602697504d50b65600502504904c5c703802504c03600a567033047896006044612ab1aab5a50140130435faab179800d5b902c5a95ad0025f9511)]])

def d510 : DomainData := ((0xffff00ff00000000,7),(203,0),(95,1),[[5,3,249,165,332,4,335,306,334,0x608932,386,290,307,254,163,0x508933],[0x608933,0x518208933]],[])

def d511 : DomainData := ((0xffff333300000000,8),(203,31),(95,0x1001e),[[324,385,381,289,332,290,306,334,307,291,273,0x510921,56,0x518d81,4,0x521610981],[91,164,156,3,160,5,0x718511,0x508911,0x608911,100,254,0x51097d,0x519118d81,0x521618118d81,0x50849c,0x4008fe],[0x4004a4,0x400911,0x71854c,0x61097d,0x520121610981,0x60849c,0x600933,275,335,0x600923,126,0x408911,0x518118d81,0x618118d81,0x611000911,0x611200911],[0x408118d81,0x600911,0x608118d81,97,77,0x508913,0x50009c,0x510d81,0x51017d,0x519110d81,0x4000a4,0x408108911,0x519610981,0x500519610981,0x501519610981,0x501110d81],[0x507c7e,0x408108913,0x508581,0x608932,0x70fc7e,0x508a0849c,0x70009c,0x400913,0x508933,0x40fc7e,0x608933,0x518208933,0x607c7e,0x700911,0x700d81,0x500b00911],[0x610981,263,0x510981,0x501510981,0x501919210981,0x701101510981,0x608913,0x519210981,0x60894c,0x40894c,0x510d10981,0x521401108581,0x501610981,167,141,0x520101610981],[0x619208981,146,0x510e10981,0x508981,0x701508981,0x700d08981,0x608981,0x501608981,0x620101608981,0x518208981,0x401108581,0x701108581]],[[(0x78824400,1,0x15e401801652001562001158a00e5e00175c77555545e08235d20115420258565d200b58a01158a00e59101075350f),(0x7cc24400,1,0x101159a98b5fa98d02459d58a58a57901b01101b59c604964),(0x74824400,1,0x18ca0145a60126650105de01e00f65666c75559050e0155b7),(0x70c24400,1,0x16f301502c57901b01402b5640116d459d02b59c71750d02a964),(0x68864400,1,0x100e6aa66b66b5b459057601801d55700e02d00ca32),(0x70824400,1,0x1011a1a5420135918565e585801c55700f5de),(0x410a4800,1,0x103d8cf04450b0158f576859f00f04304356403e58a00f58a04355700f6d15905a701166350e03e57503d5ea03d5a755703d5ea03d03e58a03e58a557557),(0x64421000,1,0x164101159a01401360e75350e0186d4a1302457603904851666a5570246045697eb55769685604850b04850b0435760185b401d55702404660401359a50d97300b013511),(0x6cc21000,1,0x100b66459402159f01802d85901159f00904d04756904604e50e04c02104450c6a404b01504950b04a0115b76967eb02d02401402d04a66001102a50f),(0x54ca1000,1,0x1ab2039016024a1366a0246f301660b02477f01160b50b024a130475de557),(0x64c34840,1,0x175501e50d01e01159b05950b05601866a52566c7555900570115e00155b7),(0x64438840,1,0x177806054201702605f0625e00125640610615e066301850e6a455760459101801160101a5315425e0),(0x79078840,1,0x15d206451601856454283677f037659),(0x68438840,1,0x101d7eb01476699c59c015766579abc01160100d557),(0x71078840,1,0x106499577f01801101654206300d0115c7),(0x550f8840,1,0x10186c254203900d579591717557)],[(0x750b8840,1,0x185602d01559160101d04b0167a850e),(0x64800,0x10006,0x163555700f01502d00955760865e00503b01100f5577e459000f55700a83b00f01503e04376850d6d101a03e02d58a57996400f01503e04376850d66301a5a760496400700904283b01175358b58a55755701703f03f0415e08d85b40406d15315578b85b403d5ea03d5576d950b00e5315570108cb50f0150378cb511),(0x78840,0x1000f0010000c000e000d000b,0x10530538566c25420145910145d353a68f60101756404e54268f04d01603754255753201654200d8df55702558a01159a50d00b7017eb5575438ca01756401452950e68f01d6f192f52a0149200180570115e05576056935e08d801d01801160155751d00301800d60865e66301d59b05c0156238cba24),(0x64400,0x1000400010003000000020005,0x168e0150140036d17326645b45575b90138b800a00e57b0358c756600f69f5de02d00b5de03364b75358b5ccabd5cf8647536e20247e25e0559030aa955703100f5e079901500e62353a01500902f83b83b01d8b800f00ca2469f75350f5329645299640075ad84800b00c511),(0x61000,0x1000900080007,0x16418cf03602d01502401d8900188590148b80215d552a04d04601102d04e02457504650d9a104602b5755790215d501504b02d57504650d01102404b57599103350c01303350c6d402499c7555e07550116a45e000e5de00751d64101800f04798b57501104977e01500f57504950b01455755b01100e6090037de00e511),(0x74840,0x1000a,0x199c01456900d01e66c0149dd85605d01d00d05e75401157bab259103959b05d83600d05e75455792001866c55750e69654255705368f05c56968f05b01d65592001866c55750e6965425e0a2300100905683b0110130570115e001d01558b00c03300ea32),(0x78c40,1,0x104d01466401c57501c59006904601157b65959150e5d200d81f5790156d16a401504eaa751803699c04e5916f154206958b04d68f01c57506a03754204d01603754268f03754201506b00c5a999062301358b),(0x74c40,1,0x100801500904b0156d000f60001501358b66401d06500e62301106603698657901504b01500f01c01454201562b01366c06798660185a04b8ca6010367a801454203301362301358b),(0x70840,1,0x102d015591601aab55a00d5b47a854255785668f6010367a868f55a68f017557007a9e59f02159f00a59f05059f),(0x68400,1,0x100a00e9266647eb0146b999c0187555e585801c55755700701500f01359f66385957959c0156b957900402793264161500f00701159f01002701100000e511),(0x70c40,1,0x101403601459077f01677f5d200d81f81f011576014518036ab454201471860496400d674579),(0x54c80,1,0x100d55701800d5e060b5fa06e01403900d57902a83b06d83660b8365b403959b02a83b01105402a0150146238b80428cb50f),(0x6d000,1,0x100b00f01857905167657983b6ef0110145fd0146e101559f0145fd0146e16e101559f01100084c013511),(0x7cc40,1,0x183600a5d501170101501603957601603957601156400d57900a5d500d7dc579),(64,0x1001b001d00160017001a001200150018001c0014001100190013,0x100a5de00a5d500b98601401258b5b45b900aaa450f00900b8cb57359f00c01500b7eb01406e00e00a03350f06d6648365b402a83b01605402a01501462304200e6235c200968f0036cf5de0035de7d600761453a00f00d00e5d557400600b04503b0078cb50f52a00a03601600a5a90100120048c951151d00a8b87eb5915570360068c000c526618529511)]])

def d512 : DomainData := ((0xffff555500000000,7),(234,0),(95,1),[[5,127,113,332,164,250,283,129,0x508933,0x70110051b,306,286,307,254,0x608932,0x608933],[0x518208933]],[])

def d513 : DomainData := ((0xffffcccc00000000,7),(234,0),(95,1),[[4,318,330,324,156]],[])

def d514 : DomainData := ((0xfffff0f000000000,8),(234,7),(95,0x10006),[[324,385,318,328,329,290,306,307,291,321,309,156,252,325,97,4],[0x518d81,164,332,3,303,0x508981,0x608981,153,129,334,96,166,0x508481,100,314,5],[0x510d18d81,0x508499,0x51092f,254,0x519121610981,0x61092f,161,0x608932,0x50009c,0x50893e,0x717d2f,313,0x508581,0x510e10981,0x508548,327],[0x60853e,335,0x508549,0x508933,0x700d08981,0x608933,0x518208933,0x710139]],[[(0x74400,1,0x101c0200290205c702058b02161c8516ac61c01459401202357958556b02a01e5798cd64702201e6196ac02199c58f02aac3579575017ac361900f51b0210295b401251b01200f5b4ac36ad0225d56f002301c02201701e0120225e401e6b85540125b46ad01d01173a69f8d2511),(0x78840,1,0x17ec01751903000c5b86d256501a03102e52402160d01a02b51501e50d00502101e60d01402e03000f73301757560d7ec6f403470401757502165662b00f65502602e68401e0236835a50125e401b58b6ac00f02101401e01d58f01b00f01703093e),(0x54c80,1,0x16d29966aa01a62b62b59c0170050207a352401a59c7ec6925b46ac02b01001d73362b62b01b59b61c66bac650e7a368401b59b01ead468401a8d953000f51502e02c58f),(0x74c40,1,0x101a67659c01a017aa96ac0050360145827ec62baa975a01d81b62b02003100f63000562b01661c66b01e02052402e68400faa9017aa96ac011ab602001773203401d5d501803201d932),(0x78c40,1,0x103800f01703a01368402a59c032020aee5907ec6f40347047ec03969203a6ac75501b50f01003402000d5d501700201b013511),(0x74c80,1,0x164c02901b00f011aab01e50f7ec0206f503458262b60a00f5636ac02901b02000b02b54102f854018783),(64,0x1000500020004000300010000,0x100d6410176aa0046b55d9a6801b62b01b00f71702601058262b02003100f63000f01700f70401e0236830108cf01701b79251301368364b0136aa00466b00a02f01c01b66b01d69101503000f5b400f5e401d58f01502e75573a01766b02081eabf029003aa851102057900a64b0068cc01d93201e85654400b01300d65f7dc6af)]])

def d515 : DomainData := ((0xffffff0000000000,7),(241,0),(95,1),[[4,324,331,156,164,275,354]],[])

def d516 : DomainData := ((0xff0fffaf00000000,6),(241,0),(95,1),[[166,154,316,167]],[])

def d517 : DomainData := ((0xff2fff2f00000000,6),(241,0),(95,1),[[166,316,310,0x508df9]],[])

def d518 : DomainData := ((0x8ccc8ccc8ccc8ccc,6),(241,0),(95,1),[[138,297,179,294,0x400889,370,0x518320000d72,0x700926,0x700d72,0x50892b,0x500972,180,296,0x510318d72,0x418d72,0x518321600972],[0x5088b4,0x600818,0x609318d72,0x400d72,0x600972,0x700972]],[])

def d519 : DomainData := ((0xb0f0b0f0b0f0b0f0,7),(241,0),(95,1),[[152,53,304,26,137,0x708498,371,308,0x619000930,0x600930,224,309,0x700895,149,257,136],[0x7088e0,0x610930,0x71088f,0x708530,0x700889,0x508530,143,240,0x408535]],[])

def d520 : DomainData := ((0xffafffaf00000000,7),(241,0),(95,1),[[5,166,316,329,0x510949,322,307,0x508933,0x608110949,0x508549,0x708933,0x708549,505,310,0x408933,131],[0x608933]],[])

def d521 : DomainData := ((0xffffffff0000,8),(241,8),(95,0x10007),[[348,347,342,64,219,185,0x41095c,0x41095b,0x410956,23,0x408440,231,0x61095c,0x71095c,0x6100db,34],[40,0x5100db,0x5013084b9,0x51001095c,0x51095c,0x51095b,0x510956,0x508440,0x60895b,0x608956,0x60855b,0x608556,0x7084b9,0x5084b9,0x41011095c,0x61095b],[0x610956,0x608440,0x510210956,0x6008b9,0x50821095c,0x50821095b,0x508210956,61,0x710e08440,0x71095b,0x710956,0x708440,0x51031095b,0x50895b,0x508956,0x400d0895b],[0x700d0895b,0x51120895b,0x511208956,0x518208956,0x718208956,0x70095c,0x50095c,0x50820895b,0x508208956,0x6004b9,0x50095b,0x500956,0x40055c,0x70055c,0x60095c,0x60095b],[0x600956,0x518200956,0x4008b9,0x718200956,0x50855b,0x508556,0x50055c,0x500556,0x50055b,0x60055c,0x60055b,0x600556]],[[(0x70400,1,0x1009014664579596007008a6a0070085a50138445f650eaa400774400b58f5bc5bc56469000351800b57b6346cfa37),(0x78400,1,0x102200f6ad00f6345d352184458b53c01250eaa400774400f56600600e51b0130270070275775bc0046f200e51600b62f989985511),(0x68800,1,0x16005cb03a03b03950e0380375c901c0345bc5c901b97752b01b60001b5215210175380180045c9),(0x78840,1,0x153952100955f7bb5d300701eaa853f00860554301d01e52188a00762b5c9),(0x74400,1,0x101702002160d70369e01f52600567668301eaa80085340130076925210175bc50f00901773a),(0x64800,1,0x103495460a52103000902150f58552158003198458fae15c9),(0x7c400,1,0x101092a9545d953f00952100f52b00701b01384352b00902b73a),(64,0x10003000200050006000100040000,0x153b57359e5bc83969e8395455bc51150d53955f58504757050d6905c90425bc54a52b54a6839560055bc75262f52600500f57b9cc00389a01c03a0040366e469e52197752b54a0179310180045c953a7960215b752600552100f57b03469e5c9ae1005784a6652a5c9)]])

def d522 : DomainData := ((0xf000f0ff0fff0f,7),(249,0),(8187,1),[[93,86,188,80,352,184,402,0x510018560,0x710018560,0x610056,0x508960,0x418560,0x618560,0x410056,0x508010056,0x408560],[0x510d92,0x500456,0x500450,0x610d92,0x408960,0x608960,0x708960,0x600456,0x700450]],[])

def d523 : DomainData := ((0xff00ff0000ffff,8),(249,27),(127,0x1001a),[[407,426,204,0,6,0x720997,39,0x7184cc,0x510daa,0x518320997,0x510d97,0x5103184cc,0x610daa,0x5196109aa,82,252],[95,0x6109aa,0x4009aa,1,11,0x7085aa,0x710f20997,0x510f20997,205,208,237,211,250,0x718daa,0x711718daa,0x729308d97],[0x7088cd,249,0x508daa,0x708daa,0x711720997,209,0x610d97,0x610997,0x410997,97,0x710d97,0x4088cc,0x410d97,0x6088cc,0x508d97,212],[0x708d97,0x5088cc,0x510997,0x7084cc,0x6013084cc,0x400997,0x6084cc,0x700997,0x710997,0x5084cc,0x4084cc,0x7004cc,0x40040b,0x400406,0x408f004cc,0x500d97],[0x700d97,0x500997,0x4004cc,0x409110d97,0x70040b,207,0x600997,0x508597,0x600597,0x4000cc,0x700597,0x500597,0x7000cc,0x400597,0x5085aa,0x40000b],[0x70000b,0x610f084cc,0x708997,0x709000997,0x7009aa,0x708c004cc,0x409300997,0x5182088cc,0x501308d97,0x5109aa,0x7088cc,0x709110d97,0x408f0000b,0x711510d97,0x5112088cc,0x519210d97],[0x519610d97,0x510e088cc,0x601510997,0x6011084cc,0x601710997,0x719210d97,0x710e088cc,0x508997,0x711210d97,0x711110d97,0x500f08997,37,0x700406,0x619400997,0x519400997,0x6110004cc],[0x709210d97,0x708e088cc,0x709100597,0x708f000cc,0x709300597,0x5108fa,0x508f00997,0x619708d97,0x701110d97,0x700d088cc,0x520210d97,0x710210d97,0x710e10d97,0x510e10d97,0x501710e10d97,0x711610d97],[0x500f08d97,0x708597,0x501308597,0x601400597,0x400006,0x6010000cc]],[[(0x6104c800,1,0x101604157901698e98e539),(0x6d04c800,1,0x104870669204704501d04650e01b016539),(0x6cc1c800,1,0x159c6a999601b0380478876ec54301b59c01b61a0350240340240325ec69301f01a5f700d0335f7),(0x64c1c800,1,0x175452c5d497505387750b0185350479306ec03b69203400960eabf7c1),(0x6d41c800,1,0x154a7bc0285a685259c01605866b50e01b682696539),(0x6d834c00,1,0x15e402803e00405f56475d8f70287078f75165645a603c50d),(0x5c874c00,1,0x1a9a5d30340090240600090618c58545485ee),(0x64c74c00,1,0x1aee00f062797017732550516),(0x65074c00,1,0x1aee00f062797017732550516),(0x6106d400,1,0x166401b5160158f704050e8f703a5a601603a50e01605866b5d25a701b03a5a707850e539),(0x6882d400,1,0x100f56464c01153901d07450e564ab401d5d2539),(0x74c00,0x10008000700060005,0x100356401700f53851e55a97505301152605261901805155a52101705250b03c0115646ec53950e03c00305c02851603c79402a5be01750e02892c50e03c50b5be03400902401203367705b74406601206501269f60f0095290176f102800f06150c50eaac0616975ad75d001abf82a),(0x6d400,0x10009000a,0x100454a0160765439085795395e468203e55a00407903e0156825a603c97607976805703a03e51856403e56478d03c50d5d28f701507501f04050e03e01101f03c50d01690857953951d01604157901698e98e5390140779950139085797075a701192152965e539),(0x4c800,0x100010000,0x1028ae0ae053901702c01b02554704a57902859c0450185d551d01604157985f01700501f02c64f00360968299601b6ec02a00403a5f750e0280116a900602a0397b799600503a50e0356600366aa50b0116a903601701f01a5f7ad002950f53903202c0320125395500295475500295475d301701c01752c837002547),(0x5c800,0x1000400020003,0x156452166b01700501b00702801752c61904a8d80515165790135310450185d58c15438b350e03c79402a5be00503a5160350366aa024aac696aac02f5f602f53850e03001d58052000d01f01a5f7029ab952001954752a5eeae001b0125795bb01802952a93e),(0x7cc00,1,0x10115260030116a95500050366630066ec0065a661a01161a01100500d03561a0240340246775ec00705b00f53101d06901c5f701dac15f70050179a203402406150b06050e6930176750125346195ee5645a656403f8f76635436ec54356456478d539529033025511)],[(0x7c400,1,0x102401f00f53800a01d5d30145727e30125e400458f97558f01701d01f5e455b50d01c0170240125e400e5508c50125e461901752c00458f0175d96657ea5e655067501253461901754883701400f5c9),(0x5c400,1,0x100801100470757d6b801b5e601a01800957953f01600a8b38495b755f66350e74400e70700950e82162001188a0085f60015f6),(0x5c840,1,0x10175500298c55398db009539580009a5600901d62253e53986101a5950175d96657ea5e6550675012534619017548837017006547539),(0x68c40,1,0x10295640280800818675798520308b3ae701200761a02973703000f5d553401f00769603001a5d500702d69700905a78d01f01a5f701c5f701a00366e),(0x68c80,1,0x100304d50b02804a5d357902804d00553461a8528b36f2026538ae7aa75f750e03c79402a5160285be01100556400f5f70020105c9),(0x7d400,1,0x154a01152600356402800301f54385275d0160115390575398c15438b301102870770701f02901f71950e539),(0x61480,1,0x16605f78c18528b38c15430166ec00601f50e6ec8b301604157901698e98e539539),(0x5d040,1,0x100758002154750b83753401269601d55b50e5e600654756ba94547539),(0x64c40,1,0x17a00175a502554701054700f00b01707c5a50175395d3014547539),(0x714c0,1,0x101704d62a01261a08801c5f70045d301200953e025547),(64,0x100190016001400170013001800120015000c000f000b000e000d00100011,0x185204f00661a8528b30035647db56400453960804a0188d751608150b5795796725ae01703001f00f53803055003001d01f01d53e01a5478375a35a255001a54702985a02554756261464c83707200f5d5016ae001b01253900154701800506b53100f5d502401f00f59506a57961b5d155056b53901700654700600357351d0036af)]])

def d524 : DomainData := ((0xff00ff33333333,8),(276,48),(127,0x1002f),[[427,204,417,169,168,16,0x7205a1,0x7184cc,39,0x510dab,0x508da1,0x5103205a1,0x5103184cc,0x610dab,0x710d10dab,246],[0x5113205a1,69,0x6113205a1,0,0x4093205a1,0x7093205a1,0x7085ab,252,170,0x728d089a1,0x6088aa,0x600410,237,0x7203205a1,0x718dab,0x6108a9],[0x6108a8,234,0x608410,0x7084ea,0x6185a1,0x4185a1,249,171,0x708dab,251,0x7085a1,0x5085a1,0x708da1,0x5084cc,0x6085a1,0x710e085a1],[0x5109ab,0x610f085a1,37,0x6109ab,0x4008a9,0x708d08da1,0x7005a1,250,0x708c009a1,0x510e08da1,0x511608da1,0x608da1,0x6115085a1,0x510e088cc,0x6015085a1,73],[0x510e089a1,0x6089a1,0x4009a1,172,0x5085ab,0x4005a1,0x7084cc,0x4085a1,0x6013084cc,0x6017085a1,0x5089a1,0x710e089a1,0x6013085a1,0x4084cc,0x610f084cc,0x7004cc],[0x7004ea,0x5088cc,0x710e08da1,0x6117085a1,0x710e088cc,0x6088cc,0x710d109ab,0x4088cc,0x408da1,0x5089ab,0x6089ab,0x518208da1,0x6088a8,0x6088a9,0x6084cc,0x4182089a1],[0x5000cc,0x4000cc,0x5082088a8,0x7000cc,0x5116089a1,0x6000cc,0x6100185a1,0x6004cc,0x5082108a8,0x4004cc,0x5114185a1,0x5004cc,0x6008a8,0x7009a1,0x5114009a1,0x6088009a1],[0x4012085a1,0x4000a9,0x4081084cc,0x407ca8,0x6001a1,0x7001a1,0x707ca8,0x5001a1,0x4001a1,0x500410,0x500da1,0x700da1,0x5005a1,0x70fca8,0x6005a1,0x4009ab],[0x700d088cc,0x700d08da1,0x5182088cc,0x710c185a1,0x408d089a1,0x4010005a1,0x408d08da1,0x6088005a1,0x5114005a1,0x6114005a1,0x6110004cc,0x5110005a1,0x6110005a1,0x708e08da1,0x708e088cc,82],[0x711009208da1,0x708d089a1,0x408e088aa,0x708e089a1,0x708d000cc,0x7110082089a1,0x708f000cc,0x7186008a8,0x7112100009a1,0x7111114009a1,0x708d001a1,0x508b005a1,0x7000a9,0x708f001a1,0x7110013001a1,0x720008da1],[0x511108da1,0x611208da1,0x511208da1,0x409208da1,0x709208da1,0x6000aa,0x610c09208da1,0x608a08da1,0x5088a8,0x4082089a1,0x7082089a1,0x5115089a1,0x6116089a1,0x6100009a1,0x4000aa,0x6010000cc],[0x4088009a1,0x5198088009a1,0x6014001a1,0x5114001a1,0x6010001a1,0x4013001a1]],[[(0x6503c400,1,0x178602400402960e00301f0247db51602600b5c754053e),(0x4d434c00,1,0x150e02da6159b03592f57603551601403670500302666e),(0x4d534c00,1,0x150e0355655809d46f102f011516a42701),(0x6d834c00,1,0x1744014516601588576576682539),(0x6cc34c00,1,0x103466d5dc66d03355a92e),(0x6d034c00,1,0x103466d5dc66d03355a92e),(0x4d4f4c00,1,0x150b5345595ef659019518),(0x64c74c00,1,0x17975a503c613),(0x65074c00,1,0x17975a503c613),(0x4d43cc00,1,0x157602900359b03452c0355e501970500460e02a567aef66d03752601660403003253104204403350e91e01470503303f5318715cf00303e01a6586a0a4a04c6d204b50e9cb79b0485316a0a8902604650f),(0x6d83cc00,1,0x101451805355a016604576053877682539),(0x64c3cc00,1,0x103466d5dc66d03355a92e),(0x4d4fcc00,1,0x150e0567fe50ea4202e5fa),(0x4d53cc00,1,0x104a04700b05465370766d5e5),(0x618bcc00,1,0x150e6018a1016604),(0x64c7cc00,1,0x150b0555426a050e02a91f)],[(0x6507cc00,1,0x150b0555426a050e02a91f),(0x68c4d000,1,0x106e51660e02451802204986702c06d55a705891052a215cf02700403050e9b75cf7310245ba51870502c02203250c),(0x6884d000,1,0x102467306650b06850e06006152605001a06751601e54a604a509c30630215319b702153152670596f01b03f50f),(0x70c8d000,1,0x164f53452c03567360e01202e52c5bf87102153102c04b6599cb79b04869102a91f02600304650f),(0x7cc8d000,1,0x150b54300460e07650b07550e5e402d66d60507450b0357395bf0270305cfa8866e),(0x6104d000,1,0x10720085260615316010245d201457602401603a07150b891052a215cfa509c30635cf579),(0x7108d000,1,0x17440055bf0055bf0120465260290350128ab9c304d5cf06155c),(0x7d08d000,1,0x152c0350465260350125bf00407c50ba509c30635cf06355c),(0x6d41d000,1,0x100303500377f66102a00460502a5675185bf01660477757600368204f55c),(0x5d0dd000,1,0x15180355655809d46f102f011516a42701),(0x4146d400,1,0x150e03b08209703a09a51603b05305203a09a50e05209a99509c50b01353109792d579),(0x5d01d0c0,1,0x15180355650165189d46f102f707040a445e5a4202d5e1),(0x5501d0c0,1,0x155a05679762105779755a5e5a4202e04650d),(0x614dd0c0,1,0x15bf8ab5850b250b0b2534a8e60553406155c),(0x7d01d0c0,1,0x150b0060315800045809d450e0406f154007604605450e),(0x4d000,0x10017001600140013001500110012,0x103900702a69054201200460e004891052a215cf67470504800602a5260245260527385cf04f00373a5456b567360e00702d0240447050046747050070245bf5a89b75cf00352903250c96253402979b00702a52602400452102158e5bc58e02c00402950d04a0170556e379b04652603105d05c04d70400505701c50f53a50c)],[(0x5d000,0x100190018,0x100457658404650b52102901a00400752602a56750e61997d02c0046a070151d02b0328e402c69000d5a854a5185d20115d506d08651677770550e04d03f5319cb02c05801a05802c5405429cb79b08250d73765954203e81605450e05400c5ba00561153a65e00f03200053a513),(0x7cc00,0x1000d000c000e0010000f000a0009000b,0x101452101a61904a03400505951855866002404850e012a9756702d00503400505951854553a05950e91e0445ec05950e91e01403371c0365169d903351604d5cf02900d02901a02a5268c681e5166d200c05453103a00c01705450c53251604c04b00d81e50e03a00d01758e52959950d50dac0046511),(0x6d400,0x1001a,0x154452107c50e09792d09655c74400309e9ca0828776825dd00309e5180539ca0538776825dd01909d50b09750e09955a05208050e5d20916a953a65e03609951605350b09792d09405201b69109251609150b09257909250b09101f03a5a65f904f55c),(0x5d0c0,0x1001d001e001b001c,0x100507b0b254253407a6605260635185bf5bf52606355c5bf07704d6600b25425345290af0ae7e608350e8fe6e305a5c504d05f6605a705853e5250aa05853f0a90580a850b5d20a57e608500d5160045235d101900d04b542a15057516a4204600165e84155c),(0x74c00,0x100020006000800070003000100050004,0x150b01201f53e00504751855852177f01201a5a602e0055185456015d204501651877f04450e04351803f50d69f0296d251688601a00d65892e00b53a51601a01065959b03da2203c03a03f73757459950d50dac002d511),(0x7c400,0x10000,0x155ba5860560502901a01857253402979b01f95950e53401a02a00b59b00756753455f01a00ba585408c681e59b01762a50f50b53400475102a52602700165e0239a200b8da00b0206ae02158ead400b5c754001c60300401766250f),(0x714c0,1,0x152c8a152c5bf07b8c358f50e0b750b5265bf06606150d53f0120b553f0b250b01a0b20b66050b201755c50b5e4526a9752602a56756752101266d00b78600306155c),(0x68c40,1,0x105809250b01203e01a05853f5250aa05853f04050b05750b53e0580a850b0a90580a850e09257950e09251c03a5a600703a79b68203a5a605581a5ef03a00d03a50e9cb79b082a2259b01758e01c005549),(0x61480,1,0x10b350e52653f0b20b450e54a55a00506150c0b350b0728ab0080b250b5bf00506150c0a90580a899507150e01655a579a505bf0640635cf579),(0x64c40,1,0x103e50e659a5707604691f56401105155c03e5180a40a305470451808450b01000c51608351608300c5ba0056115f905155c),(0x5c400,1,0x100a57658501292e5675486226b900b57556754862201400b57950e0145675ef01250e6635ba00b5166ef57358e),(0x7d400,1,0x154401469a54302a01c547543012a97567673007613601a8e5180145795768f250e04f55c),(0x68c80,1,0x100406650e04406801a7785260687780af0ae50b0a50675ba05c53160e8ab704a505bf0640635cf7ec03f824),(0x61400,1,0x150b08d08b50b6b9a5708e06c01b53108d01755c01208a02c06c64f03502c06c01008950b89170585b70506955c0690006e3),(0x7d4c0,1,0x152ca8e51800407c50ba505bf0640635cf50e97704697106355c),(64,0x1002e002600230028002c00270029002b0022002d0020001f002100240025002a,0x18bb5ae0ab65302655c80200402470453401a01f00855c01e85854800855c00155c53e01705501850f02c05801a05800581a0550176e35a35a262101a62b05a00381a80205d05c04d70401c73303e05700501c50f56283c5d1635a5701e01d56701e85854800855c66257350d53a50f)]])

def d525 : DomainData := ((0xff00ffcccccccc,8),(324,11),(127,0x1000a),[[351,34,11,189,1,187,186,212,242,179,237,0x5084bd,188,79,0x6084bd,180],[249,252,0x5088bb,0x6008bb,0x5102008bb,38,251,89,0x4084bd,239,246,2,0x400422,0x610d0895f,0x70040b,243],[0x600422,0x400022]],[[(0x6d415000,1,0x15cb55101254054054054065553e),(0x55000,0x10000,0x100800d53401d00801200f69e5425fa01d5bc0085405be9595755406760208c55aa01300f84a540aa259000756654a0156730025315765bf0165be01053800353f0145167e17db5be53f7d959e84aa9500065e00a53f01400b749690538711),(0x45000,1,0x15cb01254000b55901961800b74975253853f00f69ea5b0085bc6195e400854054a00555958e50b7bb00c56b77e67654aa9e53e51698755900d52958e0077490085ef00b00e69e59051800855900900b58ea4f54097453e711),(0x74c00,1,0x101300500d536aa259059000756401058b8be6d15169870166785d30135165be79567801458a59000a58b00867859053f00b53f6785ba5be84a00d5907495408be01167358b97458b),(0x7cc00,1,0x1567a5b58500f5675590085bc0080165d35d25be5bea9b56700367800553a53100f00559153650e00b51698755952100852c01858e00f01858e),(0x61440,1,0x101e01053801e0146905380165d36788b05d353e0135a68b05bf0165be0130160135d30166f10166785d301351600d53e01053e),(0x550c0,1,0x158556958556900153800700853f67800158e69201058e01362067800f55700e56454001058b7e1606),(0x68c40,1,0x10085e48c401300856700b54a53167700853f01e00d88a53e01469053852c00356a0100038be5c9),(0x78c00,1,0x154200a7e260400b56b00a58e84a65900700f54800b6cf56795a00f8bf0076830108c450f),(0x7d400,1,0x15cb54201200ba5b8c45405ef01e01368f5a682201053853e5706a05e453e),(64,0x1000600050007000900010002000400080003,0x15bc8d300400d00458f00a69ea5b00558f01258501356754a55984300a58e98001384a6ce58e56250b00853800453e61469053800153853a0145cb57601053800b69e7915b7004570538a6600d6cf00e56700c84a65900c5cb00a56700a58e58556b00800a58e5bc00c6cf58e6b789654a584547)]])

def d526 : DomainData := ((0xff00ffff00ff00,8),(335,7),(95,0x10006),[[353,352,351,350,39,0x518560,184,35,0x51855f,88,0x51855e,86,0x60855e,0x40855e,0x718560,0x60895e],[0x618560,0x40895e,197,200,0x61855f,0x61855e,237,202,0x510961,0x50855e,0x418560,0x70855e,0x700961,0x708218560,0x70821855f,0x50855f],[0x70855f,90,0x610961,0x60855f,193,0x50055e,0x508560,0x508961,0x70055e,0x50895f,0x60895f,0x70015e,0x40015e,246,80,0x608961],[0x608560,0x60055e,201,0x40055e,0x400961,0x400560,0x40055f,0x700560,0x70055f,0x50895e,94,0x410961,0x410056,0x710961,0x400960,0x40810895f],[0x41855e,0x71855e,0x50095e,0x508960,81,0x70095f,0x700960,0x508561,0x50015e,0x708560,249,0x408560,0x40855f,0x700561,0x70015f,79],[0x700161,0x700160]],[[(0x74c00,1,0x17e203100958099457d0305430050265385bcaa402d017ad650f009594005025538),(0x74800,1,0x102252c0075d95360215386960075d9a9a59d56b01953601801f841a37),(0x78c00,1,0x100e00703155f03303056003650b019a8b00eaa5022005019030538002031606),(0x78400,1,0x10135ee01900300969600b53800600eaa5019018010606010000015009004513),(0x64840,1,0x103c02c03c04192c00e03c5aa00300e03c02400e60600e03c02c00403a50c53250c),(0x78800,1,0x10240070275e5aa00198c60070090195360198c60070220235c2a37),(64,0x1000400020000000500010003,0x104f53800b81b00159e00664b006003049006606a9101604b60652a60604b8c000e9d604901260600e9d604b60600153804456600c04504504602153800e6775e150caa55aa00eaa560603e00e79301601a00465f60653a62a98156600662a981566a66008567016aa50119547db00a5d90047da002784)]])

def d527 : DomainData := ((0x33333333cccccccc,8),(342,7),(95,0x10006),[[361,341,189,359,357,273,11,34,187,105,47,110,275,56,114,263],[1,188,38,186,179,0x610167,54,180,0x510167,190,0x5108bb,0x507c2f,0x510967,0x610169,0x607c2f,0x50846e],[0x508469,0x608911,0x619210169,0x718511,0x610967,116,2,0x60846e,0x608469,76,0x610955,112,0x708210955,0x610969,0x5088be,0x508913],[0x508911,0x607c70,0x60060846e,0x6108bb,0x70fc2f,0x5108bd,0x510d088be]],[[(0x64840,1,0x166401d00801d00800e57b00d02200903067502401681a00801d00a6c302900801d00a59f02201f02266361259102700801d02a59f67570300e5a9ac05a350f),(0x78c80,1,0x10068c900d5575aa00b59f00701100601500b5570306d694700802d59f00302d756557591aa15570095bc007009011a37),(0x68c00,1,0x17615190110080246840210220250116f3703022ac901100f01c58100f00500e02100f00d59f00e98500e00f66301858100b00900d784),(0x68840,1,0x10276d602e03001f56359f67500e5a902702d8d56d101161a0329c15ec00a02f5f703102502b70d004759894),(0x74c80,1,0x159101500b01560400601500b5578d56d156403961a01f00e5a900a70302700e5a900458500000600e012a37),(0x78800,1,0x101a7e753f01598082298001b5be01571400d00e00f98665a002015010936),(64,0x1000100040003000000020005,0x100b5776ef0265668c65840080105666b500e51900e015520a1901503801f02601c50f50f50c00e59100e02a79803503300961a00903756b61a01200a51f52950c6b402958400b5b771464100d59f00baa20080185a968e00993651d64b00a01c5b70198ce65f0177e753f56971400caa353f00a84e59f58401000200e93650f001004a36)]])

def d528 : DomainData := ((0xa0ffa0aaa0ffa0aa,7),(349,0),(127,1),[[75,153,152,0x610f088e0,0x700498,149,0x608499,0x50852e,0x7088e0,0x7008e0,0x600499,0x6084e0]],[])

def d529 : DomainData := ((0xc0c0f3f3c0c0f3f3,8),(349,5),(127,0x10004),[[231,214,6,218,204,216,313,46,230,0,56,294,0x7084e7,9,209,58],[292,53,242,215,228,0x6088e7,210,0x5112084d8,0x6111084cc,0x4193100d6,0x5084cc,160,89,311,37,0x4088e7],[0x700009,293,0x5000e7,0x6000e7,66,0x700006]],[[(0x4cc40,1,0x18455217e454400260250b01100362a5b784552101984551359f50b5e500362a5b76f001d97851359f0116f058a54401a6025c356901997851359f0135c301366401c01b5210117c599500e78366155850c),(0x5cc40,1,0x16d100366c0110050150197dc8460145728450106ce5b90205e500362a5b75c366301901f5210057137bf00a67801158a01501958a54401a602010558006511),(0x7d040,1,0x15c350e6227eb5e56935cf58a0160185e59906b951660d59d01901f67401b01f5215b90057137bf),(0x75040,1,0x100a0135696220058450165a966470300500601e50c),(64,0x10002000300010000,0x100500e7030150170026025445590075667ea57200362a5b750e55900753160f550794012572005596aa052c8c20225b9a9f01051b7ea6020070126060200195760075317ea57200a01502159d6740105729625c37ea5d500658f66284857797397b606)]])

def d530 : DomainData := ((0xcc33cc33cc33cc33,7),(354,5),(95,0x10004),[[346,339,59,0x408d5a,67,0x708d5a,37,0x40083b,0x518008d5a,0x610153,10,0x608d53,0x508d53,33,0x40087c,71],[0x610d5a,0x510d5a,65,136,0x60883b,0x710210d5a,124,0x518208d53,0x51015a,0x60887c,0x600421,0x61015a,0x41015a,0x610d53,73,0x510210d53],[0x600d53,0x510200d53,0x50015a,0x70015a,0x50055a,0x70055a,0x518200d53,0x60015a,0x408e00d53,0x60055a,0x410153,0x71015a,0x510153,0x40161015a,19,0x708210153],[0x70821015a,0x710153,0x70831015a,0x400153,0x40015a,0x700153,0x400553,0x40055a,0x700553]],[[(0x60800,1,0x150b98954371360500a0105c800a71300455171300c5bf97d98255b69100a01000953e0096208470095428b851654a5ba60562065953e0086b7606),(0x68c00,1,0x15500160179900045519900045515690145d55705b9a1a0135ce77f54a51660553e013538),(0x69040,1,0x150e0285b966400957801264c0055a502353401201656b85052001359e84660e0025f6578),(0x78c80,1,0x152c57982301952101003151654203051652697b01b009002013513),(64,0x10003000200010000,0x101052198903b0040255d58505845349890070360027be0100070350029320100360040025d58d077701f01000703100289552900501601e85075102c5f60098c101e01075102a5a952a0158c101b0030205340210150030165a970355f00501f00e53400901e00762069601c5a501a0066020037035bb57850f)]])

def d531 : DomainData := ((0xf0f00f0ff0f00f0f,7),(359,2),(95,0x10001),[[384,128,30,363,0x508d6b,4,21,152,0x708480,73,0x710d6b,95,0x718580,0x500b10d6b,0x708498,0x708580],[0x508b10d6b,0x508580,0x500015,0x600580,0x400580,0x40001e,0x600980,0x700480,0x700d6b,0x700498,0x500b00d6b,0x508b00d6b,0x608580,0x400480,0x408980,0x608980],[0x600f00d6b,0x708980,0x508f00d6b,0x400980,0x518580,0x51016b,0x618580,0x71016b,0x418580,0x408480,0x70171016b,0x510f18580,0x510c18580,0x508b1016b,0x50016b,0x70150016b],[0x70016b,0x720000580,0x41016b,0x508980,0x50056b,0x60056b]],[[(0x6cc00,1,0x15636b950d68158c52101250e002577aba51601568301f01957701c01c00355a01d00268301c01c01b00500c5218c799d71899a01859e),(64,0x10000,0x10195960380067dd00a5e479255f84257784701200952154497b6e40185267e36730095d30187b50345365365a359e00a00352a6e45c30057175770115a250f03000757766302d02c0036637b56200020270097df51398102400700965f5670035d301558e01400e57700d84c55700b00c00b66256600a59e00a00255c52a50f511)]])

def d532 : DomainData := ((0xf0f03333f0f03333,8),(361,3),(127,0x10002),[[56,214,6,218,216,204,255,128,46,152,256,0x70fcff,268,160,73,4],[0x5084cc,37,0x408480,0x708498,0x5084ff,52,0x5100d6,0x70fd00,39,0x6111084cc,0x708480,0,0x7100d6,0x7192084da,0x5112084d8,5],[0x4193100d6,269,0x6084ff]],[[(0x4d040,1,0x179654401056a0147966f054400257b56b5cb00d55954401153100a53155f02465800c00a5d30135165e401e01c0237bc59c52c69a02267701bac652c6920097e4007a3666100954550f),(0x7cc40,1,0x15cb54884f5725915cb01401c58f01459a01b01501b01d65500501601d01501b69601c59a64c58a52c66c00501058f),(64,0x100000001,0x100958e00a56762a89600557200a0035be00d59100c6cf005a9059c01300352c01a6d200a00ba9059c00758358f5bb00756a014013007683aa058f54400200765aa9a56a00c67556a01300559a64c58a52c00f59f00557275166169e5d96e3)]])

def d533 : DomainData := ((0xf0f0ccccf0f0cccc,8),(364,1),(127,0x10000),[[330,481,128,220,60,152,221,11,0x710de1,1,0x7108dc,0x410de1,0x708498,0x7108dd,0x70843c,0x500b108dc],[0x500b10de1,0x500b108dd,0x50070843c,0x500b108de,0x7108e2,242,0x7108de,0x70854a,0x7181e1,222,0x50894a,226,360,0x40094a,0x6009e1,293],[0x5190009e1,0x61900094a,0x60094a,0x4009e1,0x60901094a,0x7192009e1,0x40854a,0x4101e1,0x7101e1,0x6101e1,0x50854a,0x41094a,0x5109e1,0x61094a,0x7109e1,294],[0x60854a,0x5101e1,0x507cdc,0x7001e1,0x507cdd,0x4001e1,0x51000094a,0x51020094a]],[[(64,1,0x100553e53e00553e53e85853853e00803359e58503401e996a2450e034526030005019a3252602b52698497800602a51150e63402b0040265de60d01e0225317f101789153eace59d01765602253279460601c53801859e64759b01864b7df5210127df52657753a511511)]])

def d534 : DomainData := ((0xf0f0f0f000ff00ff,8),(365,4),(127,0x10003),[[328,303,302,4,129,325,313,208,0x50852e,161,0x50052e,166,0x500481,117,327,314],[0x508548,0x70892e,0x508481,93,96,0x70110852e,0x70110052e,5]],[[(0x6cc00,1,0x162a00c79959600500a00c00a00359f8440118d259600501167583900756600756600852c7df5475b45c35365b45c353600b002a23513),(0x4cc00,1,0x162a7de00a58c00c62a7de00a5aa55901371400778400e55901167583900954300e54300f5a5a5d53f7df54750c5c9),(0x6d400,1,0x100555900762a51600762a005a9355f00456a539),(64,0x1000200000001,0x162a00a014619559007a9d57200c62a00c6b759f84401101301101364c59601355901155158c0075b759654858c00957200501167583900901a543a5da5d00800554800c00a5d3016a5d5d3a5d00357250e5b45360030118c47845ad6af50f)]])

def d535 : DomainData := ((0xf0f0f0f00f0f0f0f,8),(369,5),(95,0x10004),[[328,383,378,364,329,304,309,4,303,52,129,153,0x51817a,151,0x717d2f,158],[325,0x508548,93,314,327,161,166,313,118,0x71017a,0x500097,0x508499,0x51092f,0x700097,96,0x508549],[0x608530]],[[(0x7c800,1,0x15d200c01655100c00f57769f54800c01055100c5ae9950198c4513),(0x74800,1,0x159169299b01501901b58c5705aa5aa00901600b012000513),(0x5c400,1,0x101057069f01700f5776a000c01400b01258300f000007511),(0x74c00,1,0x16a000e010a9b5d50106a00095de50c6e4),(64,0x10003000000010002,0x100963402301900501084f69f55100960201857701001502257001459aaa057700b018a9d5720105c301000f577013a956e4006008752572a956e401b01000c5515fa00d57b01b95f64b7e5abc00957284257252901da9b5d501d00d6755de00200b5d95115ad9815817525727e257b00956600400c0005d9511003578511)]])

def d536 : DomainData := ((0xf0f0f0f055555555,9),(374,9),(127,0x10008),[[497,328,365,280,446,374,329,304,323,309,303,173,177,16,1,364],[129,23,0,174,176,175,153,4,0x51096d,276,0x50896d,0x70896d,0x50096d,0x40896d,0x60896d,0x40016d],[0x70016d,314,0x70096d,0x50016d,0x60016d,0x50856d,128,5,0x70856d,2,0x50056d,0x70056d,0x40856d,0x60856d,17,166],[0x408530,0x500c0016d,0x5108af,0x501008530,0x508549,0x508530,0x608530,0x7004af,0x708549,0x708530,0x50130016d,235,0x710dbe,0x410dbe,325,313],[0x508499,0x51092f,0x510c0896d,0x408914,0x61092f,0x50892f,0x508c0896d,0x500499,0x60892f,148,0x508548,327,0x710df1,0x717d14,161,271],[119,0x5000af,0x7000b0,80,0x5109f1,0x70110856d,0x7015089f1,0x710914,0x70110056d,0x4009f1,0x4085f1,0x5085f1,0x708914,0x70110016d,0x6085f1,0x7085f1]],[[(0x74c0d400,1,0x1019aca01801362f6b901764c02001565a97501c016011936),(0x4d400,0x10000,0x100c64100901903c03b68f00403b01965a01202001950f03903201c03101c5b90190170245a9019038ac10235a90330320310190140060365a40325b96b801f01950f0265a901c6b90300230135e20195596b95a95617be02a6a402a0127b77f17be0060250277be0070180195590198cf5e26b998c5e20220160190117da01601b01193601a0160119366628ca68352a5c9),(0x60c40,1,0x18d902401204350c0495a904d02000e5a903101901504201704304950f0116640110207030420206a002959f00d7b704100d0470440445b97175a903f8f4824),(0x7d040,1,0x101802601401699204b50c02605602001103b5e269001805301764705505400e54205301956a01956a),(0x75040,1,0x102201802001362f64c01154e97500d05180505101855778c),(0x6cc40,1,0x1011aa30145b95b404f01e00404900d65a04f00103c7be),(0x74c80,1,0x10055b40065b902000e78c03e78c0570075a9),(0x75080,1,0x100500c0295a904100e78c01605978c00400d7b7),(64,0x10007000600030004000500020001,0x18d903e01956a0627d801950f03103201201950c0170050615b901c02003e78c00405e0055b903102c5b905d01262901951101166401100805c53900b0059a303001601456001903f7be0050425b9545009005a900415b953a00857400d53200d65a01158152a00d8f702f00d65a78c51d66200d68301600800d6838ca68300d01760901801000f5b95b498760850f001784511)]])

def d537 : DomainData := ((0xf3f3c0c0f3f3c0c0,8),(383,4),(127,0x10003),[[500,330,152,128,0x718df4,0x418df4,198,234,242,0x708480,0x708498,248,31,0x608f18df4,0x408f18df4,0x60094a],[0x50894a,0x710d68,75,0x7216109f4,0x7214109f4,0x51094a,0x7109f4,0x6109f4,0x40854a,0x5089f4,0x6089f4,0x70854a,0x71094a,0x4109f4,0x5109f4,0x60931094a],[0x608e109f4,253,0x7089f4,262,267,293,0x50854a,247,0x60854a,0x4089f4,294,0x40094a,0x6005f4,0x4005f4,360,0x60850b],[272,0x7085f4,0x7016109f4,0x7102109f4,0x6190109f4,0x7112109f4,0x6190089f4,0x50100854a,0x510c0854a,0x7015089f4,0x700d089f4,0x5182089f4,0x5017089f4,0x50130854a,0x500f089f4,0x6013085f4]],[[(0x44c40,1,0x153953900355957d01284960f02850e60f01c02a02800753f01b5f750e00e02d00666102850e02c00402b59600666d0285c8ad06d600853402657250b00e02752f01d0185f750b53901a55901e85801b00e01c54700501d01b00858c01568e50f0010025c9),(0x58c80,1,0x15590296a956703201a0395b9008531a4f00853160f00b58e00b00500602b50e00f569980032a310038bd012a36),(0x6c800,1,0x100f63500d54a00b58e00b00900f79956a58c01065800d5517e200c54200100a6340095138c6532009513),(64,0x1000100000002,0x1641042042567027006662023a2500258b55957d01a88660f56701c02562060faa204050b56700e02a028007a9873301b58e00e02d00601b02b59602c02857279372550b52402500e6d60087e051502657200e03b00b5965da00f01d02c00b68200f0375a901858e52a00a64100b92b00303058e00b5c300b569013002008a25842a255bb547a31)]])

def d538 : DomainData := ((0xff0000ffff0000ff,7),(387,0),(95,1),[[147,32,37,22,165,0x708893,386,122]],[])

def d539 : DomainData := ((0xffffffff00000000,8),(387,0),(95,1),[[490]],[])

def d540 : DomainData := ((0xaa00ffaaaaffff,8),(387,7),(127,0x10006),[[178,0,407,204,337,0x720997,39,86,0x7184cc,205,88,0x600997,0x60fcb2,0x700997,0x400997,240],[209,0x4004cc,0x617d51,0x728000997,241,208,0x7200004cc,0x417d51,0x72020fcb2,0x500997,0x7004cc,0x40fcb2,0x500d97,0x700d97,0x72000fcb2,0x6108b2],[0x610056,0x5103184cc,0x6102108b2,0x5102108b2,0x410056,0x50fd51,0x70fd51,0x5084cc,0x610997,0x510e088cc,0x6088cc,0x6011084cc,0x510997,0x510d97,0x410997,0x6084cc],[0x7202084cc,0x7084cc,0x710997,0x610e108b2,0x510e108b2,0x519210d97,0x500e088cc,0x7084b2,0x4084cc,0x710951,0x728010997,0x610d97,0x7200084cc,0x7083084b2,0x708010997,0x7080084cc],[0x7203084b2,0x708310951,0x6084b2,0x710d97,0x610951,0x519610d97,0x6012084b2,0x5084b2,0x510951,0x7201084b2,0x410d084b2,0x719210997,0x419110951,0x710e084cc,0x6111084b2,0x4084b2],[0x410951,0x601710997,0x6013084cc,0x719210d97,0x710e088cc,0x710e088b2,0x6088b2,0x6010084b2,0x520210d97,0x5182088cc,0x7200084b2,0x5088b2,6,0x60fd51,0x6182088b2,0x700e088b2],[0x407cb2,0x700597,0x400597,0x600597,0x4000cc,0x601400597,0x40fd51,0x6010000cc,0x720007cb2,0x607cb2,0x500597,0x7000cc,0x720207cb2,0x500e088b2,0x717d51,0x517d51]],[[(0x65010c00,1,0x175e55002602e64700979d02c5c77fa7fa02960f51400902350f),(0x50c00,0x10000,0x16a454a0277a86a90269ca55f0259c755f0066c302200668100d0305c584d54d60102f75203450c00958000c77702a00c72254a0270367b503602ca4f01303581f00c02200668155f03000c03461202555f02f0075cc0096ae02f0226e40096815cb02302760902201855102202302200b0266470065957566bb5e65518bf0205f600383f01f511),(0x69040,1,0x10590070629c755f0107340070598925a70130619c755f05602a82403e05d02d04851605ba9b04f50d00a5b704a60101303803e04c9c755f04573055802a511),(0x75000,1,0x155450d04904900902759502a00502b56954a0470499c755f03e56901302904250c02c6a904504702c03e5698220017b75d9027042511),(0x79000,1,0x105158c9d601388705004f00c04a5b702f04c55f02f0075cc00904950d02f0496e400400702f04789a),(0x71000,1,0x100c03b00702b00c0405b70420125cb03d5b703f03a03f03c03f50b0095b702b00100f037010511),(64,0x100020004000300050001,0x155b01303b07100d02b06d5b701306255f02f0075cc00905f50d02f05f6e400301405650f0060645cb06c58f00c005a1a06958f0060655cb06858f7e306758f00ca9a5ee06058f00753200655b0575b07dc03a05905805750e05458f00a04f89502f00f04f93196266400f69701701c62b73a00caab73a0197e358f79601100f51184a57250d5c9)]])

def d541 : DomainData := ((0xf000fff0f0ffff,8),(394,0),(127,1),[[235,204,240,422,352,11,173,205,0x700997,80]],[])

def d542 : DomainData := ((0xf300f3f3f3f3f3,8),(394,0),(127,1),[[0,422,240,204,352,423]],[])

def d543 : DomainData := ((0xf3f3f300f3f3f3,8),(394,6),(127,0x10005),[[231,204,6,216,214,218,349,423,46,248,0,9,230,0x7088f8,56,0x6088e7],[0x4088e7,77,249,210,209,0x5084cc,0x50855d,0x7188108d6,12,0x510da7,37,0x400809,0x409300009,73,215,0x400009],[228,0x700009,53,0x7084e7,70,58,69]],[[(0x74c40,1,0x1a6163502379257801201660d00e02458c02200c5d300e01260d02352100e68101901400c5670190148c060d0140035d30215166ac01701e01701f55155001e55165850b56955100c51655158c01950e5cb5d201a5dea1a01201452182297801c5d300e7dc01501b52c7537185d397ea32),(0x5d040,1,0x101d98f5400135515d202855156901300501353100b98f73100e60f56900e00851589156955100558c8210130056ac01601d00c51601e02801e63558c02755155167856701300855850f),(0x5c800,1,0x164b00c01057b8c354452c8cb00356900357800c00f0107ea00552171400a57357b),(0x68c80,1,0x10035407db8c261a02751666259585f6625770140095596ef780),(0x7cc40,1,0x15510035515408c06ae0175405cb00b6ae00c6ae0095c3005513603),(64,0x100030001000400000002,0x101755061a85fa9a58ea61016a618c167400356771666259501602860f77f00357854455900859567402560300561a75d84b59502800985f662577a90567532016017551a6101700355185f55002800c56702700c01757655901158ea6800900301400c57b01100f58a01159e00f0145fa63453b006572562513)]])

def d544 : DomainData := ((0xff00f0fffff0f0,9),(400,23),(127,0x10016),[[236,422,189,352,0x7205a6,425,353,0x7184ec,86,0x508560,0x508961,245,185,202,0x518da9,0x5203205a6],[0x5108bd,0x508da9,0x5103205a6,0x5083184ec,90,0x5088b9,0x7004bd,0x4005a6,0x6005a6,0x700da6,181,0x500da6,0x7083205a6,0x5185a6,0x7108bd,35],[209,75,0x5084ec,0x518560,0x6185a6,0x510e088ec,0x518da6,0x718da6,0x610da9,242,195,0x7185a6,0x4084ec,0x6084ec,0x5109a9,0x618da6],[0x510da9,0x5088ec,0x6088ec,194,93,196,0x5088bd,252,14,171,0x4108bd,0x5004ec,0x6085a6,0x4085a6,0x6089a6,0x4089a6],[15,0x6004ec,0x618560,0x4185a6,0x6101108bd,0x510961,0x5089084ec,0x5085a9,0x5085a6,0x7085a6,0x508da6,0x708da6,0x700961,0x7082185a6,0x4081108bd,240],[84,0x4008b9,0x708218560,248,0x4009a6,0x6009a6,0x400422,0x6089a9,0x5000ec,0x610d108bd,0x7282185a6,0x418560,0x710961,0x700d088ec,94,0x610961],[0x4081109a9,0x4092185a6,0x6100f0,68,0x5089a9,34,0x7085a9,0x6084bd,80,0x7005a6,0x400560,0x700560,0x5084ca,36,203,234],[0x6108bd,0x408560,0x708560,0x5005a6,235,2,0x5084bd,0x5004bd,0x4004bd,0x70040e,0x40040e,0x508c008ec,0x7089a6,0x5084b9,183,0x4001a6],[0x6001a6,0x408961,0x7282085a6,0x7202004ec,0x608961,0x608560,0x6016085a6,0x4004ec,0x600961,0x7280005a6,0x600560,0x600da6,0x5001a6,177,0x400da6,0x6004bd],[0x418da6,0x708218da6,0x4081088bd,0x5088b1,0x409218da6,0x4004b9,0x608da6,0x408da6,0x7000bd,0x4000bd,247,0x710e088ec,0x5089a6,0x7001a6,0x5000b1,0x7084ec],[0x7280185a6,0x7200084ec,198,241,0x400561,0x700d088bd,0x610056,0x7009a6,0x6081088bd,0x7084ea,0x4084bd,0x7084bd,0x4088ec,0x510018560,0x510018da6,0x5080088ec],[0x508561,0x708561,0x7000ec,0x4015089a6,0x4011000ec,0x6000ec,0x5100009a6,0x7100009a6,0x4008ec,0x5100008ec,0x5088008ec,0x7280085a6,0x5013085a6,0x5010084bd]],[[(0x4d838800,1,0x105305052802487585d55e05305a6390566399c257e055639aed04d51705202404959d02505663905502859d0376e29d900504f000511),(0x454f4c00,1,0x104902d04a50b04906b81e00506904a52603d50d00500604050b63907502a62f07404005204c03f59d82006c62f),(0x48c74c00,1,0x166001a51600451b02300d5f702702a5ce03700106702501f513),(0x6d834c00,1,0x150b7b501a02c06c50d01e04f5f7022069825),(0x54cb4c00,1,0x150b60b00404851b03b8f2639070021603),(0x74c80,1,0x104303b05705777a0950ba05b09250d03b0b90955b20570970a750b0950640635400250640a77307790b87e101003973500f09f00503c57d0b47357950587360040409765b209409405509250d0460060360328970930b203c0b10537350ac03703650f09d04303b09e09d0045a803b09f0436ee0ae0ad0ac06f66002a52403809f70953f02702a5ce02e01d02278109d0437670a409d04305606204850b02c038598008036038894),(0x74c00,0x10001000400020003,0x100f07801057500500f06c02258101b06b01a5ce00f03a06b00202204f50f00803c05603377c77c00f7e10230170677368cc03f04b04c06e50d06762f52903d07300506a00503c02457d03950e02153104854a5f903c03b00504a04959d56b00202289750b61c02e0225bd52a50b62b01aa9457d01006792751d50e0320460277a860902c04a76805254a61a00802106802201751100500d067022001513),(0x550c0,1,0x108204a02207507d50c74900504a02205877902d04a05800278276e50b09f03960b57d0b40b350c02204a0020587c109905205b040a87a1c88805b0520060400025bd69e5590c063902173487785d9ca88b07907207904707150c06f04703c82a05b05200404c04b6390216c303c05205b04c52c0ab50d0ae0ae05308550c0ab03d05350f05852a50f),(0x75000,1,0x167600556f01900503b77900f07707705250b03600305252102300904c03c03350c8cc03f04b04c06e50d05b05200404c04b63966204873607106e6e28c200603d03b0336ee06903c50e07e07e0055b200803b73603505203f02306200502b52c03b00c03369166203b6c352107c50b07b01662f00504803803ba36),(0x78800,0x10000,0x10275be99105b02c03c63900301302006550c5216c206350b06350d05601303100463903a01354a03205f8975cc06001300403305e50d03102493102404902302c04a50b056639045ac55f7046037ac765f04300456900503b78155904a04959d00403aac55f7008045038ac751156b024010513511),(0x74800,1,0x102001e50d024ac602d6d97b500e04458404301e7368c200603d03b03350c5bc6d900579500601d5d650b61c02e0225bd03b0390049cc0080006e200402702a5ce0350396390346e20339b801d01e50f0060210006e263902602d00589702402d7b57f102a0235ce02201d82500501e01f000511),(0x7d400,1,0x100867606e97107850d5bc07466001704003904150c04f0746ee00f06c02258197997901006c9735e101a06907806950c07b00801002973601a02c03c07b50e6ad03900305205897207a77904f92552c00407707450b00601e07b06e06e03277903306e0780697c000307801f000511),(0x79000,1,0x105200807753f03f03f04a00492c03b01703c9277bb07d50b08a00804107850c07b00804177900405254408103692c02303b0890366605ec01703f02b02381f51697906750f58501e04189750b08508608508504a92c5885cc0380716ee595038041005783),(0x68c40,1,0x107507e50c03502006550c04303b05770503900409e09d0045a8ac56310255810370050380326ee09950d0326c300509b50b09003204f03750f09909903b0520350029270350520230629ce0026c386c0376e28c303703289703503963903200201f50f57d002032824),(0x71400,1,0x101a70302401a5cf6d206350d9c206b01792701903401706850ca8e03e55f0080165bd00504a76805200461a02100206802204f51301601a06850f62a068999016513511),(0x64c80,1,0x103905777a00303903102204f5bd04300306606400309d7aa5bd0520030386ab05652109a50d0520030390a90435880310425bd0436f965f781)],[(0x75080,1,0x100400f09f00503c57d0b473579505873605800202197a0b60055cf03b0060b666a0390b903650f0060b806550c0088c200603d03b03357306550c),(0x750c0,1,0x100f00402d00879500c09950c07d07550c00f03c57d0b47357950360587c175263902173462900f01002104806e50f008029039001058a36),(0x78c00,1,0x16f30040386ac00906350d8f207602d04f6ee00f06e00802d7798cc00806f6c397903b00802600802d6e257d07602d001005511),(0x78c40,1,0x10050380325bd55900690d08d50f08105269006e09903207e50f06d01b00603209804f50f09409405509250d036032037020511006037032001783),(0x78840,1,0x16d957800309509709709550d0030380366e204503202f6af09409405509250d046006032036897006000002623),(0x7c400,1,0x1ab475150f6f20080068425130037e40080068ce511634a8793e),(64,0x10011000700100005000f0013000d0014000b000e000c0008001200060009000a0015,0x100c0756ee00308109000609803207497a00f0220748257e707450c00159e6ed8bb04300306650b0a35bd00403109f5bd0390a47fb50d02c038a250389258880a10800a105257809377906d01b00603209804f50f7dd00000208d50f5ae5a30315bd0060310016af64a83c5ada875c964164100f5c38c055967597a00200678450d6af)]])

def d545 : DomainData := ((0x30f030f033ff33ff,8),(423,31),(127,0x1001e),[[214,16,168,169,0x7180d6,215,93,257,52,7,0x7108d6,0x7183180d6,0,17,0x4008a9,170],[208,0x600410,0x6088a8,0x6088aa,171,0x6088a9,0x6100d6,0x4100d6,0x7100d6,0x7188108d6,0x718a100d6,0x500410,0x6000d6,0x4000d6,0x7000d6,0x6110000aa],[0x608811,0x7088000d6,0x708a088a9,0x4108d6,0x5100d6,0x5000d6,0x4082088a9,256,104,0x400407,0x70fd00,0x700407,0x7000a9,0x6100108d6,0x7190108d6,0x5188108d6],[0x700007,0x7200100d6,0x5188100d6,0x5108d6,0x7190000d6,0x708b108d6,0x507ca8,0x4011100d6,0x6008a8,0x7202100d6,0x7082100d6,0x4013100d6,0x707ca8,0x4000a9,0x7200000d6,0x5110088108d6],[0x508c000d6,0x4088108d6,0x600811,0x609307ca8,0x4000aa,0x7088108d6,0x51070fca8,0x4013000a9,0x708a004d6,0x5008d6,0x7008d6,0x6108d6,0x6108a8,0x608410,0x5100108d6,0x70fca8],[0x60930fca8,0x500b108d6,0x7008008a9,0x6004d6,0x4004d6,0x7004d6,0x5004d6,0x6013004d6]],[[(0x6d01c800,1,0x15ba00855a60001c51801d50e7bda415697bd0095405ef01855c),(0x6105c800,1,0x150b5c702658c59d59d6d00260155160155ba7e500950e7bd),(0x6141c800,1,0x102359d5cf6d35ba01155c),(0x54c5c800,1,0x15400155185ef604604),(0x6d41c800,1,0x150b5486d360e0216d36ce56a),(0x61054c00,1,0x100c5dc00c01c60060002655100d0055c75c773900c5165ef02600b030ad450e7bd),(0x6d014c00,1,0x155a01b516600a4101c51860001c51800b02750d),(0x4147d000,1,0x150e5cb50e60a51656500c55a01355a77b),(0x6183d000,1,0x102c02002c6569b150e03755a),(0x61061400,1,0x157004457002350e9305900109309d450e03f50e03f50b045045518044518536),(0x7d021400,1,0x102c02002c0205169b15160378a3),(0x5c821040,1,0x104f51602658c88788704593004593000c5ba55100ba445ef04f04f04f04f7aa04f73000055a6135ef630),(0x54c21040,1,0x102603b51666a9d451660a5ba7390155ba02652c03f51605205350b04950b66d578),(0x78421040,1,0x103000c5c75c798250e55f5400066585e67965185e1),(0x74421040,1,0x10310325350310320315ba0315165ef54000b528),(0x5c800,0x100010003000400020000,0x102359d01500851653f69a6390210080236ac00801652160f53f02353f5906f159c51b0267966045cb02692e00c01500358a00b51601900b59b57450b5219845d179255169f00065e79751601b71851692e01b01900959655155100800050e572005011894)],[(0x75000,1,0x165653f0136f103601b51203b6567bb77ea4069a5ef54001058e56503156577756960058277e01351861358200d73000065956552c00b51883003650d51692f53f01b002024931),(0x54c00,0x100050006,0x10080105ec6625167bb54300351b00c01b54259c02a66b53f02d00c5c35900060265cb00d5e457802659b58c00c0055e502654068e59b51d54451602a70255850c9b100f92a9b15ba00155c00801b00360069f00065e01ba5b60059c02a50e01b5e5007583028894),(0x7d000,0x100070008,0x103350e54369a00d53101a62901b73073062951600c70765601179255a01c00b00c00d55f00c6007bd00c02669f56979203151651d01c00b00c00d55f84c5ef5a755f00d56900b54069f56569f51800502e02173073002e50e03800065e0130270036aa),(0x71400,1,0x1570008acbacb5cf00859057059d02655a569a9f59d5cf6900236735cf00c51600ca4461303c50d0135cb51653a50c6d384656a0035700085905ba53a50c00155c),(0x61400,0x10009000a,0x1570acbacb50e5855cf59051da9f59d5cf69002367302100165e53f04350e0375160425180089b15856ac9b100050e00051653a50c02359d5cf6d35ba01155c0106900085905ba5bc03e50c01d618),(0x61040,0x1000c000b000d000e,0x1013543563ad45ce01065803258c0260095315706d3518045045518590ad1887010045a930105c75a500505250b9300265ce6b401351d00b53b50b5ef00b5ba0085b79a3518013a4100b77b0027b6),(0x6d400,1,0x10215185bc50d00800a61251666a5c398a50e0210225f900851602360e02302451801e57251857004850e6d398a66a03904966a66a04504551804853601e618),(0x7c400,1,0x15cb8c501356752c01253e00c5510095400088215780135cb55f56250c7df5400055167e000c01753453e5cb78656250c50b53452153e0115f6545896),(0x71040,1,0x15cb57856556554058a00b51602361800c04f04f7aa5c763000c56350ea1e56351600b009a1e63551856701a010023824),(0x54c40,1,0x102654057897d5c704f50b02651600ba1e54054002359e00551800b84601753452c54001753456250c56260950c),(0x71000,1,0x150b01b52100954001c5c77e551678601303500a03584b5be01b6000095725160145727320035515e6034006572017572),(0x79000,1,0x150b6057258c5010572005544989572010014a2303c971a586d950b010572016007931),(0x5c400,1,0x155f0075405ce00c5f650b64b00d5e600c53400d5408c75160085728445f675158e),(0x61480,1,0x167459f01053f02353f59d59d0235168c26c351800758b590),(64,0x1001d0018001500190016001300140012001b0010001a0011000f0017001c,0x105757000552c93084f61862901000b52c0025b705705750e53f0080105470035515c701000c5185825160245815ce60857d02600c97d0515f600a59e00c01200c02601a6585670035b76725ae01353f56901053f02353f590ad102351601e55850f6cd83c5d100c56257353650c)]])

def d546 : DomainData := ((0xa0f0a0f0aaffaaff,8),(454,6),(127,0x10005),[[304,461,152,301,0x710dcd,208,181,0x70892d,0x7088e0,179,25,93,0x510930,0x710930,29,0x610930],[0x508930,0x608930,0x511208530,0x708530,0x508530,0x608530,224,0x50852d,0x6009cd,0x410930,0x5009cd,0x6004e0,0x5004e0,0x510508930,0x7095009cd,0x508896],[0x509300dcd,0x400498,0x511307d30,151,0x5091001cd,0x511008530,0x50052d,0x708930,0x60052d,292,0x408930,0x70fd30,0x5101cd,137,0x50130fd30,0x5109cd],[0x507d30,0x700dcd,150,0x400dcd,0x510c08530,0x707d30,294,0x5001cd,0x501307d30,0x408530,0x501008530,240,0x410dcd,0x501308530]],[[(0x65480,1,0x184d83601255c00d551028005a9d01d01301e50e5c701d02501f02257b58c5cb56900900d55100c0209a2ac75fa01a68401b0096e300200a010005511),(0x6d040,1,0x150b8d800557b01700a55c5340165fa5b400657b8c801558a00d5516f055c50b5d955c50b71455c00a56600600000500a511),(0x754c0,1,0x100c5215260377b556b03650e03500902402261c5fa0335fa53a00a030511),(0x7d4c0,1,0x1aba01b01d03ba5701f6bb5fa9c800257b002577),(0x7d500,1,0x15265f9005ae00405f903e01600955c84503697a0136e4),(64,0x100040003000200000001,0x1532542003845a3201859103f00803e01758c01455c0088c80375f90188c852100801b0057b703c8396b400803100a55c02eae702e00357b00357b0045fa00402e00e5d65faa9c00502950f79700c5766f059e0190100026e351d54300c54359c8ce00255c00959c00c00859b0050198c900552161850c)]])

def d547 : DomainData := ((0xa8fca8fca8fca8fc,8),(460,8),(127,0x10007),[[304,466,370,152,301,0x710dd2,0x708498,0x70892d,0x7088e0,0x700d72,179,0x70892c,0x510930,0x710930,0x700895,0x610930],[0x408498,41,0x610f088e0,0x508930,0x400d72,296,0x510508930,0x511107d30,0x511208530,0x608930,0x507d30,0x510608530,0x607d30,0x410dd2,0x708530,0x508530],[0x608530,224,300,0x500972,149,0x6084e0,0x600972,0x6009d2,0x700972,0x410930,0x5009d2,0x718d72,0x6004e0,0x700498,0x418d72,0x500499],[0x5004e0,0x600718d72,0x509318d72,0x70110052d,0x609318d72,0x500b18d72,0x7095009d2,0x509300dd2,0x400498,0x50052d,292,0x700dd2,0x60052d,0x400dd2,294,0x5001d2],[0x508972,0x5011001d2,0x608972]],[[(0x6542cc00,1,0x155f01651655101857701800c551019aba018a9b6025cb01357b),(0x6d425440,1,0x158002f02d5d550b6010166f10365a80325806d20336215a87770345e502c5de02e02c5de),(0x6cc00,0x10000,0x100860401400c53f5b450e82102057775465801702150e01f57700800981a75400858c7e755185b82101701a57b01701c0095f682101800b00e54000900065e50b57600e5180065660120116205b450e79950e56466450e00e5e68cc620a9100a000511),(0x65440,0x10001,0x100503c5d2ab55425940166216d502f82397900d8230265425426d901859e543a9402f5d25e502f01950e9cc7e36020020165c902d00602f5e500d5e50050265e501954202b0196216f502f0196f15e501800d7e3602002016609842932),(0x75440,1,0x103c5210267dc5400258da52100500b52197903c50b55902500554003d02f5e55a70195390189910025c9),(0x74c40,1,0x15b40296308da52152063051452002502902563075e6306bb8cc56466500c5c9),(0x65480,1,0x173101b59e7490060246965ea0175515a701800d7e36020096978427bf),(64,0x100060004000300050002,0x104104201604256a01c04404001157356a60474902553402952600702059e7497495940067f302452199658c0096c30026c301c52a50fa4f04003eaba9cc7e36020095d601a0025c95320025476b401456e02b02552c02b00559402b50e8ce0030287805bb6af50f)]])

def d548 : DomainData := ((0xaabbaaaaaabbaaaa,7),(468,0),(127,1),[[75,153,152,0x610f088e0,0x608f008e0,0x7088e0,0x608499,0x7008e0,0x600499]],[])

def d549 : DomainData := ((0xaaffa0f0aaffa0f0,8),(468,0),(127,1),[[306,68,294,304,84,0x508930,181,0x510508930,425,375,0x608530,0x507d30,0x6004e0,0x700d77,0x511208530,0x608932],[471,252,0x701507d77,0x710dd7,0x707d32,0x408932,0x707d77,0x407d77]],[])

def d550 : DomainData := ((0xc0f0ccffc0f0ccff,8),(468,4),(127,0x10003),[[483,11,312,409,481,220,222,346,221,60,0x608de1,0x510d99,0x508de1,1,0x5088dc,0x510d5a],[0x5088dd,0x50043c,208,0x410de3,0x420110d99,314,0x418108de1,0x710de3,0x410110d5a,0x610d99,0x6088de,0x610d5a,0x6088dd,0x60043c,294,0x720210d99],[0x718208de1,0x710210d5a,30,0x508d99,0x508de3,37,0x508d5a,0x61015a,0x418d99,0x410de1,0x710de1,159,205,0x4108de,0x408d5a,0x4108dd],[0x40843c,0x518018d99,0x510010de1,0x518008d5a,210,0x518818d99,0x718d99,0x7108de,0x708d5a,0x7108dc,0x7108dd,0x70843c,242,0x721510199,0x500b108de,0x500b10de1],[0x500f18d99,0x500f08d5a,0x718138,226,0x7181e1,293,0x510199,0x51015a,0x7101e1,0x518a10999,0x619110199,0x4101e1,0x6089e3,0x5101e1,0x510999,0x5109e1],[0x7109e1,0x6101e1,0x610999,0x4017101e1,0x40161015a,0x7017101e1,0x70161015a,0x500f017101e1,0x7001e1,0x5001e1,0x700599,0x5009e1,0x7009e1,0x70055a,311,0x4001e1],[0x400999,0x4005e1,0x6005e1,0x7005e1,0x70fcdd,0x700999,59,0x5005e1,0x6013005e1,0x70015a]],[[(0x7d040,1,0x10216b102100955f6d600a52102f00b05b7fe64c05905801a9208230570565d26d258a578052048513),(0x61000,1,0x15ec56503003179b5d202e0020348e402d0357770125de02c013028783),(0x6d000,1,0x102c03b01601a03b70101a02f01a01604250b04404104275461800503b03403c50c0255ce),(64,0x1000000020001,0x106406901e5ed55901e00170800c5405216745bc02c57700a6b106150b0600055bc02ca9d52a5ef04b05053604b54a55904d5ed55100a04a04f0445310035d259b61a03c00104600002551302100c54000a0006035bb00a02a749027028758002581ac601f69a01e6f301f0020175210196af01201b84057300d573002003532513)]])

def d551 : DomainData := ((0xc4c4c4c4f5f5f5f5,8),(472,1),(127,0x10000),[[315,187,16,176,175,442,23,173,399,127,60,277,174,177,379,0x5008ad],[3,0x517dba,0x617dba,0x5008ae,0x5008b1,278,2,0x51817b,276,293,0,0x5004ad,0x50fdba,0x500417,0x5004ae,0x5004b1],[0x60fdba,194,35,199,0x6088af,0x600410,0x51110fdba,0x5186089ba,0x61120fdba,0x6088bb,119,0x7000af,0x60853b,0x7000b0,0x5000af,0x61010fdba],[138,0x5000ad,0x507dba,0x500017,0x5000ae,0x5000b1,183,0x607dba,242,0x5000b0,195,0x700d07dba,0x5088bb,0x500410,196,0x5088ae],[0x5089ba,0x6089ba,0x7180ad,0x600515,0x4008bb,0x7085ba,0x5085ba,0x6085ba,0x4085ba,0x7000bb,294]],[[(64,1,0x102a00603050f01100900f00c55b00304778000e8c800553a04678001101c00900f00a97c53400ea9e00c04752c01c00d5e600e5f600e57b00d0025bd54400e6970070336ac7a5aa159e02c02b0216840220007bf00d0055be8578c75798c000e00d01255101a01c0198d055100e7ea55101c01657b5918425b7008847513513)]])

def d552 : DomainData := ((0xf000f0f0ff00ffff,8),(473,0),(127,1),[[0x4108d6,22,325,174,214,491,184,208,226,401,165,0x4005eb,0x4004d6,0x7005eb]],[])

def d553 : DomainData := ((0xf030f030ff33ff33,8),(473,6),(127,0x10005),[[403,492,214,175,339,168,169,0x7180d6,52,194,35,0x7183180d6,184,0x610993,0x410153,0x7196109ec],[0x508593,0x708593,0x6109ec,193,0x518d93,0x608d53,0x510d93,0x610d93,202,53,203,0x6088af,0x6088aa,0x610d53,0x6088a8,0x6088a9],[0x410dec,0x4108d6,0x5109ec,0x520210d93,0x510210d53,0x6100d6,0x620210d93,0x5100d6,0x610210d53,0x7089ec,0x5089ec,0x7082088af,327,0x510993,0x710993,0x510153],[0x608593,200,0x710d10993,201,114,0x710f10993,0x510f08593,0x5188108d6,0x710dec,0x4011100d6,0x7000d6,0x708d08593,0x507ca8,0x4191100d6,0x601510993,0x601510153],[0x7100d6,0x410993,0x610153,0x7188108d6,0x4193100d6,0x601610993,0x618d93,0x601610153,0x7085ec,0x710210993,65,0x708993,0x708210993,148,0x708210153,0x7083100d6],[104,0x7000af,256,0x5100108d6,0x408dec,0x710e18d93,166,0x710d18d93,0x500593,0x700593,0x700553,0x7000a9,0x400593,0x7108d6,0x500993,0x6108af],[0x6108a8,0x6108a9,0x500e18d93,0x500e08d53,0x7082108af,0x700e18d93,0x700e08d53,0x710218d93,0x511618d93,0x400993,0x4004d6,0x600993,0x700993,0x70fca8,0x601400153,197],[0x7004d6,0x500193,0x700193,0x7005ec,0x6013004d6,0x700153]],[[(0x68c80,1,0x1050049aaa64706306706a6f306051657801800b0216970496d60180127bf0150626ce06750e04300b04905906501d8a36c201d04005650c05f01a6af),(0x74c00,1,0x100b52163461202a04202501566c75103957b03757b8f550b6c403962100403703603c7a950b5fa5fa02757b),(0x60c40,1,0x106150b00801802406050b01b0606f262f50b00860e01802c02193202300b02f53403605602fa1505357b00400c02150f),(0x5c800,1,0x102f59b02001c61c01f02e57802a02b02501566c01c02701577b59b66501d6aa7ec001018a36),(0x5c400,1,0x100b5516efa9564759a01500853101456957567756768e58b00158e),(64,0x100000002000100030004,0x106ca8806f50b07404d50c00b97707600b97707055c07006f55907281f07101d01b01665706a57b00757403400b52100f05d50e05d50e05903a05050f02f57603604500754a6ce05888f00703450c02466503605602fa1504203350c0110506af62102f52105287504f97159704a04069704358b9740300060406235ad539783)]])

def d554 : DomainData := ((0xf030ff33f030ff33,8),(479,3),(127,0x10002),[[56,214,6,218,216,204,255,492,346,46,194,35,0x70fcff,256,104,53],[73,268,37,0x5084ff,193,67,52,114,0x6084ff,39,0x5084cc,0x61015a,136,0x7004c1,326,0x4081084cc],[166,59,0]],[[(0x7cc40,1,0x154200352c0170210176ad56b0210175e069601e0120215ee01e51858a01e0150215aa02001500901f84601c01a566),(0x68c80,1,0x154001b59c5b900e0175b97bc01701b00558a01e01c0055b901e51858a6550150215aa008014012606),(64,0x100010000,0x100d01701952c0030225a902401559c01856600956600b51d66401fa8901900b57798600352c00e01e01865559c0050150235aa6a000e01558a58c66100760865f0180175b95b95b901a00b5a984200b7be71400b01300f6190175b90055b984401000f51162a793511007793511)]])

def d555 : DomainData := ((0xf0c0ffccf0c0ffcc,8),(482,18),(127,0x10011),[[493,11,312,220,481,222,60,221,0x608de1,226,0x508de1,1,0x5088dc,7,193,0x5088dd],[294,0x410ded,0x4108e2,0x710ded,0x418108de1,0x4181088dc,0x720010ded,0x728018108de1,0x6088dc,0x6088de,159,326,0x60043c,0x6088dd,0x718ded,0x7180e2],[30,35,0x720208de1,0x418ded,195,0x510318ded,0x718208de1,0x520f18208de1,0x610138,0x7202115101e1,0x70000b,0x7004c1,0x510310ded,0x700ded,0x708208de1,0x40000b],[0x608831,0x5082088dd,0x700926,0x400ded,0x5082088de,0x7102117001e1,279,0x710f08208de1,0x510138,0x518a08de1,0x618a08de1,0x700138,0x5088de,0x708a08de1,0x700546,0x408a08de1],[0x5089ed,0x5110009ed,0x609208de1,0x4009ed,0x409208de1,0x6009ed,0x5085ed,0x718de1,0x418de1,166,0x510018ded,157,0x500b18de1,0x4108dc,0x718318de1,0x7108dc],[0x40843c,0x4108dd,0x7215109e1,0x519318de1,0x7216109e1,0x5007216109e1,0x710de1,0x410de1,0x4108de,0x510010de1,0x700407,0x720010de1,0x7280194001e1,0x710f20010de1,0x400831,308],[0x7280194009e1,0x600938,0x7280196009e1,0x510010ded,0x708810de1,0x4194001e1,0x708010de1,0x708010ded,0x7100194001e1,89,0x408810de1,0x400938,0x609010de1,0x409010de1,0x7108dd,0x7108de],[0x500b108dc,0x500b10de1,0x500b108dd,0x500b108de,242,0x717cdc,0x400de1,0x700de1,0x6008de,49,0x6008dd,0x5008de,0x5008dd,0x500b00de1,0x600f00de1,0x601600f00de1],[0x718138,0x7181e1,293,0x7108e2,0x7208009e1,0x720a009e1,0x7101e1,0x5101e1,0x5109e1,0x7109e1,0x6101e1,0x7001e1,0x507cdd,0x5190009e1,0x40001e,0x4009e1],[0x6009e1,0x4101e1,0x718a101e1,0x7192009e1,0x508ded,0x608ded,0x4001e1,0x6109e1,0x5001e1,0x707cdc,0x707cdd,0x507cdc,0x4017001e1,0x700889,0x7100017001e1,0x6004de],[0x708a005e1,0x7088005e1,0x5009e1,0x7009e1,0x4109e1,0x6016109e1,0x7282016109e1,0x6190009e1,114,0x6005e1,0x4005e1,0x7005e1,0x70fcdd,0x5005e1]],[[(0x6cc28400,1,0x17015c555a8a101d5188abae151602c50e02aa445cf0049a401300e50f),(0x4c820c00,1,0x150b80850b02405e53105e06250e05050e01d5785a505e51605f01953006150b05d50d0615160506020195a501957801d0230500216af),(0x6c820c00,1,0x157005069105053100501d04d69105e50e70780850b05b05350b92102300592d05250e57801d02300205050c),(0x64420c00,1,0x151602301d98a02405d5186d35cf01a05902150f),(0x60c00,0x1000200010003,0x107150b05902105e50c01005069192d05287750b92d69300505b05350b92102300501d92d05069151805250b5cea2152c06d01453006106a60e87a50d06101105050c51800d06950c06106a06106705050c06a50b06a50ba2101d00e05050c50b91f06806653005850d05b0500636ee01d0215810595ad01a021050783),(0x7c840,1,0x15705e6a6a59d08408453901059d0030836390240105700065310205f601108588a08550b84c0055968ce5e6046a6a02308352602408550b52199a5f650b59d023085085849086a1708401050e0238900835ce00c513020895),(0x68400,0x10000,0x101301e01301e00b0495ce01001c69173702350e73704301d73757050e54059d02303d00556401e04101303303e03681a67803c50e9a05180235185640045cf01d53003503903303450d01c0216090246ad02301962f01c0006af),(0x55040,1,0x109b749049089749010048a6a046a6a08500c57888a09a09450e02308d00552679c01305d00573552c08500b77e00f69654202502357599b04b50c635023021566021000713511),(0x7cc40,1,0x167800801308c08b08908a01e55709650e09051808b50e09084902361309550e59d60500508650b08b02e0396f002e67351308600e50f),(0x78c80,1,0x15705705e650e5395435390095e602355a53601102309450b02384663908d0105185a50a950e5ce00554550c),(0x6c800,1,0x10107985c85a50586ce98c53656498c53602401c0286ad55850c01000502105050c0095750246ad0080216180230246ad02301962f02154550f),(0x74c40,1,0x16f09900935a50925a502308b50b09109055a02308b57051853408e05d03b5cf50e02350e04e01062f5bc08762f),(0x6d440,1,0x15440a407c0a252702403e70103960b56902d5a707c041701033530035039033034ae40a0ae102e50e03603b01c50f5aa),(0x55080,1,0x102355a5360916735965e65430915485e659d0205f60205f65e6),(0x6cc00,1,0x10105aa5aa05a85007700462105a5aa0046218505aa0215668505aa010021566023021566),(0x6d400,1,0x101008201108250b02356405062f01003603066301001c03053607957500902161802302154550f)],[(0x5c840,1,0x10136cf024084023049079976a17024584a1701d0060100205216e2),(64,0x1000d0009000c00070008000b00050010000f000e0004000a0006,0x10ad0b084553a5b707c5bc00662f00755b0100ab07950d0796915e6a6a5c25ae5705bc00762f01307c0045590210368955a307c0005f664a6140100845e60205f66b507c0360100055aa01d559049566a68ad179502600558c01d00c01d04b00289555904954565f01057079864700b602014aa257300b573002006532513)]])

def d556 : DomainData := ((0xf300f3f3f300f3f3,8),(500,0),(127,1),[[0,147,218,491,37,216,166,204,214,209,0x7004da]],[])

def d557 : DomainData := ((0xf5c4f5c4f5c4f5c4,8),(500,5),(127,0x10004),[[315,493,452,2,60,277,0x418dc4,176,0x718ded,0x718dc4,199,0x710915,35,17,24,0x71093b],[0x710310915,0x40843c,0x718318dc4,0x41093b,0x718318ded,0x40093b,0x60093b,0x70831093b,0x60043c,0x508310915,0x418ded,0x50893b,0x510318dc4,195,0x510318ded,187],[0x508318dc4,0x500d08318dc4,0x5000b0,0x708b18dc4,0x508b18dc4,0x500508b18dc4,0x60893b,1,0x70843c,0x708915,0x710ded,0x710dc4,0x410dc4,0x410ded,0x50853b,0x510310dc4],[0x50830843c,0x510d10310dc4,0x5183195001c4,0x510310ded,0x508310dc4,0x500d08310dc4,242,0x708b10dc4,0x508b10dc4,0x500508b10dc4,0x50043c,0x500915,0x508dc4,0x608dc4,0x40853b,0x400d08dc4],[0x708010ded,0x70800853b,49,0x5089c4,0x6089c4,0x600515,0x608811,0x508e089c4,0x5085ed,0x508a089c4,0x508a088b0,0x7009c4,0x5009c4,0x5089ed,0x5110009ed,276],[0x5008b0,0x70013b,278,0x4009ed,0x7001c4,293,0x7085c4,0x5085c4,0x6085c4,0x4001c4,0x5001c4,0x508b001c4,0x5089085c4,0x510d001c4,0x60853b,0x4085c4],[0x5005c4,0x5082085c4,0x7009005c4,0x508ded,0x5015001c4,0x608ded,279,294]],[[(0x6c400,1,0x101100b01184f01102954300c54702253801055b01102402102260d55b00c54702260d00c54785701859001000358b00c547),(0x6c800,1,0x101103b79802503c03602203650b02b03669101103803602203684d03401f50f02203650b9c15cc50b01003000d01d92602f00600c926),(0x55040,1,0x100459f0060085fd55b00353963463405352105051e6b705364763405301855e71153e),(0x51440,1,0x1a8c5230450560565346b700a6470575a563400a6477e953e),(64,0x10003000200010000,0x100505555705d05d05500e53106104b02552171305506801184c54753e50f06305555755b06100d04850c62a5ce00d55b00d06106104850c6b700a05e05800100a51101006005f03100f53663400a05702e6236b404d6d500154700604804650c0015470450015385706a08f950c010aa15c90019265bb00353250c513)]])

def d558 : DomainData := ((0xfc00fcfcfc00fcfc,8),(505,0),(127,1),[[1,325,165,300,32,268,491,0x710deb,413,201,0x418d9d,0x708893,343,0x418d57,122]],[])

def d559 : DomainData := ((0xff33f030ff33f030,8),(505,40),(127,0x10027),[[506,492,355,171,202,194,0x508d63,335,260,203,100,53,0x608d63,33,327,0x418dfa],[0x410dec,75,0x410d63,274,35,320,0x710018dfa,0x718dfa,0x710dec,0x719410d63,0x710d63,0x71090b,0x710310dec,0x710010d63,0x410010d63,0x710010dec],[0x70087c,68,0x500b0087c,234,115,0x5084ca,0x5109ec,0x6109ec,268,0x510d63,166,0x610d63,0x710318dfa,0x7196109ec,0x7183196109ec,0x40087c],[0x710310d63,0x708f10dec,148,0x7085ec,0x510dfa,0x708d63,256,104,271,114,0x7089ec,0x5089ec,0x408dec,0x708dec,0x408d63,0x610dfa],[269,0x418008d63,0x720210dfa,0x718008d63,0x6108c2,0x619310dec,0x408dfa,253,267,0x510163,0x410163,0x610163,0x708dfa,0x600904,0x400d63,0x500d63],[287,0x600d63,0x518200d63,262,0x718200d63,0x700d63,65,0x401510163,0x701510163,0x518810163,0x418910163,124,0x7089fa,0x408110163,0x40050c,0x4009fa],[0x600021,0x6009fa,0x608110163,0x5085fa,0x7085fa,0x710163,0x700163,0x500163,0x601610163,0x501610163,0x401410163,0x701410163,0x5005ec,136,0x7005ec,0x60850b],[0x500f089fa,0x401500563,0x701500563,0x501700563,0x601700563,0x6001fa]],[[(0x64c20800,1,0x157099f51665601099f5ee),(0x4d020800,1,0x150b02302202500d681014023015021595014581),(0x5d0a0800,1,0x166402850e01d55b5f9014581),(0x54420800,1,0x17e401900755701101283a),(0x5502c800,1,0x150e01e50e01e03253951601201e5dc00d547),(0x4d06c800,1,0x1a9301f50e01f0065a657600302f5e2),(0x64c6c800,1,0x150b00601f51603350e03498a5ee),(0x5d0ec800,1,0x101d0105430065a601d5165f9),(0x6882c800,1,0x185b5c55ee99a0265ee023595),(0x6d06c800,1,0x15dc5a65a6655990539),(0x6c800,0x1000700090005000600040008,0x101e60501460559c53a01b85f7370265390075a450e70401e0235ee00701e53401e007534006532a9853403200c53952959c78d01b95652a6a060653f71101e5dc01e00701e5dc9a46555ec01265501d5ce5bb0215958d462f01e00800601e0075c579401758451165802f0075f901a00558450f99b6d1511),(0x60800,0x10002000100000003,0x15160105690150100155a554201055701301759a5ee5fa7de5ce52950e0155a500a5795a55a56770105fa8d45d599a0265ee01462f50e59d681ace00d57b01154802383a52a6f002155b6ad01383a51d99e78d62b01a5387e701c60095601101201001101283a00a53b00a6d150f),(0x64840,1,0x150b04b51804c01056e01700b53152106350b0629215aa06250b05e52106250b0629215aa5aa8085445aa92106106005b50d5705aa55988f00d56688f02988f0285aa00456653c50b0475665445aa00456602d0195aa02a56600498550f),(0x68c00,1,0x100d53f52600d53f0045ce0365ce0045ce04272501003904103f6910429c550d04257053303f50c7605aa00b59500a03e73600655b00458c55a73704551604688704204450c0185386f004455b6ad01383a001641014037513),(0x61000,1,0x104a040a8703c50c55902850e01d55b5f9039581010039a8704650c04e03904650c0240495aa0067e700253800a03e73603a6157e673699e78d62b01a53879901079953800b048037002741),(0x78c80,1,0x104d75d01082007250b526a5c80a07000703553400b06f007567848597a8c00788f54400552c78d00c06e01858450f6f006d55b6ad01383a001538)],[(0x64c00,1,0x1011040013a9403f013a8f63101154359c78d01b9566a060650b9c803a58157079773503803c00753358100456600b5327a8513),(0x6d000,1,0x100d63400c53903f04a00255c6da01353900803f0500410418860135f904b6a060699e78d01b95604a00e01200956604904e04c595a8b5660040027a8511),(0x74840,1,0x100b03956705e00353405e0625aa00b06403600150b56692106106005b50d00d5660416a96d269e5c9aa769f50f00d00000b50f),(0x7d080,1,0x100703c81f69e02803c80284881f80802805903605950b02898a59700d02400e58100600854358501e99a53803305b50c),(0x68840,1,0x197f54804e06706703c5ee64d06604b50d04b55b51806680297104d02d5ee00702a5aa04700d9a8000513),(0x5d0c0,1,0x150b01153f01054a04a04a0679c550d06700803f50b86c59501103904061503c59403e736002927),(0x5d040,1,0x10038c30665aa04b00e05b69104a50b05355900c59684f0030480366ee05000004700b511),(0x55040,1,0x104a9c550d04b05e00359401004d7e604d50b67400654204a00b0560100480365730376af),(0x7d480,1,0x100707100d5c884e01103204b04b98d01b5fa00600c07669e5c906e04850c),(0x74c80,1,0x1a8c04e04a01703c53667478d00401865a01004759501456a),(0x70800,1,0x17e701c01c01353965984f00300a00d00452d00e00700400a511),(0x7c800,1,0x1542955a9200803600c539661007029005a9d734),(0x5d080,1,0x180800488f05902804d03605975d5ce05b58100405b50d),(0x75480,1,0x104b05666100c07566260600d8dd03b01b05b57b88e),(0x7d0c0,1,0x104a5bc6616da00c035538a9e03e73688e),(0x79400,1,0x104305383a03b05603b0145fa00aadd50f)],[(0x79480,1,0x100703605304050d00306405300473505000404050f),(0x74800,1,0x199e78d62b01a53802a56a),(0x79500,1,0x100704b54405304b04b03605b50c84888e),(0x78800,1,0x101101679901079953883a),(0x74c00,1,0x100c03800655b00458c00400e5c9),(0x7c840,1,0x104b84f00702a5ae66063a),(0x550c0,1,0x1a8c88f04756600159e),(64,0x10022001e0015002600180020001d0013001c000f001900160017002500140012000c001f0011000e000d00240010001b000a00230021001a000b,0x1a8604b00700e6617a850d04a8446617a897601484466100d56797096f84196e8bd79004b003a8b56605b59584000205b50c83fa7d04b01005056600784f66100d04873505354466a01002356678f6ed8bb00d58400589a5ae00d58400589a00b6b700a02a50f7e783a5a300a66200c0025380037345a25c359556283c5ad59156663400955b54750d6af)]])

def d560 : DomainData := ((0xff00ffaaffaaff,7),(545,0),(127,1),[[37,86,25,243,425,181,93,424,423]],[])

def d561 : DomainData := ((0xff00fff0fff0ff,8),(545,0),(127,1),[[75,35,235,207,422,427,242,397,237,240,352,424,0x418da6,209,0x6089a6,426],[421,423,37]],[])

def d562 : DomainData := ((0xfff0ffff0f0f0f0,8),(545,7),(127,0x10006),[[356,422,352,235,209,0x618da6,183,0x718da6,44,237,0x418da6,0x6185a6,0x4185a6,240,0x418164,0x418560],[196,243,251,250,0x510018da6,0x510018560,0x518164,0x518da6,0x518560,254,103,0x618164,0x618560,0x708218164,0x708218da6,0x708218560],[0x718164,0x718560,35,0x708da6,0x508da6,194,0x608da6,0x408da6,0x4085a6,0x6085a6,0x600da6,98,0x400da6,0x6005a6,0x4005a6,0x700da6],[0x500da6,80,239,0x7185a6,0x5185a6,0x6016185a6,0x7205a6,0x6014185a6,249,0x5100185a6,97,0x7089a6,0x5089a6,0x6089a6,0x5004eb,0x4089a6],[45,0x6009a6,0x4009a6,0x7009a6,0x5108fa,0x60fc62,0x5100009a6,0x5088ef,0x5009a6,252,0x410164,0x7005a6,0x5085a6,0x6016085a6,0x408560,0x7085a6],[0x5005a6,0x7001a6,0x5001a6,0x4001a6]],[[(0x78c40,1,0x159a01400771354400b5cb01692c03b00f00969703659a01403757700c577),(0x74c40,1,0x15a500b0035c800700e58c01659a004577003012606),(0x60c80,1,0x184d53900c0326d850d5ce04c80104a003022511),(0x71440,1,0x100654400b04a0195f602597c048047019581004019581),(0x70400,1,0x159a98b71354401601100959598067550f),(0x750c0,1,0x17a302802c58c00701c79651702952b),(64,0x1000500020003000000010004,0x105605502500ca965e668e58ca96034839003009035751016a9c54700305201500702552b6b504568e02555179653e5296da01904050c03f50b01a52b03a6035d101c0100036ef93100303501000701360368e02ea96839713a960260006e400679560355971368e00d0236ae85001253857d68e01d01253800701901060950f824)]])

def d563 : DomainData := ((0x33f333f333f333f3,8),(552,5),(127,0x10004),[[273,168,417,216,440,214,255,275,6,423,258,355,204,438,46,170],[358,433,435,432,434,249,169,16,0x608911,0x6088a8,0x5089a1,0x6088aa,0x600410,0x6089a1,0x6089b8,0x508da1],[171,0x410db8,234,215,0x6089b6,0x70fcff,0x6089b0,248,0x6089b3,0x6089b2,257,0x7082089a1,0x5089b0,0x5082089b0,210,73],[0x611010db8,0x410e089b8,0x710e089a1,0x510e089a1,0x600502,0x721a10e089b8,0x7188108d6,0x5116089a1,349,439,37,0x708da1,0x5084cc,0x6085b7,256,0x7085a1],[253,0x6085a1,0x7085a7,0x5005a1,0x610db8,172,0x510da7,0x6115085a1,0x4005a1,0x6005b0,53,104,0x4085b8,0x5085a1,0x4085a1,0x7196085b8],[0x4001b8,0x6001a1,0x7001a1,0x4001a1,0x500da1,0x700da1,0x7005a1,0x707db0,0x400db8,0x600db8,0x5001a1]],[[(0x6cc80,1,0x1565009776890a9700492b7767396b955777677669a04403102504804a890a1404950b5cf04602a65901604202a00d8a304104003f02203e04250d03c03b00300a00203a89a),(0x790c0,1,0x19ad50e77677604c50e8939b802652c0505ba04104003f02203e04250d02504a03902466a04a60e66a03951602204755a0490526816f304567550f),(0x65080,1,0x104152c92a05591f630ad450e01604400a00d8a304104003f02203e04250d02d050022706050ace63004551666a05250b70687592a04d00704200804b50f),(0x69040,1,0x150e03a5ec7765c70360395166a96300360350235315c701973450b03355a02058252002e50e02e63001d00b02aacc5a0),(64,0x10001000200000003,0x103155400405b00e73466060e73905300463000e5d90177b603177660a02655aab559f52903105004202d05002270656b7560077345d101053b007008005018ace02260e0180075d963950e01f01e01800857300801750fa9153b93e)]])

def d564 : DomainData := ((0x50ff50ff50ff50ff,8),(557,0),(127,1),[[4,37,235,282,423,279,243,208,131,0x60016d,245]],[])

def d565 : DomainData := ((0xa0a0ffffa0a0ffff,8),(557,0),(127,1),[[204,152,463,46,414,373,410]],[])

def d566 : DomainData := ((0xaaff00ffaaff00ff,8),(557,13),(127,0x1000c),[[152,306,156,419,5,375,181,205,426,425,424,211,237,29,241,0x708498],[207,239,206,421,212,37,423,210,208,248,0x710097,243,0x71090b,0x708893,296,249],[252,0x7085a3,147,151,0x700498,267,154,245,149,0x60849c,139,0x5088ef,0x408893,0x60850b,0x7088f5,0x700097],[0x7088cd,0x510da7,0x7085a7,41,0x408498,0x70009c]],[[(0x4d425440,1,0x100902701b98200e51b56b02f0205167388e960d02f02151201e51002851201756502967501d53101a02f02002f00951651b0305717fe02000a51200751000e67893a02b51001502402a50f),(0x68ca5440,1,0x100a01c59603077a6bb01a51601a59400a7bc02065553e),(0x5d0e5440,1,0x102870101050e6bb02d01051b53e56b77a),(0x65440,0x1000200010000,0x199e77a00a6bb02156b01851000902177a5d902457300700250e50d52a6d202160d01a0090005f702556b00a02a68402268350e59400aa9c02553102a5a501a02801556b5be62200a59b5a599e01760353668301100956956402e56b0109258db57352b01e50d01a54859b01202a6095f9a32),(0x6cc00,1,0x10185160095be018647024516ac950e00f5315485a601701073700f01d02001658f50b69200658f50b02059d00f6c301656b50e0217185a600a59b01556981e00a01e68401b6d101001b5b701c00a01d59c55901558f01558fa92011aa7790513),(0x690c0,1,0x1006ac001a5940155be5e100302b01c59b02559402f02002758001753801653803601a006abf54802c0367bc58002552101902b50e03501800302b00373100602559c01202074403459c5906937bc02065501269366b61c61953e),(0x5d500,1,0x100361aabd02dad0521abdabd00302b00389102d02b73173152173853e0186bb70102b50e02d02b6bb51b53e02d60d51b02f03260d02f02151202a51053e53e),(0x7d500,1,0x1028018aa177a0189910108b482273173102d01052173853e01852102177a5d951000792556b00c925),(0x65040,1,0x15d902457357202500301b0075e001c59601c00a01759c01859b00300a01359401269366b53250b50d01592502b015538),(0x790c0,1,0x1580ad09720255e00189910108b46bb03400f03700f02000901853156b01858f016538),(0x55500,1,0x17305de6d202160d02801c0255940205e400781e02802f656017510017538015538),(0x65000,1,0x169255f6920097bc69200f5f601000902701b55f01e00600001850f02553e),(64,0x100070006000a0009000500030008000b0004,0x15620075315de01a59401b53e5d90245735b700900f0005de54550b54860f02b00a77a0160257e30005de50b5960060189910108b401002856b00a02a6840076030090170005de6b571101355f00656b011013894006028a2d01151051356a6b402900a6038d59250086e350c5bb6e3a31)]])

def d567 : DomainData := ((0xb3b3b3b3b3b3b3b3,8),(570,0),(127,1),[[216,309,465,255,417,439,371]],[])

def d568 : DomainData := ((0xccff00ffccff00ff,7),(570,0),(127,1),[[34,210,423,277,0x500515,164,206]],[])

def d569 : DomainData := ((0xf000fffff000ffff,8),(570,0),(127,1),[[147,214,60,491,414,6,219,407,408]],[])

def d570 : DomainData := ((0xf333f333f333f333,8),(570,0),(127,1),[[35,216,46,37,275,136,492,253,53,168,0x6085ae,417,440,214,439,430],[0x6089b7,267,104,0x60850b,0x5085b8,148,0x4081085a1]],[])

def d571 : DomainData := ((0xfcfcf0f0fcfcf0f0,9),(570,0),(127,1),[[2,285,304,209,189,491,152,497,422,0x5109e5,485,15,334,0x5089e5,329,385],[0x710deb,53,224]],[])

def d572 : DomainData := ((0xff11ff11ff11ff11,7),(570,0),(127,1),[[35,46,0x40842e,0x60042e,287,169,104,59,310]],[])

def d573 : DomainData := ((0xff333333ff333333,8),(570,4),(127,0x10003),[[273,168,216,417,440,214,255,275,349,6,439,506,258,355,204,438],[46,170,358,433,435,430,432,434,0x608911,0x6088a8,203,53,268,0x5089a1,0x6089a1,0x70fcff],[0x6089b0,287,256,253,33,0x6089b3,267,0x6089b2,104,37,0x7182089a1,0x5084ff,0x600502,124,0x7103182089a1,0x40050c],[0x7082089a1,262,0x5082088a8,0x5089b0,0x5082089b0,0x611010db8,0x5116089a1,0x510e089a1,0x6089b8,0x508da1,0x4085b8,0x708da1,171,0x5085a1,0x4085a1,0x7085a1],[0x410db8,0x6085a1,0x5085b8,0x5100d6,0x610db8,172,0x5084cc,0x6085b7,0x6085ae,0x7196085b8,0x5112084d8,77,0x407ca8,0x7188108d6,0x6115085a1,0x7082084d5],[0x708208566,0x4081085a1,0x710210f10db8,0x6005b0,169,0x500da1,0x700da1,0x4005b7,0x5005a1,0x7005a1,0x4005a1,0x7085fa,16,0x4001b8,0x6001a1,0x4001a1],[0x7001a1,0x707db0,0x600f07dae,0x400db8,0x600db8,269,0x5001a1]],[[(0x78c80,1,0x102504450b04ba1504250b02e01d68c01955a0557aa50d51804802e51674304004904a50b05064f50d04a50e04f04350e04f55e0500430485516d903e04f51603c50b04e69a04e52104d04c03c64f0227df046513),(0x68c40,1,0x102600c6ae6a501d01f55468202368201d02f0396a97a70345da6030205800320315e102701c7b701e02800b50f),(0x71480,1,0x10255200307315c68910485a803054301d5a802505a00a026054623),(64,0x1000200000001,0x102650e0485a856b01da8b06656e02c0096ae6c204802e004a1302c01d00e56b00705c60304000c05e043543027016731019044044aa603ca1356305e01f00952d55b00552d01852a50b5145540465d60065e101651d01903000601d02e55463002c0260460456ae04050e00e0430430097b704050b02c02960304056b6d900752d01253ba9500857d53b783)]])

def d574 : DomainData := ((0xff44ff44ff44ff44,8),(574,9),(127,0x10008),[[317,370,452,2,60,277,278,0x418dc4,176,0x718d72,0x718dc4,184,0x710915,0x710916,193,35],[17,0x71093d,0x710310915,202,0x40843c,0x718318dc4,0x41093d,25,0x708318d72,197,200,0x60043c,0x508310915,0x508310916,0x50893d,0x510318dc4],[0x510318d72,0x60893d,0x70890893d,0x508318dc4,0x710914,1,0x500d08318dc4,0x500710916,0x500b18d72,0x5000b0,0x708b18dc4,0x508b18dc4,0x500508b18dc4,0x70843c,0x708915,0x708916],[0x700d72,0x710dc4,0x410dc4,0x50853d,0x510300d72,0x510310dc4,0x60853d,140,0x50830843c,0x510d10310dc4,0x5183195001c4,0x70890853d,0x508310dc4,0x708914,0x500d08310dc4,0x400889],[0x400d72,0x7197001c4,0x708b10dc4,0x508b10dc4,0x500508b10dc4,0x50043c,0x500915,0x500916,0x508d72,0x508dc4,279,0x608dc4,0x40853d,0x400d08dc4,0x400508d72,0x708908dc4],[0x508908dc4,0x5115001c4,0x70013d,0x508a08dc4,49,0x508972,0x5089c4,0x6089c4,311,0x508811,0x7089089c4,0x5089089c4,0x610508972,0x7004c1,0x600515,0x608972],[0x608811,0x508e089c4,0x6108c5,0x508a089c4,0x508a088b0,0x708a089c4,0x708a0893d,0x7009c4,0x5009c4,0x40093d,0x400972,0x60093d,276,0x5008b0,0x507d72,137],[0x7001c4,0x6085c4,0x7085c4,0x4085c4,0x407d72,0x5005c4,0x5080085c4,0x5001c4,0x70800853d,0x607d72,0x5085c4,0x4001c4,0x508b001c4,0x5089085c4,0x510d001c4,0x5082085c4],[0x710e0853d,0x710e085c4,0x70853d,0x707d72,0x5083085c4,0x708b0853d,0x7004c5,201,199,0x7009005c4,0x5015001c4,0x700d001c4,0x701607d72,127]],[[(0x6c800,1,0x15cc5ef03a61a0465cc76802553166aa1401a04761902d58f0337e502c03a01c03003f50d7e500f9275cc61a88601a61903300f5f703a01a66a5e456f01203a5f492c02558f03500600f5f7),(0x6c400,1,0x15cb54065500b53e5cb01053402c9a25436d302065583700458f98f55b5cb53e02953c02a65501a61997c6765f701a89001b58f00358f01a01300301458f837),(0x55040,1,0x154a00705553997353f0045850030708b007255b003a8f00853400807000353e55f5d95d900307050b63406d00706c07050e55b06c53963400407107006c50b5d95d906c07050b71153e),(0x550c0,1,0x17dd59707c54a08900705609002508650c04a00305250f08e08908850b08e08603600705850d60003905b02c5217de04b9d6028a1f0030580195c973f077511),(0x51440,1,0x10577de06c61a05750b05700806d06c00b8b053455b06c53956984300b06c53e5345d95d906c54097353e),(0x68c40,1,0x106205a5970620665970630070635f805b06506760e06502453906200606058f059837),(0x64c00,1,0x104e04b04b61a04b9d6028a1f01c0480480005b104e04b85901301a01300301954700600f5f7),(0x7cc80,1,0x107608b01d0887aa08a08560000408708908850b03600705850d58555b00b07208273a),(64,0x100030007000400020005000600000001,0x107c54a01d00704e05609004804808650d04a01a02550f04a0525c955800405501a05450c01355b0396195bc0075be54501d07400e59708203903608255b03966c07d6b700b06f03601950f0040139cf01058f07108005b01c03601c53663400b07a03373a07800601950f07907904f00469756b55b00b04c00b7c261b05804a53805f06004d06002561a05804a53805c05853805a05805700f5385ad711511)]])

def d575 : DomainData := ((0xffffc0c0ffffc0c0,9),(583,2),(127,0x10001),[[387,324,189,330,280,318,388,457,485,306,285,537,307,478,0x418d83,156],[4,164,0x410d84,334,0x718d83,185,236,34,0x710d84,23,0x719219,15,242,0x708480,0x511310d84,0x708498],[0x519719219,254,93,0x518318d83,0x518319508984,151,0x510310d84,245,97,248,0x708916,234,0x718de7,241,181,0x5084ec],[203,0x721a10a19,75,0x510d83,128,0x508d84,152,0x610d83,0x608d84,0x720210d83,0x718208d84,0x5089e5,0x508984,0x510e19,117,360],[0x508583,0x508108984,0x70fd83,0x510983,332,253,0x508584,0x50853e,278,0x5085e5,487,0x701510983,0x701508584,0x610983,0x701610983,0x6109c9],[0x60853e,0x6085e5,506,0x608584,0x610a19,0x7016109c9,0x6084bd,0x701608584,36,0x701a10a19,0x717d83]],[[(0x6c800,1,0x101d0346a403202f5c9017030ae102200352d02902202902201f62f0220025c900f0230220210170220270220277567330037330030166af),(64,0x10000,0x1a8800e04b010abc00673505704803692605c05101355e05a051569abd6ad01f05605578400504f03403605193e0485be0240349260485be02173504704704f03002204500302997a04903403603293e03450d03450d00d03403f50c00f04060b85b03403b5c90289cc02872554a025aca78453a5c90027db65f0128cf012559003932002751008511)]])

def d576 : DomainData := ((0x33ff33ff33ff33ff,8),(585,0),(127,1),[[563]],[])

def d577 : DomainData := ((0x5555ffff5555ffff,9),(585,0),(127,1),[[365,204,419,0x6109c8,235,280,418,0x5084cc,456,452,129,208,409,449,128,0x6085c4],[23,176,175,446,367,447,453,448,0x710dbe,0x61096f,0x6115085a2]],[])

def d578 : DomainData := ((0x55ff55ff55ff55ff,9),(585,0),(127,1),[[127,365,131,423,235,290,418,130,408,0x6109ca,458,0x70fdae,449,0x6085c4,208,430],[0x6115085a2,129,452,448,0x70fca8,106,0x710dbe,0x610983,0x610998,0x6085ae,0x701610983,176,446,447,453,564],[0x717e34,276]],[])

def d579 : DomainData := ((0x7777777777777777,9),(585,0),(127,1),[[365,127,235,204,129,291,37,0x7082084d5,418,0x7016109cb,0x5084cc,0x6085c4,176,460,0x508210970,459],[0x5082109cc,449,0x5109cc,6,0x6109cc,0x6115085a2,446,447,452,448,368,0x6085a2,239,276,84,0x710dbe],[0x610970,0x701610970,0x7085a1,133]],[])

def d580 : DomainData := ((0xdddddddddddddddd,9),(585,3),(127,0x10002),[[489,418,446,455,280,388,453,447,485,365,449,448,0x518de9,0x6185a2,420,0x718de9],[0x5109c5,0x5109bf,0x5109e5,0x5109c7,0x618de9,0x50856d,0x4085c5,0x7085c5,178,0x5109c1,0x5109c0,0x511518de9,0x511518d8b,0x511618de9,0x500984,0x508d0856d],[0x5108be,0x5009a4,0x5091109c7,0x5091109bf,0x5191009c7,0x5117195109be,0x5092109c5,0x5084b2,0x511519310dbe,0x509008584,0x6084b2,0x519a18118de9,0x519a18118d8b,0x5091109c5,0x5116101109bf,0x5116101109c7],[0x6181191009c7,0x6101109e5,0x7195109be,0x5190109c5,0x7191109bf,0x510c085c5,0x6109c5,0x5085c7,0x519310dbe,0x5193109bf,0x408584,0x6085c7,0x618118de9,0x508da2,0x618118d8b,0x610de9],[0x6101109c5,0x410de9,0x7109bf,0x6089c2,0x6109e9,0x4109e9,0x6101109bf,0x6101109c7,0x6101109c0,0x6101109c1,0x7109c5,0x7109e5,0x7109c7,450,0x418de9,0x70856d],[192,0x7109c1,0x7109c0,0x518318de9,0x6089a4,0x5103109c5,188,0x5109e9,0x4109c5,0x7109e9,0x5103109c7,0x5103109bf,0x5103109c0,0x5103109c1,0x5103109e5,0x7197109be],[0x7192109c5,0x40856d,0x508de9,0x508d8b,0x708de9,0x5009c7,0x50056d,190,0x7009af,220,34,0x5009bf,0x5115109e9,0x509310dbe,0x5092085a2,0x5090109c5],[0x509108584,0x5093109bf,0x5117109e9,0x5091085c7,0x5116109e9,0x5091101bf,0x5085e5,0x4109e5,0x6109e5,0x510d009c7,0x511518a109bf,0x508606,0x51161098b,0x509208584,0x5114109e9,0x5009c2],[0x5092085c7,0x610d009c7,0x5093101bf,0x6085e5,0x710dbe,0x6085a2,0x510118,0x508584,0x5085c1,0x5085c0,0x4005c1,0x5005c0,0x6005c0,0x7005c1,0x518a109bf,0x5192109e9],[0x51921098b,0x5190109e9,0x510e085c7,0x610d085c7,0x7192109e9,0x510e085e5,0x61098b,0x710118,0x608584,0x6085c1,0x6085c0,0x610d085a2]],[[(0x74840,1,0x101d01b01404904803904704604504104003c0487c003e02d01803d03c03603b57502a03952103603500f9c150c56301b0298e303181b6d302202d02202c02b65502a0295c7028655ac701f01b01202150f0140040158bfaa4513),(0x55040,1,0x106e06907a6c208052007207f07007806907406651107b06b06b07a6c26c207407e52007d50b56307207107007006c06650f06906606a069008065511),(64,0x100010000,0x18c909809e09258c05904503952003c099a1401409908709704408389a09809309258c09809309258c88804503a07e03952109107e52007d50b03c08892001408808708605707689a00c51d5c305505306406303c0625e405701454405e05604f50f04500301204f00404b04d51100853b007513001896)]])

def d581 : DomainData := ((0xf0fff0fff0fff0ff,9),(588,3),(127,0x10002),[[499,497,561,365,332,331,491,330,463,329,304,323,309,0x518df3,422,419],[128,205,325,0x718df3,245,424,0x50856d,209,423,37,53,0x618df3,152,482,433,313],[464,207,206,0x511518df3,0x61099b,0x511618df3,186,0x508930,0x5009d0,0x521608df3,0x508d0856d,0x5109d0,0x5199217185f3,208,36,210],[35,0x529b20e08df3,0x5193101d0,0x519b00d18df3,0x701121608df3,0x7009109d0,0x5217185f3,425,0x7217185f3,4,0x708480,0x708498,0x700d18df3,0x7185f3,0x61095c,0x6084e0],[348,224,0x508df3,411,256,0x708df3,272,0x50056d,0x5089cf,0x5089f1,0x608df3,0x5117185f3,68,0x720e08df3,0x7101d0,0x5114089f3],[0x50052d,0x5116089f3,0x70056d,242,0x408df3,0x7117185f3,248,0x720c08df3,0x7116089f3,0x70052d,215,0x7114089f3,421,0x710deb,0x70896d,0x510da7],[0x510da5,308,249,0x5017185f3,0x720e18df3,0x720f10df3,0x4103185f3,301,492,483,294,0x6103185f3,493,0x7103185f3,0x708549,0x720c085f3],[0x5113185f3,0x7113185f3,0x720c089f3,0x720e089f3,0x40016d,0x720e085f3,0x4089f3,0x4085f3,195,0x6085f3,0x6089f3,0x7089f3,279,0x5089f3,0x5085f1,0x50016d],[257,0x7015089f3,0x700d0016d,0x710df3,0x410df3,0x418df3,194,0x700d089f3,240,183,0x60016d,104,0x70016d,0x5017089f3,0x500f089f3]],[[(0x6cc80,1,0x100f05f00c0510060195b80180090195b88c805100606d0710176da011ae806950f05100606f0195b806d01c05105f57d06c06b017ab20095ab00903a0680398cf04002e56a00806300c6c206250e06003e03c02e5d606105eaa102e51301803d5c9),(0x74c40,1,0x100600dac60256b902401504402d81b03f01702e03750f01b03201503e03c02d81b03901c01002e03751102e6a402c7220229c66a40370116830358e301066ead601756a01101c0167dd00f513),(64,0x100000001,0x17148c802502902307906c02577102900f06950c01379a65a01108c07b73a01c03301202307906ba9c00307d08a01e50c00602308108101405d08b08a08908905a5d608700f08001e51179a65a01301107dac350f06d03301202307d06f56b07900507401d50f51d00b9dd01705d02656000901205105905802e05266e04599d01001fab000985901950c05101b9d902e04766e04b04601c04969001e51300953b005606a31)]])

def d582 : DomainData := ((0xffffccccffffcccc,9),(591,0),(127,1),[[575]],[])

def blockr0 : List Nat := [539,544,536,514,498,582,511,577,581,578,503,501,490,579,580,324]

def blockr1 : List Nat := [509,204,400,399,217,523,510,515,418,446,485,411,332,178,290,508]

def blockr2 : List Nat := [306,334,307,328,5,236,0,318,3,0x400df5,402,166,235,97,60,4]

def blockr3 : List Nat := [35,37,0x510990,426,331,419,491,0x5084b2,0x6084d9,422,505,188,0x71854c,280,504,494]

def blockr4 : List Nat := [495,477,401,396,436,403,500,478,429,0x5109ee,1,0x72121f,0x518d90,56,75,11]

def blockr5 : List Nat := [0x5109ad,0x610d91,325,216,0x718df2,114,165,0x6085b4,329,526,535,534,454,513,486,456]

def blockr6 : List Nat := [512,499,488,458,389,502,460,489,479,330,304,0x508dc6,323,321,309,208]

def blockr7 : List Nat := [0x5088d8,0x518e02,0x518e16,0x4108d6,0x510e09,0x518df7,0x510935,2,0x6109fe,0x5112084d8,0x6109c8,0x5216109f7,64,34,0x610df8,0x618118df7]

def blockr8 : List Nat := [161,0x5110000d8,0x718616,0x5116085c6,0x6109e8,0x6109ca,0x6109f5,0x6109f7,0x6109cc,0x501610a02,0x5016109f7,308,0x6109ff,0x6016109ff,0x508530,0x508548]

def blockr9 : List Nat := [0x508549,0x708530,0x708549,0x7102109f5,0x6109e6,0x408530,0x4109e8,0x5112109f7,0x608530,379,0x710df0,0x4089f5,315,0x708c089f5,0x5089f7,0x510010daf]

def blockr10 : List Nat := [317,0x700d089f7,0x4089088d8,0x508933,0x7089088d8,0x708d089f7,0x608933,0x70013d,180,0x518009212,0x510010dae,0x6089f7,0x5116005c6,320,0x708e089f7,0x60853b]

def blockr11 : List Nat := [0x600933,0x7005f5,0x7005f7,286,521,0x518dfc,0x5109c6,0x418d9c,354,0x608440,0x4084d8,0x51911120b,316,0x6084d8,0x4004d8,22]

def blockr12 : List Nat := [0x51094b,132,167,0x4000d8,0x400df6,0x518000dff,0x510a0e,0x7080109e8,154,110,0x700a05,359,561,0x5109f5,0x5109f7,0x5085c6]

def blockr13 : List Nat := [0x5109cc,0x50853e,423,0x5192109f7,0x510e085c6,0x5109e6,0x6089f3,0x4089f3,0x7000d8,522,0x6085c6,0x7185f3,0x610996,0x6084b2,0x418632,0x51911120c]

def blockr14 : List Nat := [0x610a09,115,0x510a31,0x610a0f,0x60853e,0x510a0d,0x6109b9,0x408985,0x41922b,0x5101e8,525,441,0x410daf,0x6084bd,10,0x508a16]

def blockr15 : List Nat := [205,507,0x409212,0x410dae,0x608985,0x6005c6,0x5182089f7,0x5102005c6,0x518208933,0x7111182089f7,0x608a16,541,0x719246,540,524,405]

def blockr16 : List Nat := [542,394,0x42120d,0x6088cc,249,0x5084cc,243,0x610990,0x5084ec,0x719219,190,0x720a0b,0x518320a0b,13,0x710def,0x710deb]

def blockr17 : List Nat := [0x619b20a0b,0x71921a,0x518df2,0x518df5,0x5088be,0x510a0b,0x518020a1c,0x6111084cc,0x621d18020a1c,0x50893f,0x619910a0b,0x5000ec,0x420a1c,0x5215185f2,0x619820a1c,209]

def blockr18 : List Nat := [0x621d19020a1c,0x519110d81,0x6108b2,0x519020a1c,0x510d81,319,0x7084cc,0x61120b,237,0x619b10a0b,0x519210981,242,0x510981,0x710a0b,0x610981,385]

def blockr19 : List Nat := [0x520a20,0x71922e,0x7108da,0x718d85,0x510e0d,0x710dbf,0x510d95,0x510e20,0x510dea,0x619910e0d,0x619910e20,0x510310dbf,0x510d90,0x621d19510a0d,0x510d0893e,0x6088b2]

def blockr20 : List Nat := [0x519511220,0x719215,0x619110e20,207,0x519510a0d,0x519510a20,0x5217185f2,0x4009a6,0x410dbf,283,0x50893e,0x418d98,82,0x61121c,0x608da2,0x40161121c]

def blockr21 : List Nat := [0x52140161121c,0x619910a1c,0x6115085a2,0x621c01510a1c,0x51120b,0x710dbe,0x610a1c,0x510a1c,0x5085a2,0x401510a1c,0x400a1c,0x700a1c,0x710dc1,406,0x508e31,0x508d95]

def blockr22 : List Nat := [0x400e0b,0x5109ff,0x508d85,0x508d90,189,0x6088ec,0x511410995,0x6113084cc,0x511410990,0x508df9,0x5192109ff,0x511610995,0x511718585,0x511610990,0x6111084ec,0x7102109ff]

def blockr23 : List Nat := [0x41120b,0x708440,0x708310a0b,245,0x511510995,0x508d92,0x608556,0x408110a0b,0x4081084cc,0x518300a0b,0x708e31,0x710e06,0x619800e0b,0x719210,0x719222,0x61120c]

def blockr24 : List Nat := [0x61120d,0x5109ea,0x5109f8,0x60161120b,0x619a20a20,0x410995,0x619b10a0c,0x619b10a0d,0x410990,397,186,246,0x610995,0x619910a0c,0x619910a0d,0x718585]

def blockr25 : List Nat := [0x5192109ea,0x61098a,0x501718585,0x520321a10a46,0x710318585,0x720e08985,0x621d19300a0c,0x621d19300a0d,239,95,0x508595,0x6085a6,0x710e1120c,0x719219910a0c,339,0x619908a0d]

def blockr26 : List Nat := [0x400990,0x619b00a0c,0x619b00a0d,0x510310dc0,0x510e1120d,0x508590,0x711310e1120c,0x700590,338,0x700152,0x708e1120c,0x708e1120d,398,336,0x619a21220,30]

def blockr27 : List Nat := [0x710990,0x4084b2,0x6085a2,562,0x51120c,0x41120c,0x510a20,0x710a0c,0x710a0d,0x708010990,0x708310a0c,0x708310a0d,0x708010995,0x510995,421,0x51098a]

def blockr28 : List Nat := [0x610d085a2,0x710995,0x510d10995,0x7085a3,0x70860c,0x7085aa,0x708f0860c,424,520,0x510a0c,0x6109ea,0x701510a20,0x721a10a46,0x408110a0c,0x408110a0d,0x708210995]

def blockr29 : List Nat := [0x70821098a,0x5112109f5,0x710d10a0b,0x400995,0x721a08a22,0x721a08a23,0x518300a0c,0x518300a0d,0x700a0d,0x719223,0x510f19223,0x710dc0,0x5089f5,0x5085ea,0x70098a,0x70860b]

def blockr30 : List Nat := [0x511319223,0x70858a,0x60180060b,0x400595,0x60180060c,0x60180060d,0x400590,0x40058a,0x50100060c,0x50100060d,0x719234,310,0x5192109f5,279,104,0x7080085e5]

def blockr31 : List Nat := [281,552,480,545,553,546,496,214,0x518e22,218,53,0x510da9,0x519a10e0b,0x4009eb,0x5100d6,0x7100d6]

def blockr32 : List Nat := [0x6084da,0x4193100d6,0x7188108d6,0x410dbe,0x51121a,0x5181e0,0x520810de0,463,293,0x511220,0x720621,0x720629,0x5108bd,0x629111220,0x5109ef,0x508930]

def blockr33 : List Nat := [0x5089ef,0x421b20621,0x421b20629,0x511236,0x508e16,0x508e22,0x5089cf,0x510996,0x718621,0x720c19221,0x410de0,0x419221,0x618621,0x510dd5,0x518621,0x518629]

def blockr34 : List Nat := [0x5101e0,374,184,0x700616,0x708d10990,282,0x7089101e0,0x708d18621,0x7101e0,0x718629,0x718617,0x510da7,0x720c19229,0x718810de0,0x419229,0x518d95]

def blockr35 : List Nat := [0x501010de0,0x601419221,0x601419229,0x508995,0x708010de0,0x700995,0x708019221,0x708019229,0x708a16,352,0x700990,493,483,294,128,0x7089f5]

def blockr36 : List Nat := [0x700119,0x70898e,0x5085e5,0x50856a,362,0x510f108da,0x7192084da,0x7190004da,0x608da6,0x7181e8,0x6089ca,0x710211212,0x718208dae,0x5109e8,0x608932,335]

def blockr37 : List Nat := [0x508985,0x718208daf,0x610d9c,0x6009eb,0x5084da,0x4004da,0x710dcf,492,0x5085ef,0x6101109e8,0x608daf,0x611212,0x608dae,430,455,427]

def blockr38 : List Nat := [378,0x4085f0,0x51862a,0x40011a,551,0x5109e5,416,0x6089ff,0x6110109ff,230,0x5192089ff,36,0x6192089ff,0x60856a,0x4085e5,0x6085e5]

def blockr39 : List Nat := [0x6089f5,0x708e089f5,263,482,0x6109a0,452,574,557,0x5085c4,0x5182089f5,0x510a2d,0x5101b9,0x508606,0x518208981,0x708d101b9,0x7089085e5]

def blockr40 : List Nat := [0x7005fb,0x518227,0x708593,0x700d08981,0x7085fb,447,453,431,448,449,428,0x5085af,0x6085af,213,376,469]

def blockr41 : List Nat := [0x5084d5,0x6084d5,439,349,74,386,0x510949,285,70,408,538,566,558,0x610a1a,77,0x618df2]

def blockr42 : List Nat := [0x6109fd,0x6085b7,0x60853f,0x7016109fd,0x6084be,543,0x518dff,0x518e45,409,573,413,412,410,0x518e44,565,0x51099d]

def blockr43 : List Nat := [425,0x61099d,0x61099c,0x61099a,0x5196109fe,0x519610a36,0x610e1f,0x610e3d,549,457,0x518e3b,0x7009a9,0x5109cf,0x708210e3d,0x521610a02,0x619210e3d]

def blockr44 : List Nat := [0x519210e1f,0x501d19210e1f,0x409210e3d,0x511518e45,0x61099b,0x51099b,0x7116109fd,355,0x410999,292,0x508e36,0x5216109ff,0x519921718645,0x610999,0x610998,360]

def blockr45 : List Nat := [0x519921610a44,0x7082084d9,137,0x400e1f,438,0x518e10,0x51099c,0x618118e10,0x6109c9,0x519000e1f,0x6085b6,0x610c005b6,0x709000e1f,0x4005b6,0x518d81,0x600c001b6]

def blockr46 : List Nat := [0x5216109dd,0x510a1f,0x710a1f,0x410a3d,0x510a3d,564,0x50853d,0x519000a3d,0x618118e16,0x7085a8,0x521718645,0x610a36,0x610a3d,0x610a41,0x521610a44,0x601910a1f]

def blockr47 : List Nat := [0x501910a1f,0x529b01b18645,0x701a10a36,0x701a10a3d,0x701a10a41,0x520301a10a41,0x701b18614,0x718614,0x4185a6,0x710110a1f,0x6085c4,0x710210a3d,0x710210a41,130,149,0x708210a3d]

def blockr48 : List Nat := [0x408110a1f,0x60853d,0x619000a3d,0x519300a1f,0x521610981,506,0x6101109e5,0x700a1f,0x400a3d,0x518300a1f,0x518000a3d,0x708f00a1f,0x618118e44,0x701e18118e45,0x7109ad,0x70061f]

def blockr49 : List Nat := [0x40061f,0x618118d81,547,0x5005c1,65,0x60899d,0x6005c1,0x60100063d,311,0x50130061f,568,532,0x5015089b7,32,0x5089b7,0x510d088be]

def blockr50 : List Nat := [0x510d0893f,33,0x508613,0x7009b7,0x618e2b,0x708dfd,0x701908e36,275,0x500f08dfd,0x4085b7,0x5116109fe,0x5010001b7,0x7096109ff,117,0x701a10a46,14]

def blockr51 : List Nat := [58,41,0x7085a7,0x508981,122,0x50854a,0x6089fd,0x608a36,0x5182089fd,49,0x608981,0x5085fe,537,0x401108581,0x508581,0x6010005ff]

def blockr52 : List Nat := [569,556,0x718e44,559,0x7109e5,0x518318e44,554,0x6109f8,0x6085ae,0x50854b,528,375,0x519318e44,192,0x7085eb,0x400a28]

def blockr53 : List Nat := [0x717d98,0x400a2c,0x400a2e,0x700a2c,0x700a2e,0x718e34,555,550,533,529,0x5185f2,0x51862b,0x518626,0x518614,0x518611,481]

def blockr54 : List Nat := [212,0x520f185f2,0x510e38,0x6111084b2,0x408110e38,0x520c00e2b,0x610118626,0x7185f2,0x71862b,0x71862a,0x718626,0x718611,0x701b18626,0x701b18611,0x521519a10e0b,0x7016109f4]

def blockr55 : List Nat := [0x521d19210e0b,0x70854b,0x5112085e5,0x62171862b,0x6109f4,0x521a29110a20,0x5195192085e5,0x708f18611,0x40810893f,0x700d089ef,0x4081089b7,0x50894a,0x40810855d,0x61920899a,0x510e1099a,0x40971862b]

def blockr56 : List Nat := [0x418e2b,0x618e14,0x618e35,0x618d8c,0x618e2a,0x60899a,0x621400e2b,519,0x400a11,0x510e3b,0x5089e5,0x519620a20,0x510dfe,0x510e36,0x5182088b2,0x5085f2]

def blockr57 : List Nat := [0x5085f0,0x400e15,0x708614,0x700611,0x5009bf,0x508a07,0x400df2,0x710c00e14,0x510e088b2,0x51820899a,0x50859a,0x400e2b,0x710000e14,0x7009bf,0x720f205f2,0x5196109ff]

def blockr58 : List Nat := [0x51171862b,0x500f08933,0x500a108b2,0x708933,0x510d86,0x510a41,68,71,0x519910a0b,370,0x7001e5,571,0x620a20,0x518e2f,0x520210e3d,0x508e25]

def blockr59 : List Nat := [0x708dc9,233,228,0x701908e25,0x5192085e5,0x6089af,0x621e29110a20,0x528619210df5,0x619008a19,0x6089ae,124,0x4081109e5,0x408118e3b,0x520210df5,0x408a19,0x519121610981]

def blockr60 : List Nat := [0x718e2f,0x41922f,0x519a19910a20,9,78,0x619210e33,0x700e2f,0x510a02,0x610a20,0x510a2f,0x610e40,0x610e3a,0x519210a02,0x510e085e5,0x619210e3a,0x610a02]

def blockr61 : List Nat := [0x610e33,0x610a2f,0x619910a20,0x610d93,0x619a10e0b,0x621f01510a20,0x701e19210e33,0x701a10a19,0x5012085e5,0x619210df5,0x610a19,0x708548,0x5089fd,0x610df5,0x510e10981,0x5089ed]

def blockr62 : List Nat := [0x7085e5,313,0x610e3e,531,0x701908e22,0x510e109fe,0x501910e109fe,73,0x508e45,459,0x508e44,404,0x5084d9,296,0x701908e34,433]

def blockr63 : List Nat := [298,0x5100004da,0x508e10,0x619000dff,0x519a19000e3e,0x408933,0x700d089cf,0x511400e3e,0x511400e2d,0x610c001b6,0x7180001b6,0x5116109dd,0x410996,0x5109cb,0x511510a44,0x6089b7]

def blockr64 : List Nat := [343,0x511510a3e,518,0x5188108d6,0x511718645,0x6109cb,0x511610a44,0x7016109cb,0x51161098b,0x718301a10a3d,0x5107016109cb,0x421b18621,0x508e04,0x511610a3e,106,0x5082109cb]

def blockr65 : List Nat := [0x610986,0x508e3e,0x508e2d,0x510199,0x511410a3e,548,0x510a1a,0x500f089ff,0x610a33,0x701a10a33,0x619000633,0x708e10a33,0x500708933,0x720000633,390,0x4005b7]

def blockr66 : List Nat := [0x4009ff,0x508e23,300,567,0x511608a23,0x508e34,572,0x708e45,0x708d85,0x711718645,0x610954,185,0x5189193016109cb,0x5193016109cb,0x720c18211,0x708e05]

def blockr67 : List Nat := [0x5082109ea,0x510510e109cb,0x510e109cb,530,0x610212,0x610153,240,0x400612,0x710000612,0x700612,0x7009ea,0x518208a19,0x508a19,0x608a19,0x700a11,0x5085cb]

def blockr68 : List Nat := [0x50853b,0x400e18,0x610d98,0x5109c9,0x700d18e10,0x718610,0x701b18610,0x501718610,0x400df8,0x7016109d5,0x7016109c9,0x5203016109d5,182,0x7194009f1,0x600e04,0x7082085b6]

def blockr69 : List Nat := [0x619000e3e,136,0x518219000e3e,0x6109b5,0x400e05,0x400e3e,0x400e2d,59,516,0x610a00,0x521718585,0x6009e3,0x701a10a42,0x710d75,0x7005c0,0x5109dd]

def blockr70 : List Nat := [0x5192109dd,0x6109dd,0x718645,0x610a40,0x701a10a40,0x410212,0x410a40,0x4109b9,0x418621,0x510c085e5,0x708535,576,570,0x510a43,0x510a44,0x610a1b]

def blockr71 : List Nat := [0x610a0d,0x619300a0d,0x5015109ff,0x700d18e16,0x510a46,0x510d109e5,0x701510a44,0x519210a43,0x519210a44,0x521701a10a43,0x518921701a10a43,0x510519210a43,0x611318645,0x411318645,0x610a3a,0x710d1862a]

def blockr72 : List Nat := [0x518a10a40,0x708e10a3a,0x608a45,0x510a3e,0x718240,0x501408985,17,0x520c00a21,0x508607,0x408a45,0x510a3a,346,0x608a22,0x5188005e0,0x400a3a,0x710d10a3d]

def blockr73 : List Nat := [0x708a45,0x510240,0x507daf,0x508a45,0x70863a,0x70062a,0x6081085af,0x70063a,0x600a06,0x710110a3a,0x717d85,563,0x610a42,0x610a43,0x610a44,0x5016109ff]

def blockr74 : List Nat := [0x5016109dd,0x401a10a3d,0x5016109f5,0x718401a10a3d,0x7103185f3,0x701b18645,0x701a10a43,0x61098b,172,0x7009f9,0x7100197101e0,0x520301a10a42,0x518301b18645,0x718301b18645,0x710df1,0x718701b18645]

def blockr75 : List Nat := [0x71021098a,0x510701a10a43,0x700889,0x700895,0x701e19317e42,0x709210995,0x4197101e0,0x501718645,0x501610a44,0x501610981,0x610a46,287,0x7085fa,0x410318645,0x610a3e,0x610210a33]

def blockr76 : List Nat := [0x510210a3e,0x5082085c4,0x610210a40,0x7101e1,517,0x70831862a,0x610318645,0x710318645,0x710210a42,0x500549,0x700548,497,0x508210a43,0x501008530,0x501408a08,0x71031862a]

def blockr77 : List Nat := [0x619317e42,0x408535,0x710e085e5,0x70862a,0x508621,0x410a3e,0x508a3e,0x510212,0x6191101e8,0x700d08995,0x510c08607,0x508a2d,0x510c08530,0x5001c4,0x408a08,299]

def blockr78 : List Nat := [0x701508a45,0x508a08,0x400a33,0x508da2,0x400a21,0x508a23,0x700a21,265,0x700d089f3,0x700d089fd,0x400621,0x708a08,0x608a08,0x608a23,0x608a34,0x708a42]

def blockr79 : List Nat := [0x501708a45,0x5100005e0,0x4005e0,0x70013b,0x4011085ea,0x5005ea,0x7005ea,0x717e42,0x4009ea,0x710000a3a,0x5001a2,0x7001a2,0x508623,0x510e109ff,0x70863d,0x4005c0]

def blockr80 : List Nat := [0x7004da,0x708a1f,0x5001c1,0x7011085ea,0x708630,0x5112089f7,0x401110240,0x501a010005ff,0x601000633]

def blockj0 : List ProofJob := [(0x74424c20800,1,0x10780250840325c003255651207806206d07a5fd07051007708207051008254d08107802407050f0529ba72007b0305c002907e07c03207f07b6c607ea7e07b05807951002507a7d151255d93b05807056002f071072024070513),(0x58864c20800,1,0x15b55f19f208908908709ba4b07280b51c52e62c05809a07c09358909906f50d098a4b69403707209751c0855220955fe80b0930915d009308e0795d008509069508f07983208d03207b51488908c07902478206a08303a73f),(0x75064c20800,1,0x152e02b5ac5140580ab86004d08f50f6f407a5ac53c07a5120a80935f308f0a45115c40a651405808f50da170a208f50c51462c07a02b5120a204d02808f50f0a251453c50b0a20260a103b08e07051102607209302a09f09e08f070511),(0x79064c20800,1,0x15c40587d1a7c0b15220a45230a99e10ac5145c405851b0270a751c05007052356102753751b07052302a0ab0ac098070511),(0x71064c20800,1,0x152256e09ea7c0a052202852309e09805802b05806552e02b56151c05202754956153751b05202754907303707306102409c50c),(0x78864c20800,1,0x154d5f10869f20875ea07209a07c08351c08305003b09350c02a09208307954c02a08508d07c08906f51f070086055665513),(0x6c838ca0800,1,0x1a780e29fa8bc87d05807b0bea81),(0x7d4b8ca0800,1,0x15220950580d55c40940955370946660990bc5110bd5f50bc511),(0x78ca0800,0x100070006,0x15b55f19f265408709b02703d02b0230bd54952e0bf05809a5f50bf05109c51c0990e90e80bd50d0980bf5220bf0c00978ec5490de65451d02a0935af02b0e602608e0bd0bc50f02a9f80bf0d60279a00d2549064a830bf05b0260e503a6ab02b09005808f0e49d90555a00690bd03a5a001208d03403280002908e5c00580e308903a0240bdab053b01505303a0860da941),(0x64c20800,0x1000300020004000500010000,0x15b50b65ac64b5ac0b50b50b40b405b02f02351f62802503208350e0b050d0af05566551163064b54606561b0325f102902002909d52fa2605872054b03e08351c02a0730640730370240326e50158085d1808044025a5902954d55676f51202a7b005b06d07051006156b06cabe53b0377db00a06b023513),(0x74860800,1,0x102502751e5370b050d07756087955505107500f0c351f0780620820810260820c40c407f0290bc06f04d07e02407051307702f0780240535110b657e0290120be51007ea7e0580120be7a70780240bd51372807b0380760210ba51f0120ba0250240326dc5350bc07a0535100238a40515fd05171f0bc5125da5600bb02401e05350f07404b0b79c30b6053511),(0x74ca0800,1,0x15b57f703852202b5e986e0500370d805551702a02b0db0db02b5f10d10d19f886b03c0d387e73e0b00bf0589d79330c906d02a0505220da5e986e0d90370d85e99f886b03c0d387e73e0bf06d0ad05804e73d0275e9012aae0cf0cf0cd0530cf035941),(0x750a0800,1,0x10b606b09272109205102f0a30d850f02b55d0a651453708052502607708f50f0835376a555e0f20270c308fad86247595fd0720f007708e0706c90200bc08e0ec0a10539a70a1038514537803028a2702a0ee0ed0ec05350c),(0x790a0800,1,0x19e2aec0d80a650c0290a902752f5490fd8715490f70517f004d0285490f506b02651955453351c0fc0d874b0290fb87551c09b0f502b60c0cd87551c0240f70f605505351302a0ab0f505350f),(0x70ca0800,1,0x154d09908303209251cadd0556b252e0830870ce08f0ba50c03251c02b0569dd0968b60640ca05802b0cd5120cc5ac0ca0580510cb5125ac0b605600e0c997d05600705e00a66550f),(0x71460800,1,0x10c702586402354d02967005605805b6548bc75e04e51f01f0b602a0600090260259bb51905b01f0c80125fd72871f0bc51207f53d06e94b85702805302401e511)]

def blockj1 : List ProofJob := [(0x6503842c800,1,0x10209cf1080580515c006c6dd0515c00169109cf10452303053d5c689f0250110346c8),(0x6542503882c800,1,0x151e11c5fd5fb05011a11a5fb11757c02710557c),(0x6503882c800,0x10011,0x111b57c02010895e0140275335fb07a10551002601f61501f0295db0727ee6c701602705072b5fb68b5fb07f03005904d70f04b04b01f0295db0727ee6c705810457c06c0291060309a85fb11a90211a51203011a70f10457c0275fb07a11a51202603711711a02402d07779111907a03405011b90193510511451f01411907a03405011b90193510511451f115105024114025513),(0x650b882c800,1,0x102706c12f5fb06c02410350c03e12d50b10705864851405851c12c5e112a6d902f53305083110712b1090500c312006a07766e04b10302401c077511),(0x6507882c800,1,0x102811f1255141275970371260586480341258a61250580505fb12102712504d1245fb02912305861011d10351f03779c65a),(0x58424824c2c800,1,0x106f14011a9e755d08b53111a5c551451950e11a59306950d05b14003c61711a61051211a53764892f06c11a5e790193503704a66711768a),(0x78864c2c800,1,0x106f1089e710b7216c550e10802f5c57cd14a63e52510b06a5ed14805b14755e06c10803405807f61051210802614964803705b12e05892352057a61710810b03405807f61711a51255551207a03405076c05893510511451f0375370235b002c06a0ad105741),(0x64824c2c800,0x10015,0x106f54613c13f1035ed02f91053d53d02f1036ea53c9e56dc1221035101391035b154613f1065975971426dc12210357c8785b11410290555b159704613d54613c1395e767a55651259702912005076c05893506910302465f03413b10382a),(0x7cc64c2c800,1,0x101453d63e51a01453d5125145e759701f51a06d6f65ca14402851207a5fd04a10551f5549010346e905611505603452f011511),(0x74824c2c800,1,0x105805ba4e14204d12252402813d52564e1201148b689210b50b58902911406a54902f13c52491061711a5896cc10306a13c03904a513),(0x74864c2c800,1,0x114695d02c5b002fa7b8b16a26c40280376f57cf14506d63e6f51205ca0370230557c002c02605803982c),(0x514e4c2c800,1,0x16e91425245b413854b02f5550346cc14a04d53d14e51a04d788524),(0x68824c2c800,1,0x1a4e95014354657a76c8a60469c9541),(0x5d0a4c2c800,1,0x159759783d5970140555b101480007a14d14d0555b10395b1),(0x64c74c2c800,1,0x102f15115015001f02003759701f02f15515415451403c15605806c11a50b02611a0341175111520271420291065fb15305855506c05812202610351f03452f039103513),(0x61834c2c800,1,0x114a04d63e51a01f02f8a714f51a02f14f05855566f1446d4025541)]

def blockj2 : List ProofJob := [(0x64c7502c800,1,0x102f1501681656a270e16716716602657c0266a602610357c02616210357c16502f5da57c10d16211d6a663305816c50b6c002707711750c02f15417103017016f02f51b03016d5805a716b11f055117ad903005816a16b03005816a16950b11a02f11f50c72d02051910657c12711f161026103513),(0x78cb502c800,1,0x102f15a10b12211d5af51c17553102f64003816e1226a217b17a1745b30251080580535805351786c055e0809ee17902956f05504e08c077105513),(0x6183502c800,1,0x150b02611f50c6c070e94d025a6551e1225b3163520122861a4a9a307750f02b02070e),(0x74cb502c800,1,0x102f72e02f55d7455535d80581775a11086a25247199a654e),(0x70cb502c800,1,0x17ce03805816905116117517402974510813513507712611f50f),(0x64c7d02c800,1,0x11506a20b090292252401512a5145820270206a656310312bad80b007a52552410212a02a6a663312207a67a56f11754c11a1546a20b09ce10650c7ce10612b50c0699a4106103513),(0x78cbd02c800,1,0x115a80703c61659305151c9cd51751e5540b005861052005803812205117b0808666db51502d92202b53356f03b51705112202b0771055d0),(0x718bd02c800,1,0x115e02852807a0381225e905151e52487a922a3f12203e745122058077541),(0x650b142c800,1,0x16a51065128807b095e91053d10602d5108805ff6178897f2030a357d01716405205db06d64f5e117f5635230670779a302d165513),(0x790f142c800,1,0x114a5ff50ba1b10814750d14a5555560295250255cd6a55126d550e7d063e76f50b65702d586108511),(0x6503142c800,1,0x102014a04d55501f05b1087cb03406c74710691004d11a7cb03051a6a551203055501c5150110240256c8),(0x58864c6c800,1,0x1194193ae803e19b02605b03012b51c19103e7fd5c610951c19010a87019b03012b15252319a0581996a11525f819119803e7fd5c610951c19018f563a696790295d803e54603d02c6ff50f08e0b011a0585c611a15268502f19750b12e10710750b11a6ff5d06d503b10450c679a6901651b62c19611a16d11a16e5d61959b61545c60291226d508e52505503a93418f15203973d),(0x78864c6c800,1,0x106f1911909fc6ff7085c51a003d03011a18e08b5d058d02f1a07269e112e50b51412e03e51c10619f12d65352008b54c67f10703d18d0ad93406f51412e19e51c02712e51c69819d0201040ad93403d05b19119076d0ce90319112e02956f02007a10454c02074d9fc61710786715690616d07f03011d02963c5a605811d05819c64593403710315206a08b741),(0x5d0a4c6c800,1,0x107154601519f07110605b1aa1a905b04a5ed06f5465da72751c7ed10350f51c19d09b52210602687101d5235147ce0275a75375a719f0205f557a0d105507719b51112f87251b56150ba0010357c03902c01d50f),(0x78c24c6c800,1,0x102706c12f5fb06c02410350c03e12d50b10753764851453702911d1065e110672d57c12a02018316491087103e10452302601c5155c689f11118710301c077165511),(0x79064c6c800,1,0x11a2a7c5256f4523519a491a110402f09855d03794f06402655d02653751b09b94f0200f4055026103511)]

def blockj3 : List ProofJob := [(0x550a4c6c800,1,0x106f5461a709874603794f1a606f54619d1037edad867a19a85e12b51102969855d6f403794f03902c10350f),(0x50864c6c800,1,0x19e918a12e7ff62e51c18918b06d18a12e7ff62e51c1891887fc18e05b06a1896ff5110e105802c7c1),(0x750a4c6c800,1,0x167f5461a71a85199eb54619d1037ed50f18202969855d02603794f01202c10350f),(0x74864c6c800,1,0x1ac872d6f45d80e103506d74d1069fb03702c05818b7d4),(0x70c64c6c800,1,0x17fc18e02302f05b02a13513506d02f05b02010672d9fb0371880239b2741),(0x7d0a4c6c800,1,0x180a5461ab19f01510605b1ac1a91aa03e02c57c03c10218301f10302c01d50f),(0x5d4f4cac800,1,0x15461c70141c902908b5ed06f05805b07a0805e97c709b5251c55da03752372b09308052255e0d419b88c12f5537730271c55231c39f302c037513),(0x554f4cac800,1,0x16fb02919d9eb029adc1c594503c0586dd5350265e91070580d202c54e),(0x754f4cac800,1,0x167f05b03a9eb029adc1c59450380586dd5350265e90300ad9a4625),(0x78cb4cac800,1,0x1a0495c7a967d9f7549),(0x7d0f4cac800,1,0x1a0495c7a967d9f7549),(0x74438cac800,1,0x1a4a12273211a02767a11f50d1957b203d5c651951c03d15a07b9ba02910851003412205051964f50e7d06de51a0581cb10802a105511),(0x55538cac800,1,0x167f03e10704e5ed6de5af05156f0d55561d419e12b53169412e6335ea87f63361612e0ce69805151c19d0200ad03910550f),(0x78438cac800,1,0x103e10861710855e9fc6171076536700275e18ff07a55e0809ee51c15c1565255c062c1cf08f1180580e302410502a108511),(0x5d538cac800,1,0x19b56de12e1c661f05156f62c72607a9e16160580bf12e6531c619e0bf12e83807a0141c707a13150b1d5892a6503954c),(0x7d478cac800,1,0x102f51c0e850b59412e0d503c0e80580ce90319112e56fae819786712e07a08b54c0bf0801087f910710750b02c08eadf10b08b1055d0)]

def blockj4 : List ProofJob := [(0x75478cac800,1,0x152008703c10454c52003b10450c0931070ad0915416fd0d254c),(0x75078cac800,1,0x1a0495c86f60c5d802f9f7549),(0x6d878cac800,1,0x11d354b1d105156102702d51c1d00160b60b61d11d054b1cf15869b),(0x75538cac800,1,0x167f0b003e5356de5af05156f02d07a0391c90ad105511),(0x650790ac800,1,0x1a1902505b67a5241c905551502652357e7d00510f69e10985156330265239ed03802002d09b03e0265255af51c55d02653751b09b94f0561c4045011055026513),(0x7509d0ec800,1,0x106d0275fb1dc61f51c09103e5ac08003e02b07a51c1c70140d51e309359405809057c1c6a4c6d604a19b1c301d077513),(0x74c6c800,1,0x11b003054b8e66dc01354902371d07a03902668805807706a7fa51303c05817f01d54110754602f10712e1045151061ac05501d6c80261b59a605814ea3b04802d7d70cf7f303978a05c02f1085d815502d54c10452307a030107905039a3b0b003e19203003d51c01603919808b02a51102d03c7d703c7fc1b39ad18b08b82a1830460141b20201601b102610407750f02812a01417f16406414e89c),(0x74cac800,0x1003600380037003a0039,0x11c203a5af05b0355238b71b25f80200387fd07a5e90291120555e91c705554e02018e0237c907a03003404e0587085461c651e03e52403c1c003803402c01104e08b0375135745d1a8303e01403c0357341b903a0517a75230385db0386dcad51b25f80f10297fd1c45e91c053ba8361651c01403c02a6ab07a1120375e90280388000315490280390111be1b2064513),(0x7142c800,0x100290028002a,0x15146d50b014750c01114750c14a0290201325fb14a07a10c01452407a0515fb6b307a88015b02070d52a023880533a1b18052f10862503214a08007a10b01c57f14a07a7888a701f53d02314a07702d54151d00f00903c53b04d8a80129ed5e902505554157a6dd53d03802806451565707706454101c755025511),(0x7502c800,0x100210023002400200022,0x102810002802974505102207754102f07102f08ea6505156102657c07711f5419c612a03c10a57c03c57a0291625fb1225b36db07754102815e0515fb51e12202517c5db74512270e10d16157452a58a1350511730169fe07754112208f0726c017280f5b301610607670e8fd13594d94d12a9fe15d0776c85bb15f006015715513),(0x78cac800,0x1003e0043003c0042003f00400041003d003b,0x119408e05b10810b03b66750f9b59b510810b1080e502a5d05626140580b010808808810b10802c68505b51408802c68587010803c79d10b1081585231585f80e850b1c17a902d07a0201055231cc18f0e508e0b01080881550b011a5c608b68510b10815802a69b53a1cb53202052902052a0cfa8361651c0de01402a6ab05c01603e8700e254b0e108b02c06a74f01551d02853b0281ca01115802a741),(0x7882c800,0x1001300140012,0x18d91325fb07a10c11b56a03e13186707b5db0c20295250511226b21300770d251f03812912903811801101c0775a09e652407bac40270c207c57c95e01403c04b10457c52a6dd08062e80412902b10874512872d05010657c02b01157c51d1140200ed00903c53b1160300265d6030080a3e01f5fd10457c11575d04857c0b701c011077025511),(0x64c2c800,0x1001b001d00180016001a001c00190017,0x101413550d13814401466654652455804d53d0289e80265ed02913913759754503956a13a13a00405b04d13853752451253d02314c14b02668551a02804d51251a13502668813753a72b51a02603465a57494413752404d01f14401460f03006c10810b02963c6170277cf01489f5ad138136039135a38),(0x5d0ec800,0x10045,0x18df5465fb0710149e804d0775ed9eb5b57ab7ab03e70e03c1c7592563727a4c02002c07765a01d56a10309b52251c19d1d81d8a4c0585fb6c71c657a0275230141c705804a01d05507779113294604a57c1225545a15545a11221e202087251b56150ba0010357c02b04a57c15c684),(0x7d02c800,0x1002700260025,0x110007a02f0807c705102251506f02f07a06f0b09e059280407a6a607a6a602711f51510911f54103c02512206f522a000389c711201104e0261645110230340586dda0017e02b07704e54152a10201817d51d02917e53396603803e51e6dc0386179457ce8ef030a5312903813005117d11217574510c03e10f5da12b7da02a01102501d50f),(0x64c6c800,0x10035002d00320030002f0034002c002b00330031002e,0x11041840201068f39fb14e5f81830f79e210402f0985c453303794f03c01210350c1821069071ae0321a750d1ad1aa06d10601f0585ed6cd5581a50581a40581a30201060260649fb14e5f8183545182102ac872d6f45d80e103506d1069fb03702c05803918b68a53a05d5745d11507a103c5d803402d05510f10379112a8a818602018503c10307703416551106401203914e511)]

def blockj5 : List ProofJob := [(0x74c2c800,0x1001e001f,0x102801b10010002802202c54115f02002959715d53d02303202557f15e51a05b02557f01872b15d71503450f02f15b15a15a10b61203811811803415c15690603405807f1055100250249c910551302715915902702886c03402682c0180161580201570370270395151510200e072112852372d02912213f5b102801c76504a51151d13853b137004039715513),(0x714ac800,1,0x10640258649410581d60381db05853c05857c05857c058524058a4c09305853c65302b09057c05853c05857c05857c0585fb03867a12b5158a00585fb0d567a12b5158a01811810261d30580775110205370280a005854102003c1cb54b1da1d902d1da1d954b0551b268803c00d02318107a15e53d025011058018511),(0x7842c800,0x10010,0x107a10c01452401f10a06c10855e8ff52f10802a51103552f10862508007a10b01c57f10501502791052410a1077f202a5d610604387c9a35130125925a157e02974501651910657c02b70e02090a0e051a03a5146330200e05896cc89f0450ed00904653b04501d0117ef511),(0x7c82c800,1,0x151eacc03202f055515134537a6904d01e51704d02051502302574b53776c02302505554150b1126a680705151205205002574b7660c20290555171365da8a89b751c03711112a05579d10f5110561009a07476a152303802d04503c03401102610f51113310f025042011511),(0x550ec800,1,0x106c51567f9e811e0265ed03c01406f0717ab7ab03e70e03c19d0d501402c7ed50f01168401553d5ac12e1c702619d1df0567158276dd0515255377f369874702019d96610c0580d29dca3861c02651951c8df12e5ea02908312b52310712e5241af1db56a),(0x68c6c800,1,0x11b007a9e871d5ed1b704801d51595002007612b5158785150395151818b71555f80481b703e8700e28b708b66774f7fc90761fa8206d03d61f6a106f7d41b605e03901d155012511),(0x790ac800,0x10044,0x151e8ea02f055515020519ad571d523167026523a7c0580388df68453757e56151c1d80290f607a5281d55151d701d74b032537524a4c1d71d30555411a110402803c53b02001604802656a),(0x714ec800,1,0x10141036fb1ec1eb76d0ce53507a0b280d52507a58d5db5145205c090510808b7410cf05802f1e81e70200139a67415b505b1e81ea1e71e905b1e80265231e71e61121e502002c7c10280040140feabc7c1),(0x750ec800,1,0x11041e005105b06c02c54103c99206f0717ab7ab03e70e03c19d0d501402c7ed50f0116841016dd0515255377f369851e1e10d50379661646a1055a381010161db56a),(0x70cac800,1,0x15b55461bb09b02709b03ea490200231265491ba1880cf0cf6fd1be0515617d051c1bd1be1bd0291bc02005802c51171610305c05d0140fe1b601202c82a),(0x7082c800,1,0x103456a98d07773e9091101120555178a811311211105502d077034ad96a103465a10e03c9c602d01410f10a0250770345119c002510a50f),(0x7d4ac800,1,0x199203c07a0275c502703c0160b60b602202669b9e007aa3f0201dd51e94405b90206ca3f1dd51e9440660667160181d950c),(0x650bc800,1,0x19e90231820177c802b0160266b00d00d0ac804818202003b8615cc527155a057c902410702373c1ee5ea05b01606a02b19873d04601712a01701c05814e06189c),(0x51074424c00,1,0x1a6420606d07307a0738e86cc05007307607d51002707c57c03287c07351f52f02f073511),(0x78875024c00,1,0x154d03302d0df21b02e16e21c05816e20212e50c51257105851b56c02e1780720272025cd6a856f21008c79c1ff513),(0x75034864c00,1,0x172c6bc0737a15f11fd0730301fe024a1c030075032a4620151a0261fe63606f513)]

def blockj6 : List ProofJob := [(0x550d0c64c00,1,0x17ce93b21d5145205da61155453307361107306950c),(0x68410c64c00,1,0x103223523413207370f03703287c07351f5190376c710a66550f),(0x74424c00,0x1005d,0x10290405ac029597ac21f81f859a0260430480266369421fb07f03d57f07515703264c90a04058660972c6bc0be52e07207f0298e92025100be07271c6361ff51307302758203072c6bc1fd0730301fe024a1c0751fe8ee06f51304004d0129bf7f271d5608a420083151a1fa1fd03d54104501207a03c52254b07351006a1fc03603d94204803602682b),(0x78864c00,1,0x107122d65422c21b03e8700e20e102c08b06a74f87922f21c21c0240d922d6e56286306541fa75b0bf09305809205856f52203b08f50c22e6fd08e1ff5d01fa01603e8700e254b0e108b02c06a74f0150160dc00d2251f30850dc05b0850851f305b03a06f809a3a1fa1fe86a57120202707dae405908f03c07d03a0691ff63f04007207f5db93d0720326bc05007222551a03303a0266361ff5139d22281f004002a941),(0x74864c00,0x1005f,0x107165486222352207a1fe52b1fa2211fa08e58d05876d75b06f03702303251301505e05d2297f622a02922953751906a5ed22602522405822550f2251f30850dc1f305b1fe03a06f809a3a06465422222105b77094696a05b07203503507202c76706a68a8082251f30850dc05b0850851f305b1fe03a06f809a3a0391fa08007a05916403c6c60391fe06906f5a004053b1fa0370402201f01bd040941),(0x50c64c00,0x100600061,0x10715ac02321a50c52e5ac23b23121a02307350f51d54623121e23723a2392385ac52203223451021a7b668b21a02307350f68b21d23121d0737b600d05d02406c07370f03703287c07351f06c03707707302465f20604d51904d6f65190376c707351004d51904d76c51904d5120455190376c72300240736e501220321a6e5),(0x75024c00,0x1005e,0x104010459a02604302907f6fd5f101602905521f02357c21804007f07757f1f610d21712217280f5b301610607670e15d0775865115fe95e21e90207351013202b07307370f21a02410a02f07379154d6ba21a07307f5145fc01f21787c2101fe06f51302b51a5196c75cd51a5cd21951a0202160775410061f2ad2942),(0x78424c00,1,0x102706c1325fb06c8996779e652401f5140c207c57c5fb0760721576c790c07202e05960b07851055307a0597f36c610d53c0296c60270335710806a85240720271f757c5121258a68992071f58d59d207a54b5db7ee6c76c61170721ff70f0400591ff06951f05b1f702410a03d513),(0x64824c00,1,0x106f1fa91406c9d252f51502920b64074651b20b51253d1fa6380297c420a51a5550400265636861f703d97e5462089e5026046899037a4e95014354657a76c8a60469c95415e75e70462060240736e51f00231361f7940),(0x71424c00,1,0x122020a5147b05fb06c1fa20751567702906d51214a07a51a01f6e903261f51a6f77645cd6a55e763e02e06d9bf5cd55520a76402914a5e7032519a4686507251a1f500956306c0401f757f0400268a01f81f702401d03d511),(0x74824c00,1,0x1ac206c1fa52f5150201fa1f31fa51a6da02904051200706c02604089903715802090a1570371066e92066f60735101f304020a06c9d251a04602761f51a1401f703d50f52f04082b),(0x68824c00,1,0x107100606d20e20d20c8e12152141647b616707370f1f7210077ad861f51a14003d8980390121fd93b06d1fa1fa21003c21054d9086c720f2120275fb07756d0521fa07720e03d51305816403d040511),(0x58c64c00,1,0x11b007a9e871d5ed03c1b704801d51595002007612b5158785150395151818b71555f80481b71b605e01d1557be),(0x550a4c00,1,0x11af51906c6860430272445da03c24102423c54124262d1f702670a75c2412416e909eae35140371f7026a2a06c1f21f082b),(0x78824c00,1,0x101202720c0279086c716707370f1f721007750f03901221606d51921001621007520f21207207756d0521fa07720e03d5131f716404003d511),(0x7482c828c00,1,0x102502b03012203051207802f06202713202302811f5110b8a3d02b589ae824751058d55d0585e1a6324903e03005864550c51406d24812e03051c02c11f66e0b8a3d53c5898685145890291066c002402b02f13551b83102912208e90d51b02786151b02013266e07406411f02002d132513)]

def blockj7 : List ProofJob := [(0x7442c828c00,1,0x15c41225e107802f06202713202302811f5110b802f56103051c58d0279e25e1a6324903e0305376459a906d24812e03051c02c11f66e0b86a253c58986851458902910602f13217166e0740bb06411f02202d132513),(0x78cac828c00,1,0x16fb08708702719e03d62e02352303e62c12e50b54d5375ea87f6c019b5105228f591103452305ba020ce05003b52302a19e10702b05554c02a7d75c606c08f90b1226b20120c512203a8b601213266708b741),(0x7142c828c00,1,0x186402102365113576f5126f751b76f51202102303065017476f6f602f02a0600097228798790c812208e90d51b02786151b17413201c51f85785714702413202889d),(0x74cac828c00,1,0x17f713513502a56351c06d25025102b7ff62e51c52e05809302b03e51c19b5d60507ff02703791151c7d703e6ff02c73d8d18d105803918b08b02c513),(0x7506c828c00,1,0x106b5ac62475912202402d1b150f0a102b6a652500d06503ea020295d862812e19e5c624852352e62c51c24810450c53c50b2480a002d132511),(0x64cac828c00,1,0x15b554625009b12e7ff62e51c52e05809319e03e51c09c5e112e7ff02703791151c03e6ff02c73d112a6324812e03051c64566e02c01c7c1),(0x68cac828c00,1,0x19e95225370e95ea62e69852205809162e19b54c06a03b02c02d68a0265c609069508f05305524651f03d87903d02708e65324673b02c03a7c1),(0x7906c828c00,1,0x1a7c72b02b5250ae0f724f24e75951c0da51c0f724d24c06b9a57d085c13273e02705513250f),(0x790ac828c00,1,0x125152251c09b56151c0ae0f70f724f25102b6a351c24e06b9a502758909b03d0231325496d600d05513250c),(0x7106c828c00,1,0x107a52251c02b09e06571c51c0d951c9889a556109812213585c02773e0120601350610f10e70550a0511),(0x74c6c828c00,1,0x118e7f713513502a18b03d0297d70b067e6ff933ac872d02018b0168d18d105802c9b2741),(0x78c6c828c00,1,0x106f1b403e09950b5635d80b067e08b02366e05b0309e012e64f02a8d113508b06a03902c188513),(0x6d034ca8c00,1,0x118eac872d6f45d80e103506d74d2591091641069fb03702c05808b03902d513),(0x6c828c00,0x100780071007600730075007700740079007b007a0072006f0070,0x10690225ed13502a5465468d161259164b0670220665140227f713500d01213502c5f80655c206b0300935ac2545140585ea04d02819b50f0a10302535c65945375c602881c19b0a013250fa7c02b09e0ea02b9889a556103d12213502302754906105d1320550275117d60670220668666a653c50b0238d11350a001f6880656146b50155291b604406306252a06157d55babe51d01aabe53b01a97c7c1),(0x74ca8c00,0x1007c,0x19e902325002a8620d425c7ff5c410952752e71e09381305025b5610bc50c23f75b5e19b05229a803725703924d52b02a1ee0bf02d02b1f073d65425025165002a1fd05009b0d47ff23e02710952752e02e0931fdadd5610bc50c09375b02825866e9b01fc240522ad70372570390d152b1ee0bf54602d02b1f073d039aac06d53302e0721fa5d603c1f063625402d513aae53b1b61f9058040061785),(0x78ca8c00,1,0x15b576e08709b02703d02b02320059852e0bf25b5f558779e23c20050c2400bf5220bf2030398ec59805b52262d5302405c48f320023c0bc50f02a09310765075b08e2000bc50f02a1ee0bf54674d0e103a1f010473c02b09002e08f90420003a5a00120325191ee93a03c03a636200ab0a780e29fa8bc87d05807b0bea8166403c0dc00d1f906a04003a785)]

def blockj8 : List ProofJob := [(0x74868c00,1,0x10250500127100780b606204b1fa64c5f30361f95110230b80210b60305e301225551072c0300be71c63620051302972c5710721fa5d610605025402403602dab02550250241fc1fd25651a0238a40300505fd7f20300265600bb02401ea2907404b71c07c02c0391f9511064036a29),(0x71468c00,1,0x186402354d0305551fc02e05b6548bc71201f0b602a0600099bb51905b0c85fd0328a503053d01c0281f95a08572070281f902401e513),(0x790a8c00,1,0x102e6281fd02924e5df6445141ee52d25a0ae0f70a325f2517f004d02859825e06b0b60265617750295fc6441f102e25e02b03d0160231f925750f0f409c1f950c),(0x74cbd000,1,0x172f24605b7a302d5b82760260305d60ee09b27505052267d02624252b27303805652256127402f0325635b82466a424605b5e305066802d5b80260305d625165002a02905009b0d461e23e67d02352b03802d01f02b24606d51e527050533a1e61e026030106adf0350160cd905030242513),(0x590bd000,1,0x17a30f728303201304d0a650f27a0f727906b27f27e02753395251928228102b0f850c27d27c09b03d0cd5275332800d4033a1e71f0352780240f102b24251385327027501a0f1511),(0x7487d000,1,0x124702026a57a02703305402804d54102601f27006d26f03326e0315fd02703305051505024606d26d87150d71c03066e52e26b03305007b66626950f02b0139ad26604d2656c8),(0x70cbd000,1,0x152257108327227226c26c0920275ab0832411fd527add1fd69c03c06451b71e0cd51202f6501ef7cc02902d04200b26e6e5),(0x78cbd000,1,0x172f51402602f5b803305b0911ab2770260e65b809b69403b6fa85c5981b90de0480f41df2455e301608626d06a26f7c6),(0x6d870840,1,0x17ef0326505ca02353c83329c0580c417155507703102f5a029b07703151f29b0317cc02529a0bc29851003529850c01429205829750f),(0x790f0840,1,0x15920395272a329702964e2a02a003369c0171f485504328853351c2a60580c41715557a903d2a60420242a473e10d2a22a15f3034513),(0x65070840,1,0x1025abb043643aea8ec5112880252989ac52e54f5270c029450c571ae253303152b2930c050c03d292125010034513),(0x78c65074840,1,0x103b5272b62b693d51960765252072c8aa73258da451228b91490508ee65c),(0x74c65074840,1,0x17478b114379f6c472c519818a710c38fe81465d0508ee829),(0x78c65474840,1,0x103b7022b65ab2b40e003b03e6400e09c620f50c5f47755352d151402e8172d01fd2cf2d42407120250e00c52d30512d21fd53557124151e55e03e5b2a0f57e60754f0e07ac0806e11090e46bd51c04e2cb03604a626),(0x4d425474840,1,0x151e0305151fa8122ad1fa2ad1fa2c981320f0330b9026a2929c04d7595b87ae0bc2c70bc02971f2c80385b871f5e38745b86e710d2c402665a),(0x74c65474840,1,0x172e2cd03904d7a25ab76a16516503981304d5ab2b25c172e0290392b254f0721095285710315717385fd7c7)]

def blockj9 : List ProofJob := [(0x68ca5474840,1,0x174a2af8816f652e02e1f756d2ad21202951404d52402503902a2ad2a302b26802e61d04d51e0290505b28121fa928),(0x71865474840,1,0x155551453555d52721827874602756e51e02e0121fd0255715350285171fd53c04a515),(0x790a1874840,1,0x12b59242dd88150d2de28f032a5f03f1f37215a802588583160a02e02f9b65615256a5a2f6516de90d51207f52e88955501204e2d92d852f513),(0x690e1874840,1,0x11fd1f11fd07951a2d62d62ae0298172da5a81fd54f5280242535410bc51ba070240b95416f71fd8a502e66858002913502708e08e5565e10291f95102bc04a2a0586513),(0x65061874840,1,0x15508fc0121f35508fc53d0172ae02705008e55651a2a05156eb8a42995f40322a351a7290328ed81851a53d),(0x750a1874840,1,0x12d92005339242a35b65332d99245282d92da5270bc5142018672bc9aa2d86f454e),(0x490f50b4840,1,0x11c18ed07202d531514a532d955d6435282b267d55287451051b1fd51b2eb5c60bc51420150b20186a07c0707820721fd12b10902e9fe5d60720245d618b0360312b0511),(0x61c2c8390b4840,1,0x102f9b65615256a5a2f),(0x6582c8390b4840,1,0x10e07ac0806e11090e46bd51c),(0x6542c8390b4840,1,0x150b58da451228b9),(0x6c8390b4840,0x1009700980099,0x17fe2f794a0296572f603e9ff5c02f502f62e5202f42a602b54b6b0a3d03258980580b6c15db07f5250720809020538a511d2f80e00c55536dc50e11d55603e2f60295c00728050725379bf07f6c603252e0c59f60292a676407220251005305305012212b63c52a2ce51d2c458d1fe0c57ad0246092a661f11011f06f9dc2f0513),(0x608390b4840,1,0x107e2f2a7e26f03e07b03003f0305c62e365108e5c02ce2ce2c114901207e07c03207f07b1fe6c607ea7e07b90d5122c105807902478205303053c0300120559a12cb07c51358d02905502466ea635c652e88953724673b0be75e0559a1050513),(0x608790b4840,1,0x102753c0275145275caa5a51e69c0550382b0598),(0x5d0b90b4840,1,0x15142fb5b202724151e0275882fa03c0350690385a0),(0x718b90b4840,1,0x12fd0e003e2fc0c50312b62f10510c503103b6515101fda67),(0x41d390b4840,1,0x10e003b53593c53503b6f6024685)]

def blockj10 : List ProofJob := [(0x7d8b90b4840,1,0x12ff2fe2fa0d52b30539f962e5332fb51c0dd5bd),(0x695390b4840,1,0x154d03e2021fd2037f5202a2d8e62e102420e511),(0x4d0b90b4840,1,0x10385306fa52801f02b64d040023748),(0x75cb90b4840,1,0x106d3002b530003b2b303330051958203b5f1),(0x718f90b4840,1,0x12fd0e003e0380318765120270312a3a54),(0x79cb90b4840,1,0x152e52003230150b5822a393c),(0x79cf90b4840,1,0x19ac50e5820292a32b2510),(0x5d9790b4840,1,0x103b5f451452703e60a3072b156d),(0x6c8290f4840,1,0x10bc5240295522f502951b0c40270335523102020727218eb50e8eb55d0331fe50d51b070a1c07f0270bc52407f2a607a2102021fd7f58eb51252031104d0730802a6a600722eb02907007351f1571570bc51ba070240b95411fa86a0541fc90f9691fa2a10bc54f5270c22945b81fa86a0541fc90f9690540391fa048026942),(0x608290f4840,1,0x10271035d66f71fd8a502e6685801f95100c31fa03078903010602b13502708e08e5565e15370231326455111fa01602f04820e0241f9513),(0x70ca90f4840,1,0x12e454d5ea9ff07211d64863c15707b04b03504a8dc689),(0x690f4840,0x100aa00a800a9,0x130f9982a35ac0172a353d54f2ca0145b10272ad3142ad0141fa7c23130390326f6039017a07a6006d0291fa5315145351fd3013120382a30177a55412ae3125556e91fd30004d8ef0172a351a0255522ca1fa0147c202a2a30292ae2ee02b0391fc01187e1fa51101352a2a32b92b391805402f3061f702468904d0c551453507a0336d40510486c851d59a1fc04b53b03d2a5040036942),(0x790b4840,0x100a7009f00a100a600a400a500a300a0009e009d00a2009c009a009b,0x12f12b68845f18845ac03b61e52703e54f051a675f21f32f00e003b66975f06a5105c22ef2725ae2ee5a31f33001f37646680365101f330530403630351f5a22ed0292b303b053294a302d46383022403012b500f30070d5625581f33007c45305ac025a6b2a352a01229687b0c50305cc69c51d15705305006d0c55140be02902c52b05353b0509d62b00360382e1513),(0x750b4840,0x10096,0x15af04d7295f12d97295ac0390311fd6490d4ae21fa54e5331fd03102983103951e03172a5146710d41fd2b22e950d2e41f32e82e72458fb72958272951251e0345520511c62ec2b25520d450b2016a51fe0728db5d78e65f30d220e7910311f32ea2e95d461d0b950d5120355107ae1be29b0640110d2513),(0x61874840,0x10093009200950094,0x10252ae51a8a405100f6ea2002002ae5da56d0b056d2e22b55120b00241fd50f2ab1fd50c2000292e15972d752903d6ea04d56850d2e01fd0400292da61e8170bc2dc51004d2002006da2dc6ea01f5d102781161e20003104d0122a0026a265502a953b89e02652b5715245c19ae54104504a2d30262b9511),(0x65074840,0x1008b008c,0x16b82995242af0258fc2af0b36406cc1f352429c04d7880145150290227cc2ad0132b12b174a2af74a86b53d2ad1fc0268ee82b86b53d0392a32b80505865d76480262b40385a08122ab92829c5551f388151a2998a41f45bb01304528502603663d)]

def blockj11 : List ProofJob := [(0x65474840,0x100900091008d008f008e,0x10176775242af04d2d564251e03151b0510225152ae29a0790122ad02b74002a055110a0702889899704d2d505153d21214294802502b01d5152122121fa02889861c57a2d574721202321802659501d53229c5291f42ab2c65d18e1ae52cb0515eb2cc51226804d2ca03b5fd02656d01304553b026595),(0x718b4840,1,0x130e1f3020510023a2e51492bac21f830b0a352030e55602b8815a825877551b0c41fd0260b950c07f03d30751f0380390250311f330d2e902b51e02e93d0517c401202630951f0396da29901729929604a020307586513),(0x69074840,1,0x19d12bd2bb2bb2ba2b954f0541fa86a0541fc90f96903c0775f30149432c52b305129902894c0512c372c2c20e753c2c458d1fe0c503063c1ff2c101203652f2b05112b32c02ae53c1fa2bc29750f2650361f72b62b9513),(0x710b4840,1,0x11f306d2e627103854f1f02400830388e7512031514a550382cc8111f20290125ac2ad0385306a852803853c05507b7f590f07a8db5d701602f52f1fa9432e48d20178121fa04a5f32e2689),(0x71934840,1,0x102504d2ad2ae0b37a27a20335da56d03307a5865d70162ab58620e51172c31a0b260a58d5125377640b305868b0b350b07f1225550502b28ee5110388d21fa1f902603650f),(0x714b4840,1,0x12787612ab53051e57150d3081fd0493090281f97c223e2ad27802030857104e5b102925704a5170120d223b04a6250170515b30515b36773055b18d35b1),(0x6d874840,1,0x179951402f5152ae01729960c50c2ad01c2a35190390261fc0242bc89885e01202b51a1f42a371b53004003412212b63c2e371c2bc02465c2bf04503503d5e2),(0x798b4840,1,0x10400b056004d04004d0b302b5240325240b35141fd2ae02f5158ef2ae0275978665158b202958201202f5b129e30a013017524),(0x418f4840,1,0x12a806d51e643510023a6251a06d04d63e03894d6cc0b302374a31202001d63d),(0x5d534840,1,0x19a15ac03951402a0145b102a31976131802b0c304a56d31602057103355202a02104a5d72e12aa0147c2),(0x65465078840,1,0x103202521204d04972358802f52d02a02505162402711452d32156e72358871011c11c57e5358af83401703e55e8605bd7f401f03e5540518605bd02e03b0d403b7d3a2086051703232376950e5e80325376243210250597f4a747572c511451111475731e511),(0x5d525078840,1,0x10325e304d08304d6070170321c61c611951004981351b03e5eb51b0599d05eb1c605132007a51202b32572358803e03176973811402f63a512),(0x65025078840,1,0x1020533524aad54b02e5e305202951b03351207a8e254b5c63206f67ee95e03c0296c611c02b03331f7706c70460400596c7),(0x794a5078840,1,0x10a909b51e58802a0a90271c15355b23242415eb60704d0d45b29630515880fb09b05158832453096305979c781),(0x5d4e5078840,1,0x102a5501c660767b81802e52b03e7a20518fe32007a5126420315881fda20117710624),(0x54ca5078840,1,0x1728522588a538311c65351c676951b32250b51252f0d250c)]

def blockj12 : List ProofJob := [(0x78ca5078840,1,0x16952fa53c03801f02e0596c177007f11d7b45c05fe7ee6a170f607),(0x790a5078840,1,0x16952fa53c03801f02e0596c177007f11d7b45c05fe7ee6a170f607),(0x754a5078840,1,0x10a60916940310275d402a0a653503e07a6076945b20282e179c65c),(0x74ca5078840,1,0x103b5940340385175a85355885ec1c35100590280690d251f),(0x55525078840,1,0x102972a71002a0517100240d508351e55e96331e510),(0x714a5078840,1,0x19ef11c75411950d03802751e03b56e02851729d8dc63a),(0x64c65078840,1,0x151232106c6b80590265125ca119748),(0x65065078840,1,0x151232106c6b80590265125ca119748),(0x4d4254b8840,1,0x102553c29832b02432750c29502b2985140590512c92ca0285b8a5a8035b80325376243210250597f4a747572c51145110172c532610a50f),(0x78ca54b8840,1,0x16f75310510805a702e51e0805889bc53505150e1fd0325d451e5272ca5531098f812255351c51c32a04e79c2a1513),(0x6cc390f8840,1,0x103e13191c50b5cd03e12d50b10705867082e5e105812b5125531097896531235255120c217151a67e3317716c177007f11d7b45c09ec52563c0725195dd12ca7712267a0305256b207290c07255351c5370c2a0d07c50f06f9dca0d513),(0x64c790f8840,1,0x15f433403165b54f03133352251e95b9182a31fd0325d451e5ab80fa2d03c2117a703b5f3689),(0x4cc390f8840,1,0x19e65242a6ac412551a0c20201600265fe7ee6a170f5330c207c57c95e),(0x44c790f8840,1,0x10385306a852803853c9180550c307b7f590f07a8db5d79941fa02f2c7024943),(0x5d9790f8840,1,0x15dd51b5a70800170519cf7b15125dd5535ab695131131512),(0x790f8840,0x100ce00cb00cd00ca00cc,0x15350510800275535ab03e13163153252805158808006c0352a150c52805158802b2a406c06c03b2fa0d25105350805685eb2d269c5129ee0272a0a5405155302e53503e2e48f80df0bf12251c51202b3345355b20805303340512d269c75408033552251e55e0272a008056c69c50b02b2a029896207802f2a00d263f)]

def blockj13 : List ProofJob := [(0x65078840,0x100bb00c400be00bd00c200c500c100c000c300bf00ba00c700c600bc,0x102506d52281360703865211783404652d02a5f201d5e372a71086e08305196331e5105c202a0250230125120176501fd6070386521178347105ae7220517109f105196331e51002a64d0517100d508305196331e51031d6cd01f5580432e401702601f5456b501753c03803d748a6829d53b01531b01603d01063f),(0x650b8840,1,0x16bb51254d01704975a5e712502912251002412250c01702459578829c1f32885120492951259973270342ca6cc512997125318530565125a6406c12712766f9e50245952ab3272985122a402e53caef60b6531239062f980f67012504d8a670b5ca01103151f10d76b0145a0),(0x654b8840,0x100c900c8,0x17ef55057108067b52456832e05162407a62401705910d56e9973188d757a56e02a56e0232cd2ab75e51755056e01f51d0320177d35300175dd0d450b2a36fd6d40286259da08064655e2a3a0f57e60786032902465f10a03d29250f),(0x794f8840,1,0x10a96688b20a902e66832b50c5e31be51705102a33d01452d3245148d70d456c0fb8760fb32e50e8d70d456c32402b64655e58802e25a9cb0d403151e53031e50d338acf63d2988530515b30515b30122ab0123055b107a3370285e2),(0x6d878840,1,0x16b86bb6a36510385925243235106510d559252432351002b0a90a99da0fb0fb71e23e5100240285410270a60a61fd2416eb61e07a5b37c803817151a0777cc6bb02b51a32316263a3267c802b5ac064929),(0x5d538840,1,0x15141c651e87156c2ad02a70b02859504902731802a56c1c601759203152702e57a05652d9cf7b151261e32002a90a1c352d997059318ab757a56e51b71e67b07d5318d407d9a910d56e85a13213202152d),(0x754f8840,1,0x10270a60293386eb561a090a633702733551586152851905103e56c2a503e2721fd2e51fc0350248989cf7b15120271c602a33601452d0510380122a502502863d),(0x71938840,1,0x101704902e60b0b305806c34212267001407d51f0232a2aad02b51e55e03193a33857e05133707a51202602502e32e0512c862405902604071651f04000f510),(0x710f8840,1,0x155e02b75c330530517512038080514059a550170492a329d0385306fa52801f02b64da0f57e2c860705904002374804003502151f),(0x750f8840,1,0x10175940340d412f07d01454e0270315278ff51b0170805545ab0d406c12f12f1c35102a30282a502f01c87e513),(0x55538840,1,0x152e87604d55e76034171002756e0240d50833406c40178d652f54e29533f33f31e33e0460245e2),(0x790fc840,1,0x12b654d74e54d5122d165252b2d01f39bc03d6680335122d40315301f302b2405227870500c857f52703d0337a559802535103e2a423f61605852757a0346ca0370432a32a403d53c051a5a51e69c8da0565985dc11205855567e0525db52586f8070c403d02b5125d80370502a62f310a74b04534a038ab634d689),(0x654bc840,1,0x1aeb1f10510a351502929f29f5359160a67871fd33733704a51501334952e34b56c03e7ff02e5150a623f0512a40526a534c03054b51c34a12502b03604a62652e78770232003005004a0360266250177ed03625d50f),(0x650bc840,1,0x13482af04002a02b51e5129c004e51f03701705802b54129c5e304d05103701702302b51f2ab01705576685f6ca0435ea9bc52867165003404e73dab499203650f),(0x750fc840,1,0x134f14602303151eaad51a57a8ac13603152f52b0510378ac7660380122980500370c29660146a318204e689),(0x718fc840,1,0x151e02603751251e0265123543530370250312e903151e5a8aad6a351fac101c02e29902933451001304a020352586513)]

def blockj14 : List ProofJob := [(0x754f4864c40,1,0x15b652e36503989e72314602656036764e60a50d1465140265b02130322b25610807cd3661fda711fd8140265b050b14667c50d76a05165d0396ba06e0267c0),(0x6d034864c40,1,0x114695d06d36305851402c5b002fa7b1460295f35b002803755606c7cf5db7cf14506d63e0295ca75a67c5237fa05803982c),(0x58874864c40,1,0x11f31461f3034914146a341465a47c42a35560515300395121f308302e89206c0346f85e782805506f69b36406aade05882c),(0x518f4864c40,1,0x157a03151456c36858614350f64051903414651b14351065054f0241fe50c65d800512638519a349b851f),(0x6d0b4864c40,1,0x1146546034914146a341465a47c42a303706d08302e89206c0346f85e782887806f69b3641f072350f),(0x750f4864c40,1,0x106d02951456858214614350d02965d029039519818a710c38fe81465d5871f00247c0),(0x74c74864c40,1,0x106d02951456858214614350d02965d519818a710c38fe81465d5871f0636829),(0x6cc74864c40,1,0x15ca2c85e80595560396c65635ca),(0x790f4864c40,1,0x15ca05906c3605558280398f365d),(0x44c2c438864c40,1,0x106f14011a9e755d08b53111a5c551451950e11a59306950d05b14003c61711a61051211a53764892f06c11a5e790193503704a66711768a),(0x54c2c438864c40,1,0x150ea1853717153105211780705252511a61711752311a905549),(0x6d0ec438864c40,1,0x183e259a850297d22a350d),(0x7552c438864c40,1,0x16219fd50e05820450b11752011a3737ac51c6c5),(0x5192c438864c40,1,0x151802f5c507252014a63e),(0x6d0ac438864c40,1,0x15127d002612217150d17150d670),(0x7502c438864c40,1,0x1a7952037162e94a)]

def blockj15 : List ProofJob := [(0x6c438864c40,0x100ed00ec00eb00ee00ef00ea00e9,0x106f25914a9e72a67216c55453702f953a06c05851b2a606a5ed53205b36f90e50e0c506c2f99df90b50b529a7951b1fe512037537023a1c05b12e0290ce80219e05205809c80291c2a67f507f5e76fd537770050114510a7951b1fe0581225c087806a78212e05263324b05263391ca0e51a5ad7fa06a7d4),(0x75538864c40,1,0x15b603237e5af58203b5202d102937d50b2b603b55d5657cd2b563e21368b2b454f5565522030311ff50c51b0346465c02d050b2d003b2b603b5195547322b55a42b42b354f1080240bd50c51b0342b303b37c1fd5c053353537b03b37b9af2b5524a195352b55a41178da02811965c6ba06e036781),(0x51938864c40,1,0x12b68e03817cd2d1a092d455537f5102b602738114652002738120850d03b38093d02751450e02937f64055d2d402951b5558e054f0340271ff50d96363802b55d7391f30345ca2d155520a7cd03b5e72d19cd5e79cd2d1516519a35555),(0x54c78864c40,1,0x114605b034914146a341465a47c42a305b55605153003951208302e89206c0346f85e782802667c52336406aade1f082c),(0x6d0f8864c40,1,0x10325e78692b38af20a0269bd65d1fd2005127408695282db2b806d3793792b737821102f1fa51f5198aa0178dc2a050f),(0x75078864c40,1,0x11f306d7696712b651b2b651251b7cd2b551960751464355e5828aa2b3034ae6a6e),(0x750b8864c40,1,0x106d7696712b651b2b651251b7cd2b551960751464355e5828aa2b35871f0a6e),(0x7d478864c40,1,0x152250e02724356537562d55480e50b37408356524060a09596003802b70a),(0x6d8f8864c40,1,0x102e06d5122a337a52254d55e65250b03951955e52002b670027654687),(0x4c438864c40,1,0x1a4e95014354657a76c8a60469c9541),(0x7d078864c40,1,0x151251b5ab2fa2a32a35a806ca3411c11c904748),(0x4193cc64c40,1,0x10297403897ca63e0293855107a038852014655501755d55203403b6405a467b51951b1fa51270b28878851a299510),(0x5d4fcc64c40,1,0x151299706c51266f76c31551050b3181fd53053102767b59766f),(0x6487cca4c40,1,0x10320251fd8e872a0790c293a6eb39151438e79f55214656c029256029a465ca049a4339095d5192b556d9bd0722b765d1fd2005127408695282db2b806d3793796b62b402f1fa5a038f38e2117152b9aea689),(0x5d4750e4c40,1,0x15202ab50b03404d0515242ab04d5240342af87203437d04d37d0345242ae03404d52401451503451b63723e5102ae36537c02e04d11c64e37b58803471f5b253353537b03b37b9af2b5524a195352b55a411752f11965c2ad2b3556524053031586a38),(0x418f50e4c40,1,0x10295a476c29c5242af02b5a45190315206cc02937d0346cc2ae29c5ca52457a51a04d51a014515)]

def blockj16 : List ProofJob := [(0x5d4914e4c40,1,0x139d14637f64014620b53d39d02920b37f55d50e0275336d551b20b51214214602938e51051255038802951b14214638852037f64002739c64039b50b53d63e53352020b5121420241435413912ac541),(0x554914e4c40,1,0x16a803b64054f03b1fd7ca89939a5191fd52f63a1f1ade78e1f103478e0348635521fd52f63a1fc0249288da56d5122af5ee),(0x78c914e4c40,1,0x156156164e03437d5545a45190315206cc52404d02701759704004d2afab71f355655637a02e51f6c69b851f512),(0x74864c40,0x100e300e000e800e500e400e700e600e200e1,0x19e97af35f36236952204d03152b9ac09364e25b25b8140905b023f58779e6c404d35f02976702b5b036220a04d51904d20a03168660a06c7b05300310261f05a056236136055806c0395450136b554d53c5ca5ca02663603189d06d7af35f2659ac64e36225b8140905b06bc0902587c035e5ca01736055582890403151f5290395ad0fe03401404035a785),(0x78864c40,0x100f200f100f800f400f600f700fa00f500f300f000f9,0x15b570068706c06c03b0712a375f1f006a51f5a336e2fa5a206c56255806d7af36d36c7ce6525205f558779e23c25878136b51251b5ab03f2fa2a32d037660b9047488652c860702603951203954506d7af53a36236c52e7cd093aef5190936bc23c08e25865c36b3625325123216b811c11c0595125ca0460697480399620340143671f0940),(0x74c64c40,1,0x11f32882b12b11f301701f2995242af04d6cc2af1f35247405335206cc5560346cc2ae29c04d78801451502f51501f5f35412ae2ad74a2af74a86b53d2ad1fc0268ee82b86b53d0392a32b80505865d76480262b40385a08122ab9282b929c9005248819bf29953d0460fe29f0265e2),(0x514e4c40,0x1010001010102,0x139f2af28801789e39d03437d03420b66f14239e29c52452a55051d2af53b3940171f30251f351a20a29c2af7a07c429cab3a6264e51b0292ae51203466f7885557cd78829c28801755566f53d29c0275ca52487151a52451a53d35399857a51aa6239628550c),(0x7cc64c40,0x100fb00fc,0x138538551254d0173840260375e751d3840273850320805308990115103873860142ab6d40532c56c85ee5122ad7c366861d5123270348fa6099e502459571953d5ac63806d5122ab70b3625122ab5505ca35b9e570b31e06c01351232101204601406951f2ab3275121377155100fe29f02f03401163f),(0x5d0a4c40,1,0x10712ad2ad9147b002452f5b13940270176e96380171f366f20a66f35b2ad071017a648fa68606f02604a5951fd5fc59731804a5df64402438a04a9381f11fd5fc1fd59702704a5df36238d5f555d1f10505cc55209204a56d03c2570241fa39004a9a713f04035f63b),(0x750e4c40,0x100ff00fe,0x11f32882b12b13971f301736204921252451d5142ad02902f52d01713f6ea02b1f17ca2ae3651fd0551fd1f11465195525a478e11c1fc02302f02882b29a2ad5196cb3985196cb1fc0281f760934904607f07f7ae1fa0331fc2ad0142ab07a1170140536ea02601b65a0260435ee),(0x7cca4c40,0x100fd,0x102571a51228904054d85d06e00f51f04051214251413fab95145ee71a2ae51a29c1f32ae51204902baeb8f11640225e29d138c5ee20a1f303953b01438a04001063f),(0x75064c40,1,0x11f338a7ce6520931ee51525b67b1f15140341ee51523f04d1f902625882b0265225da5df33c51925725804a63d01d63833c05008e51504d0905153620460fe026007026595),(0x71464c40,1,0x106d7c338b0271f351a5536eb55602e52402e76c51a07fada5123627c302e07f53d01703275aa620172855f8),(0x7d4a4c40,1,0x101706f0326f505b5126f239686651504902b86353d03424103451b05151955e52066f03907c02f541027546046026687),(0x550a4c40,1,0x106f01791406c74aa4d5501f351a04306f35f59504365209502756301170a03475c0375da014a2a3920261f0595),(0x714e4c40,1,0x12af3a074a39729a02b1f151a1f151a02b51a06c53d31e01306d75a8a029c05b0460460263580248df285513)]

def blockj17 : List ProofJob := [(0x70c64c40,1,0x15e77c32ab38334329c0317cc1f33622a25f39c0511),(0x64868c74c40,1,0x10320251fd8e872a0790c293a6eb39151438e79f55214656c029256029a465ca049a4339095d5192b556d9bd0722b765d1fd2005127408695282db2b806d3793796b62b402f1fa5a038f38e2117152b9aea689),(0x58ca8c74c40,1,0x15e78692b38af03f2b32a30122b32a32a35198aa550a0ba857d21fb0262a35a014339e37202f03863f),(0x78865474c40,1,0x154d8e25825202d102937d9ce0e003b63e65252068b2b454f5565522030311ff50c556034951a0f50b02e03b1fd2cd50d74055603437c9516fa02956e55d83402e11c3a303e5546425b20130340e09fd50b2047730e011a7ac58982d07774b3a2050acf21065c),(0x5d465474c40,1,0x15b301712501702b2aeade5243645157b33a350c2ae2ad5335353a503b3a59af2b55240293a45352b55a411752f11965c02b03455652452f026362011511),(0x74865474c40,1,0x154d36503989e72314602656036764e60a50d1465140265b002b0322b25610807cd3661fda711fd8140265b001f050024ad2829),(0x5d4a5474c40,1,0x15142ad02902f52d01713f6ea02b1f17ca2ae3651fd0551fd1f11465195525a478e11c1fc02302f02882b),(0x65474cb4c40,1,0x106d02951456858214614350d02965d519818a710c38fe81465d5871f0024036829),(0x41d34cb4c40,1,0x114602492765220102755265d0346f6a341f320a75a0315a0),(0x6d434cb4c40,1,0x102715915903086614fa7b7f103a06c7cf14503502676582c),(0x4902c838cb4c40,1,0x1a0ba857d21fb0262a35a0),(0x6582c838cb4c40,1,0x10e09fd50b2047730e011a7ac58982d07774b),(0x4506c838cb4c40,1,0x102f15515415451403c1539e611a593ad511a034117511),(0x5506c838cb4c40,1,0x12f80e00270c502754b03e53710450d0302a651c),(0x6882c838cb4c40,1,0x16531569062f97f5670),(0x68c2c838cb4c40,1,0x16531239062f980f670)]

def blockj18 : List ProofJob := [(0x64c2c838cb4c40,1,0x150b58da451228b9),(0x4882c838cb4c40,1,0x151205864e5db0506c7),(0x6c838cb4c40,0x1011d011c011b011a011f0120011e0121,0x10e09f950b2f767e7216c56210e050b5199f95126c102fa7a03e2a66122a66c105890b5259f56709ec8056c102907f5c05fe05007757f9ec6c15db5c00be6142595c502f14a14f5126bf2a651a3702f953a06c2a6a669f6a458b90e00e09062f92a651a0e00c51226d511a6b2055024039026034513),(0x41d78cb4c40,1,0x10e051438120879f0dd50d03b5145b251b93c2d151b93c6d503b0e06f61f320a512),(0x64878cb4c40,1,0x103b5272b603b93d03b63e0346400348aa0346bc5f303665c),(0x550b8cb4c40,1,0x172651e7021460273aa6c40272a39c17c0),(0x65474c40,0x10116011401130115,0x12b11f376002b02352489e5a459729c5240200252ae29c5ca5247f851a04d51a01451551902256052929a2ad5196cb3985196cb1fc0289282ad01d29c1f351a5536eb3a704d02e04d78852a3492ab0805308992ad21802a0133872ab02f01c02463d5bb04607f07f7ae0271fa1fc2ad117051059ae701c6c802601b65a04021039463d),(0x78cb4c40,0x10123012501240122,0x17005122f054d69503b07175f06a5107c45292722fa5b603227206e2e102a65c06c1f30325945142a35822a32d036b2fa0383769040380365a003951203d2e42ff0e050b03e23f03c60704d36b04d2fa03853c9047480138552e401752a0397c32a43a953c3a92fa03c2a00690385a001351d01736a53b02915802015714312504d8a69c954103c02936a0070341f004003863f),(0x74cb4c40,0x1011801170119,0x157a7005ca3a854d60a07153006903170d1f35ca52a24536052e12804d2450396ba02606e03562506c039aac03876672651e7021460273aa6c43a90723649c17c001f7199c876672651e7021460273aa6c40273a90723649c17c00395ca0592a306c3605558280398f35ca01351d76635d53b35d0561f004001103163f),(0x61874c40,1,0x12b10492d720a0b67b02075b106c0171f05152e004d51904d6f67c301f2d62dd20a2dc60a2dc14f86506d02f14a14f5126bf2a651a1f057f60a14f51214f86503414fa7b1f004e70d36235b01731e89f29c026046acf285ad1513),(0x68c74c40,0x101120111,0x102571a51228904054d85d06e00f51f04051214251413fab95145ee71a2ae51a29c1f32ae51204902baeb8f11640225e29d138c5ee54d01f0392b903751d54d53c5ca5ca03214501403652f03189d20a1f303953b01038a01404063f),(0x41934c40,1,0x102920b03a6400e074651b20b39d5120176ac02b54f02b8990205ee2ae0200171f394820a0175a46bb01d57f04d0b378829c6406cc02574a29c353020017025017a622882b102201d5e2),(0x5d0b4c40,1,0x15685685123278d76cc76066f1c654f04d5121fd53050d1c62ad66f2a81f804085a31e02601303832728800d01b02f6d401c511),(0x5d4f4c40,1,0x10b628c02a07152f5b10206e91f302066f13202a0b602466f0173197613180241fa7c23160208fa5d712706c0402aa7c2),(0x48c74c40,1,0x18f450daaf74a9986da51a02376263e01f70b28838a993010511),(0x718b4c40,1,0x101c0237c30a302e07f2876ea30004daeb563a62adc01305b70b)]

def blockj19 : List ProofJob := [(0x7d8b4c40,1,0x164e01c64e01705b51276251904002651202301306dab3299510),(0x61934c40,1,0x155053d01d01253d01285e8a029c05b0240689a4285513),(0x65074868c40,1,0x10251fd8e872a0790c293a6eb39151438e79f55214656c029256029a465ca049a432bc1f339095d5192b556d9bd0722b765d1fd2005127408695282db2b806d3793796b62b402f1fa5a020f01403daea689),(0x65474868c40,1,0x107901271aa435c426805107a5522bc8f90289aa3b502b5527a051e6240392121fd3b75c407a53c51754d5286b321202e3b7051122307a600518e12125f03b6a7320f0bc3b502b5520550330553b02c420c50f20f0133af3ae2651fa93f),(0x690b4868c40,1,0x152e2b352e2123796b352852e23f3bb64662e77d3b73779beae53790332c75e83ba6b32db05152874006d2b33b73b72b3a0112ea841fe06d5253b96b6a772be02f0361fa63f),(0x55534868c40,1,0x103226802423f5503c151e0490279be2680278060299beae53791223c25e80332c75f03c0a60),(0x75534868c40,1,0x15c423f55027175852e80602952e21237962e3c252803320f5f007a027265517),(0x790b4868c40,1,0x152872c2c20e78813b750b8680721fb8b62102c101204e0776362b0513),(0x58cb4c68c40,1,0x15e78692b38af03f2b32a30122b32a32a35198aa550a0ba857d21fb0262a35a014339e37202f03863f),(0x78cb5068c40,1,0x103254d2130322b38af21352e5282b391902e2c23c72b30515c002e2c302e2c22a302e61d3c651e5b26805169673c551412207d74b1316db01407726f63f),(0x4552c838ca8c40,1,0x17fc06f19e0ce55419e50b0ce1226983d902712e91151c0ce6981673d907a69812e07a51c96d6c53d77b9),(0x54c2c838ca8c40,1,0x1a0112ea841fe06d5253b9a0e6b664550c),(0x7542c838ca8c40,1,0x168050e6e85dd9673c5789),(0x6c838ca8c40,0x1013a013c013b,0x108e80787f5cd373a080ed50c52a05b90e3d650d71d1fb52305b3d60800e73d650d9e087202719b5151fe1fe94e02902f37106a0ed5493d5259a0e51da0b0581fb2a370d112a188689df1fb0246090542a69221fe1fe3d864865b5241fe0800543d72a352f11f51107aa183716c00585e17d26b202c0ed06a7d4),(0x45538ca8c40,1,0x107163806f5223de09525b25b79e5875286df6df7b325b5f023c50d3d13c823f3d15617675c16df6df02723f036a1d52262d24053c09503b9606d770a01d3d13c83dd37776352837502b2196ba1f00362c00246e626f3d950c),(0x74878ca8c40,1,0x103b2b050d55255223f0e791555d5283db5b22c22c354f9182a31fd3c651e0305bd2a351903674850b2023d81fe20203365b5870332110263d802f2b0024689)]

def blockj20 : List ProofJob := [(0x74868c40,0x1013601350137013401330132,0x104a71a0402bd6b58fd299a2e2bb1fd3bf6b33be2009d794c2bb3bc05156e3bd8f905155232461e05501207a6cb2ba2b95280322db05152851202b07a2100126365d72b954f0541fa86a0541fc90f96903c0775f30149432b92c52b305129902894c3b06b472806d0240362b050f2c03b853c1fa03d2bc50f5bb3af0042b02650710362b9513),(0x78ca8c40,0x1013e013f013d,0x15b50716a80805170390809aa2b35c42b53725170f00262b01f004e93952a6543d40325f591702b5f06bc8de3c550f6543d434652e09351e51909304a9aa6bc08e26f3c550f3d33d105b06d02e0393cd04e1f02b051160b2a301251d2b92b39181fd0550c30541fa86a0541fc90f96907a03c02f3d8024014943aae53b20c05826f1f03cf940),(0x75068c40,0x10139,0x10717ef2130408f102216402f63d0272ba07a01a02f5e20230405506420231fa5106240122b902e61f3c552d3c807a2b052d0179a052d0392b93462ba01f53b0322726fd2426d40286e62130403b82c021652d0261fc56805007d20050c6463b6a7305352d16702353c07f3c40bc3b502b5520550330553b02c420c50f32501b16450f99301001a93f),(0x550e8c40,1,0x107163806f01d6df23e3e301d77201755d3e411f5175f002603902424070c3ce3d30832715683ce52223f02a60b1ed03401123b5111f307101d2ad2b90395c43df5175b676352837502b7f496d5936c53e10362c002462521904906c16701e02421002f63d3e033c1f650c),(0x74c68c40,0x10138,0x16bb51228954d85d06e00f51f04051214251413fab95145ee71a2ae51a29c1f32ae51204902baeb8f11640225e202538c5ee01f0392b903753b54d53c5ca5ca03214501403652f03189d20a63801303d38a01404063f),(0x750e8c40,1,0x167f55dad33e359201108050f61e0837727a05f003902724070c3463cd23f03901426e9f051134671a2ad8f138d0272b35c403b55368062e5203e13725172ae04916402421002fa3916401406e1f07c5),(0x750a8c40,1,0x10402bb0931fd02902d23e024a3325b51425a0e771620a1ee3909a72b38351fdadba27abb0a60173475f030834702b07a0305f03b807a04e2b63dc1fa93f1676903b501a3d0511),(0x74ca8c40,1,0x107102376e2b352253c5173ce3cd0511763d106d3d00510391fb06a5493cf1f002b2b050f7af3cc0511763d105b06d3d00510391fb06a5493cf1f002b2b050f60b0122b9aae3cb0042420403c72b0785),(0x65064c78c40,1,0x10251fd8e872a0790c293a6eb39151438e79f55214656c029256029a465ca049a432bc1f339095d5192b556d9bd0722b765d1fd2005127408695282db2b806d3793796b62b402f1fa5a020f01403daea689),(0x65464c78c40,1,0x107901271aa435c426805107a5522bc7a00392121fd3b75c407a53c51754d5286b321202e3b705112232da600512c63e7a7320f9dd3b03262c420c51120f0133ae2ca2651fa93f),(0x690a4c78c40,1,0x152e03852e2123796b352852e23f3bb0d53b73779beae53790332c75e83e86b32db2ee06d0383b73b7038a0103ea840728163b96b6a7707802f0361fa63f),(0x78ca54b8c40,1,0x103254d2130322b38af21352e5282b391902e2c20273c72b356852502e2c302e2c22a302e61d04d51e5b26805169670583c55141225a11316db01407726f63f),(0x4596cc390f8c40,1,0x120461061007a08096d6c53d750d),(0x4502cc390f8c40,1,0x1a0103ea840728163b96b6a77),(0x6cc390f8c40,0x1014c014d,0x10805cd37351b5a751d5141fe5255cd5141fe5250273715253d525902f0f068050e6e85dd9673c578996b0581fb2a370d2c458d1fe0c503051291f1fe19c51205864554150b3716dc19c51225967e08f03d22e86806f02405565f9ff07211d64863c15750b59311d7d26b29dc039a0d513),(0x459790f8c40,1,0x168b1fd23f5285140395280518e003c23c50d01d27202b76352837502b6ba1f00362c00246e63dc0273da517)]

def blockj21 : List ProofJob := [(0x64c78c40,0x1014a01490148,0x104a71a0402bd5c403851927175852e80602952e21237962e3e952803320f5f007a02726551703226802423f5193c151e0490279be2680278060299beae53791223e95e80332c75f033ea6002932402705501207a3370285d7017ab80d50292ae2ee02b07a2100126365d72a8ab83b003872c03b03e8813b722e86806f8b621007b01207763693752a0382aa02903503d2bc50f5bb3af01b29b2650160362b9513),(0x790f8c40,0x1014f014e,0x10272b35c437251726f51751d3d423f61d8af2b37a35f003c6073d401708004a5172c303e03c6070172b303d5e860b3e750d0e72c22c30e72b357a3ea02e55d54f19950d8e602f3e702494351902b07a03c8ee5e28552e403857a6159182a38fb51e0305bd5190367482021fd2037f5202a2d03c21102603b02f8dc6892a83d253b07a20c03c07a3d201226f04002f2a063f),(0x654b8c40,0x1014b,0x10717ef2130408f102216402f63d0272ba07a01a02f5e20230405506420231fa5106240122b957161f3c552d3c807a2b052d0178f356e0392b93462ba01f53b0322726fd2426d40286e62130261fc56805007d20050c6463e7a7305352d16702353c07f0819dd3b03262c420c51132501b16450f99301001a93f),(0x55538c40,1,0x103202901d29501123c0246258d603902423b54e1f307101d2ad2b90395c43df5175b676352837502b7f496d5936c53e10362c002462506c16701e7a521063d3e001a33c02463d),(0x754f8c40,1,0x10270a61fd0776d41faad901d0511fa52d0270a61fd2b92ad5f034702b0307c71fd07a2b00285e22b93df5140a65f05e30305f03df3471fa04e026125a397ef0285e2),(0x750f8c40,1,0x102b55002b3ea6151fb8320300369aa3ea6151fb83203003651760b2b32b960bab83cb02802f04087389d),(0x6840d435040,1,0x102553c29832b02432750c29502b2985140590512c92ca0285b8a5a8035b80325376243210250597f4a747572c51145110172c532610a50f),(0x6440d435040,1,0x151e0305151fa8122ad1fa2ad1fa2c981320f0330b9026a2929c04d7595b87ae0bc2c70bc02971f2c80385b871f5e38745b86e710d2c402665a),(0x7484d435040,1,0x103a51e63305653c85b6a418502d0595e3a742c76e702b3280506508745b801f6e701775907c03204e030513),(0x7886d435040,1,0x15352d166895b03e5ab07f08f0262b60df7756465ab20220391b50e57156c0580c003b1fd5ec1082d00272d404d3f050c3f305808f8fe5ec5fd02952505008f07259351c5fd0809e268d8ba50b1782a41fa030adb0bd513),(0x7486d435040,1,0x10305b007f01f02614636302e1fa3f050c5fd02e71f7b104e5b803381476a5545a866654e),(0x78ca1875040,1,0x154d2b52191f194d0321f18e75a72db21650da5f5143f95201f150b3f751e0313f73f855305150e6400252b582e59451b02b5353f75200317247281f10513f750b55302950e21221267c535520594a125190805168f85a13f6adb52f2da513),(0x64c61875040,1,0x17602ae9132ab52d51956e04d6eb51a0172ae53303b5545205b304d03b03e1f152072351a7230340d453367c732ada01c515),(0x5d4a1875040,1,0x10273fd3f907a56e95b0173f652d0295943f902b3fc02b3f650d07a2da52d02751e5205193f93f956e2d452d),(0x518a1875040,1,0x151e02721956e3fa5335526243bd6db5100406375122192192150262dd5a0),(0x510a1875040,1,0x13fb04d3fa04d20b75e5170293fb3fa0513f73f87f980420b5b35b356e)]

def blockj22 : List ProofJob := [(0x65074cb5040,1,0x172e16516503902e03157e5120397f82128fb0275ab2b28fb5ab2b25c172e0290392b254f07210952803b83503151b5dc01f1fd7c7),(0x69074cb5040,1,0x10320594024027d353030808033050b0d450b2a31652450295309af0d403b7d3a206b303232376950e1090725e82c675754e),(0x5d8f4cb5040,1,0x10275145140805350170800177f95920345fc21351e0556d807320125705840607d50d03307207d56d01e2130261fa03003502f242513),(0x6d034cb5040,1,0x102f72e02f55d7450300360580353635530275d867a1c51745491086a2036058a0016106f9a66e6),(0x5d4f4cb5040,1,0x11c602b6422e70170515242130513e21c350d1c616c3e25522017a52af242511),(0x61cb4cb5040,1,0x18b29000386f902e8315eb51b9491f1512),(0x78cb4cb5040,1,0x103b27251e95203b16c554245652ac4a72),(0x7d0f4cb5040,1,0x103b27251e95203b16c50b245652ac4a72),(0x554f4cb5040,1,0x154d51401d0d50396a82570281fe54e2e721aad254e),(0x58cb4cb5040,1,0x11f372e9490d5a0321303407216a517),(0x79cb4cb5040,1,0x10321767c803117668b0345c1),(0x59534cb5040,1,0x19c68815286512e7363035517),(0x79db4cb5040,1,0x15221fd5e802907d50da53),(0x558f4cb5040,1,0x152e12804d2450396ba02606e035625),(0x6d0f4cb5040,1,0x11f372e0d5a0321303407216a517),(0x514b4cb5040,1,0x102940587227240440301f242517)]

def blockj23 : List ProofJob := [(0x4d86c838cb5040,1,0x169969911d3ab50b52040c537080553a1216c11f06f16b02616f513),(0x6502c838cb5040,1,0x10e09fd50b2047730e011a7ac58982d07774b),(0x61c2c838cb5040,1,0x1520594a125190805168f85a1),(0x6902c838cb5040,1,0x16805169670583c55141225a1),(0x4506c838cb5040,1,0x102f15417117016f02f51b16d58016b9fe055117513),(0x6506c838cb5040,1,0x111d03063316c50b61f02711705511f50f),(0x5cc6c838cb5040,1,0x1080533029525205080525029699),(0x64c2c838cb5040,1,0x10e07ac0806e11090e46bd51c),(0x68c2c838cb5040,1,0x15531098f812255351c51c),(0x6186c838cb5040,1,0x168d8ba5a1),(0x5506c838cb5040,1,0x16e8030058520107699),(0x6842c838cb5040,1,0x155350b51472056f),(0x6882c838cb5040,1,0x13245dd72117956f),(0x6c838cb5040,0x1017001790175017a0174017601720173017101780177017c017b,0x15c519440b40a12272011d51c02fa7a6995db1079036995dc02f6400df12240e50b2f316e6c06a240d02b5a15a116c02953705008050e2f351916c6c00585a17206995c268d5a15ae03d16c6cd21c16e61f13102720205578255851b20507216951077102b5452a661b5d102905208011a2050e405051c02953b5537208ba51c0550dd06f0772f3513),(0x514b8cb5040,1,0x12723a31f150b41053551b2fc9f567c7f95dd7f90324099ef5122725c41695174103c716c52850b5c416956d16c16c5525332a302e16950c),(0x5d8b8cb5040,1,0x154da0369951b68b5942fe0273c703b5dd37c37c0809af0805ac53c6406690df02e3c75cd02b52003c0d20242e116f511)]

def blockj24 : List ProofJob := [(0x64878cb5040,1,0x103b7022b65ab91b95ba0f0276165205f47755352a35202d40312408a540f16c2a302b03a02e0311fa626),(0x68878cb5040,1,0x10325ab03e69902e51e080588a0351429b56e27203e5546420515b25f475e04e2a00242a1513),(0x5d8f8cb5040,1,0x152288451b0515dd2e468b37c5206465d49522e503b96002b0d250c),(0x6dcb8cb5040,1,0x15121f32d44123012b58ff6b00cb28f51e2401748333020325eb51b712),(0x5d938cb5040,1,0x151403b5565520802e40170800e77a42031fd05820550b9b707d1ff50f0351fa02f02a210513),(0x75cb8cb5040,1,0x10308e87022728854110272a3032033a65038560),(0x55538cb5040,1,0x154d51405158251454f27202620304e1ff50c0df2ec210781),(0x514f8cb5040,1,0x150b4100380322725c41695174103c716c5282a31052cda2c),(0x750b8cb5040,1,0x103827251e95203b16c5542130d52452a310802b0bd54e),(0x718b8cb5040,1,0x10802e416c6462a368d8ba5a108f5b2),(0x71cb8cb5040,1,0x102741102716c9da56e02e2b65351f1029a67),(0x4c838cb5040,1,0x112208f0726c017280f5b301610607670e),(0x79cb8cb5040,1,0x13013019ef53d03b56e5142a303b582),(0x79db8cb5040,1,0x18b251b2d140f8a42a32b2560),(0x79cf8cb5040,1,0x11ee3019ef53d56e5142a32b2560),(0x5d538cb5040,1,0x15142b450b67b5b25521ff02fa2c)]

def blockj25 : List ProofJob := [(0x7dcb8cb5040,1,0x11f361e7a602f52b4122b602908f29120f50c),(0x55938cb5040,1,0x15b654d5d42b527206e2e102a65c),(0x550b8cb5040,1,0x11f372e9490d5a037f4528),(0x71cf8cb5040,1,0x11f34114132b62135355192a3607),(0x7d8b8cb5040,1,0x1a032a308f058172a655b2),(0x518f8cb5040,1,0x150b52266903d02779d03652b),(0x650b18b5040,1,0x15af5355c002e28e02e30d4045d4712),(0x74cb5040,0x1016c016b0162016d016401680167016e016a0165016f01660169016101600163,0x107169d63854d8ed52803201f94787451024540140014602317617651403402f5171f30381468005e88b290071203831d9c802986c0265c112856301152d60803140502b64e01f24251701d72902852f02f51154d0340285866255712b203407201c07d5d76722457d608f16555855d02b1461f1ade03554e5450389c805586c0265c12e761b52a0135bb1612100280116e6),(0x5d4b5040,1,0x11f802a0136280a694d8d73a352d02701741f02e54b41d52d61e9156a555e01707a37952d02401772355e01759756e2a802665055403b07a56e1c350d0d252d51403b56e41e0513a152d37c41d05137952d03158883437c21c5fe07211702841907750f01602403841741893f03851452802e52851a51937c3a65af53551237c0d252d01202600dab202831a511),(0x78cb5040,0x1018d01840191018f0186018e019301820195018701900183018c0185018a0194017f0189017e0188019201810180017d018b,0x107196e63803252e519027a6776907175f06a5104094088845f18845ac02754f05120326f1ff50c8bd79084083f05103b5600272b61f12121080bd50d1f15127d92d17d851b51b1f3a5f02e2721fd2a31080bd50d78f0392e40380512a310826f0bd50c6ed2ef69d4077505ae5a302564a0122fe0d50d537cab52e152d8552e401755803d1282ef01754501d53a1645322a352901352a0172a35bb02821008c26f626),(0x718b5040,0x10196,0x161e56e51e02352401c04002351a0237c302b1f3020510023a2e0406f975e1fa51f07f62402e07f2876ea0b64149470245df7101f391551a30b02e51a53d0233536d30403bd94762442128a01202e0400296242af04064202851a21302553b21302351941f94b01302e04d2187f851a99302852f513),(0x6d435040,0x10159015a,0x101602b0330511ee51510d29c0175241042af61e3f31ee0285412ae7f33f216710a52d1671fa1fc2ad29c65053551e52407f57105156e2589163f302e07d3f150c1fd5b30561fc07f0585dd9a820052d10d01152d10d0562ab3f25bb51426c05893c0330bd1222cb0515fd03b6666322d70261fc56805007d20050c6463e7a7305352d29500604d715511),(0x4d435040,0x1015801560157,0x101605002b03302757e0265df3f102660307c51502055d13502004d5b80f455d16704d5b804101307c04d50f07f07f0201fa1f95150147ae53c02607c50c3ee29c35305055010a02607c50f0417a62d134a7a60290f401710a03801b07c7c652a02353c07f0819dd3b03262c420c51132501b16450f07f07f7ae0271fa1fc2ad117051059ae701c6c802601b65a5bb01b01d32501489c),(0x61875040,0x1015e015d015f015b015c,0x10252ae54d72453d05102802f54195b3f751b3f750b51b0b02df21699902221650c21994604e5df56e04021964e3fa75e5df02a56e53c03d6ea57452a01f51d54d2d921953355321952852e7242190d45fc2a33f266662551428f55e5eb20b5cd52455e2192a366663201701d53b29c03d2b92d450f),(0x5d4f5040,1,0x107185302b5f121331d0555fc017ab807a1fa52d0393980172680553f20178605df040acc1f11fd26898c02893712802a02010d07f0550285df0205fe5fe05007307352d1fd6d820220305820550b05007d56d6d807320125705840607d50d07d56d1fd1671f91f763a01529701402812f511),(0x6d875040,1,0x101301c5e35f104002921256e0407a003856e02029c0236da7122bc07a83401452d0202a35b62db03803e51b95b0343fe2167570dd6260515b674602721602803782921603d5e2)]

def blockj26 : List ProofJob := [(0x70cb5040,1,0x154d54d02e3e203b1fd64802e2e41fd02c37987e5110552e50383e20510805921220275520392712e62716152cb3e25287a201712923e3df50c3eb6b003923e50d02852fa3302908f02b1fc01a0241f71ee210513),(0x718f5040,1,0x11f30270710250175b676352e95102e31a41002756852502e31a41002787608037e56c02f08e68d05855651b5a1342ad27572b25133eb02ba0701a9a52ab210513),(0x510b5040,1,0x1417aec04d3f552d4153e240572786051741431d0407295244140d5ab727203b0348605174101695176db3df50c4133df01a04e0775136f20140282a87bf),(0x550f5040,1,0x10401f34269d55f15192137465611f157e53d0d51fd0551fd0d51280282108985191fa52d3f201d1fc0289282ac16001a595),(0x514b5040,1,0x151e51424165152d03979e52b6fd0285170140285984180407ab57102756803d41910d01402803612550f01298634102812550f),(0x798b5040,1,0x153c80402823e50c3ac0121f10273015b31761f10265b30275af56e1ee02663a4230132ab02803d6c8),(0x7d8b5040,1,0x142304002752f54e04071552d0402af21303b71201739842505107f624ab342102425d020511),(0x5d0f5040,1,0x10b604066f0407f85f153c21301742741456504a52dab733a3151ee0775111fa2aa697),(0x79975040,1,0x10120402ae02940f5af23e52d02740f1fd5e85da52d29c8d3515),(0x6d034cbd040,1,0x102974553396603802b03e10951e6dc6a9122034945),(0x61cb4cbd040,1,0x10271f361e5dc2e96f951e02e6a90322c950d),(0x58cb4cbd040,1,0x152703851e6f964f03b517),(0x598b4cbd040,1,0x102940503803b5dc0323e3109242517),(0x6c838cbd040,1,0x11cd37003c03e3da59307251c4301220720f036d54c8e95540b005861052052056f62c62c1223e450b07240d08002f42e42f5dd02b08051a07a03d80b37050e32402b11f0775d00726a663312207a67a56f11754c11a1546a20b09ce10650c08f0f03704070260696c9),(0x598b8cbd040,1,0x154f5358e252851e50e56c1fd5dc0d572a4329ba03e8173080315522ec50e1c64321fa54c4314315c456f),(0x598f8cbd040,1,0x154f5357f452853556c1fd5dc03203e8173080315522ec50e1c64321fa54c02b03b5bd)]

def blockj27 : List ProofJob := [(0x554b8cbd040,1,0x103261536e0275d48ef33851205156f33859203b0bf04e54c02733803b04e54c30803b03c52f26f5d0),(0x454b8cbd040,1,0x172651903e55d05151263751203830455d02e52890903056f3a903b51701633529209404e26f513),(0x6dcb8cbd040,1,0x14121f304a06c7280314325548ac8fd6b06662d25a0),(0x71cf8cbd040,1,0x11f30380293e45353007fb55d61d8af06c9cd510),(0x7dcb8cbd040,1,0x141203b1f302f52b43461624064f2a303b0bf03b510),(0x55538cbd040,1,0x152271b5827285123dd03b03526f3e150f),(0x5d4d50bd040,1,0x16690292b303b0bf5a78e024033803b56f437a11a110386153382b303b4392f311d11d4380f037033507706f6c90160268dd09426f513),(0x718d50bd040,1,0x151443a0a643b5af33550d43b08052558633550f6a857e0295801f70355da335513),(0x7d4d50bd040,1,0x130433554c4373380282d25410a633802743803e6fd07203e03033550d0200977f026f028937),(0x650994bd040,1,0x127f0291c655252481743203e52451943e50b5520295350291c655227f02924501704e56d67c27f05133b71f55202950e30803203e55243603e8173080310290505522ec50e1c64321fa54c1c650b30803e5520502421fa02663d),(0x74cbd040,0x101aa01ac01ab01a9,0x118468b031517533143517405a0951e5dc6512451095280176520295c10d45140261439d868903861e0d405118e2728df00f70902b03951a52fa2606c03103951a0267cc06c36102671b02985503805503302424254e03b6f980b0d103b54e52703880354c2722e96501460320356ca6b46520555c103803b6f95140720d103b54e51d10953b0140d802a3fd02604e428242513),(0x78cbd040,0x101b501b301af01b401b201ae01b001b101ad,0x11cd5f15ac36e0435624353dd36e03504e3e19398e056858251e0322a303b0bf56f05151424052893b3042d15582cc1f32cc0383e42c950d06c55554550b69403e7250270380235989ac63191703b58752f26f82742c6b503b40843305103e03252002706c3000275f45600255298f42955d103b6f90270bf0d104e5d024552703851e6f964f03b51703b53b02009702a40502603b06926f513),(0x550bd040,0x101b701b801b6,0x10230400a633863703e5123389ab7091f84363380aa94d61e52057e43c02761652005102f5860a351109f0510a351e6d50a60510a37105ad02661e0d405118ea11a112728df00f70924157123e5100292721f70270353355110262a86b351e51b51a02e0d53380a663703e5123380510350a050c43612801206100d0a003501501a511),(0x718bd040,1,0x1040418ac205190006c512a2e38b7620a36f93e45e82c951004064202851a8880a05102cc66805103b5100515e875c61d75e5170512920240a050f06c0250295e81fd51e5dc02e6377a69d02e651006c8d90240a0511),(0x594bd040,0x101b9,0x11fd241a55aec0a65154408e70505245af18e03102955202a71c56d05124164f61543f01d04e0145d71fd40502b33971c5170325351fd53551e56c3081fd0a91fd51e5dc1fd6da52404053b02a6f4595),(0x550fd040,1,0x10299bb0295e804006f5f15f1acc0290406df6df02b01103502370c29655dab824526f3e154e2955338550d52720142423e154ea11a1127201452f02624293703964c02243f3593e17c5)]

def blockj28 : List ProofJob := [(0x70cbd040,1,0x102659203802f3e150ca552411c655208302902a12e55203924157108323f27261d02f3356ab42a0512419ca23f6b01ef7a550f6f533f27202a0241f702f26e3e1513),(0x718fd040,1,0x152e06f5b602503206f5b650b03153502e6a803389208356502e2960510330af50d29506f0b008067a6e1a4d06952f0af51142a33c1f709c069511),(0x65465071440,1,0x17602ae9132ab52d51956e04d6eb51a0172ae53303b5545205b304d03b03e1f152072351a7230340d453367c732ada01c515),(0x64865071440,1,0x15508fc0121f35508fc53d0172ae02705008e55651a2a05156eb8a42995f40322a351a7290328ed81851a53d),(0x654b50f1440,1,0x15b65192d82d920002780c5825332d99245282d94475270bc5142018672bc5172dc2d85e8),(0x6d4350f1440,1,0x155d514a1b10b029a3514f54b14f0515120341c116406c0308e757f14779d17d6e6),(0x5d9350f1440,1,0x154d51a02920a64682e56c52e7242190275fc0d47b007102e510),(0x6586cc390f1440,1,0x15205945cda12519080516a4d),(0x6542cc390f1440,1,0x10e05ff11a5ff0295c07b451a),(0x64c6cc390f1440,1,0x15207d1a19520512),(0x6506cc390f1440,1,0x102f9b65615256a5512),(0x6cc390f1440,0x101c701ca01c901c8,0x18805ff50ba1b06d14750d44d5100c544955605858214a55665155514a5568a7a4755644c4506408805ff61788955553317150b44f53344e171554030a357d01710275e102f52902f14a51914f5e75d11741745191745205121cd77153b0306578166576576570550dd52f44a513),(0x60c390f1440,1,0x16f70325fd03065167003267044b69503254d5125566955fe76f3f38e85c602b83113506c654a2f6f76f717451b69576f76f3f35108bc0293f305806a02863f),(0x64cb90f1440,1,0x19242005881fd50da5f0c5a4854d2dd2dd2dc55d5a84524522b25102b551b0315eb51aa4856c3ea4518ad51403b0b951503b51a2b22d870d),(0x718f90f1440,1,0x10295a845545492b0325925350512cc2cc63751b45302e5543f750b55352003307d02659802445050c),(0x798f90f1440,1,0x11fd52250b4570294545dc4575358b2031637422ae45542dd787512)]

def blockj29 : List ProofJob := [(0x7d8f90f1440,1,0x15655655eb2cc2cc9ef52403e5565a19ee03e225436515512),(0x5d9790f1440,1,0x152e56555651b03102953d03168b7245fc69580a512),(0x719390f1440,1,0x151e2cc2cc5335354533f80315143f73f855353505103302b515450510),(0x559790f1440,1,0x103220a6b302720b50b20b8b220b03153d02b06c7b02da510),(0x799390f1440,1,0x11fd50e0fb5350315af051422ae45542dd787512),(0x7d9390f1440,1,0x103220b52051a2cc2cc5eb5246940313a351510b512),(0x7d9790f1440,1,0x152e53551b51e67c5145eb52403e071512),(0x64c790f1440,1,0x12b35f460a2b321267c53565703c03b0262d806a511),(0x759390f1440,1,0x103256c53d28f0270a657151703b10b512),(0x759790f1440,1,0x152e20a6b351b8b272306c0272da50d),(0x4cc390f1440,1,0x18a72a68a701f02016087c541),(0x750f1440,0x101c601c401c5,0x165151902b7008e120a51b0270315925240d407179e54e52a0297b05e803270003e07155e03263786506d7d551a51257150b20a50ba48919a475ff5120245d62a303270003e07155e03263786506d7d551a51257150b20a50ba48919a475ff51202d44550c51d2d68006ca89f03829c53b02834a44387389d),(0x790f1440,0x101d601d101d901d301d501d401d801d201d001cf01ce01cd01d701cb01da01cc,0x17008bb03220751020a0405127d603f20a55603202905b51202520a70082e58204055802b54556c56c67c6944560272da50d53a02b03270003e07155e0322dc02e06d10b51201f57150b20a50b4455175322ae64e7402a351a2a353d85589f5290169446f707f91202e06d51a5d19126f88bc52f6090129a52d85a0),(0x65071440,0x101c201c3,0x15552b102a02004651585455002151531e02a20a02064da6401764da4d5550268a029c02705b20a06c03b7639bd60a06d0346165125f42a36685120e05ff11a5ff0295c07b451a03b57f03260a20a0d47b0aef6165126430346167648005688ed8189e50308e757f04e57f0275bb04001604a0109a3285513),(0x5d531440,1,0x153c02a51270020b03151a74704a6ea5c452404954f0275975521fd597a0953d8fa63a02956c5971fd51a63703156c5978fa63a29a04d51902755266f04d54f64f0285df0321f172453d0327242191f153d21652d85a132132028929),(0x794f1440,1,0x156c51955272a02652d1fd52045a54f8f951e524324a4d50b5526a852461e5524540315940fb5351fd53533b33b1fa6ea02b8fc57a54f0518044250510c85150514253086e901704d57a05152404d53503151e02b8040316db5150122d730551500f515)]

def blockj30 : List ProofJob := [(0x6cc71440,1,0x102566850d04d5245eb0120260585980270125190125c102604002a5507f08a002701202b51503d75a5715245c19d802673f89f89e02652b5715245c19ae54189e02652b5715245c19ae54164c02004a058ad1513),(0x518f1440,1,0x1458a7302b7476246b302ba64a6402b6cb04d6a85205335526245126eb7472e05e86eb5195e82e004e51045a04057e74762441870057a28a02351a1f81f803d02051f),(0x7d4f1440,1,0x10405141fd02920850d1fd52004a2089a920b05104a51502720b57150d20b20879f20b92b51e8fa63a56151a51920b20b04e5b10292ae54f5b30515eb03082f0512cc5b302a0125920313a3515592031a3e5b302800f52d),(0x754f1440,1,0x104074655202720b56c5195526e951e1f103ea076ea5141fd7f233c5b31fd63e56150b53c54f51e52402b28a0275147c757a5920a60310307c75920310307c73dc51585f020515),(0x51931440,1,0x167b2b502714a50b51b88550b20b88514a51b45388502714a50b51b20b8855542b514a51b4532e203154f0310b02b21fd50f5d351b5e75195560241470b050f0b020750c2ae20750c),(0x710f1440,1,0x103224153d2cc08357151702f51255e02b42575c1f178751224151a1f15147871fd02f5120515eb2cc75c20b20b5cd52402e6d85a151201f20a9d52a304028502151f),(0x714f1440,1,0x145920b04a51745833c51420b9ab54e0292ae45805156182f0512cc5b302a4594580514533f85b305120b5b33fb3fa0513f73f87f980420b5b35b371502854100f52d),(0x55531440,1,0x15197c37001fd51a05152f63a53356e02420b51420b52420b03153d87354120b05152402b58654e2d733f33f01731e288046541),(0x7d531440,1,0x104020a02954f02759745833c1fd33c5af02402e63a6a85da04e63a2ae7f25eb53d5ebada5b302a13200f52d),(0x75531440,1,0x104020a02b20a1fd51a05152f63a53356e20b02b51420b03152487354120b0515240318735412d7854022515),(0x6cc390f9440,1,0x16126b082e5fe50b582a3d52565151290c51b82e5fe50b53362144f44e05845d55661215503e08f03c07251b5c55120725227fe5825cd07244c45d51ba768a808015558654945f45f03d50b5fe02f1fe15551250b5121fe5cd1fe653520a7650b45d7386a65256b0055449864511),(0x790f9440,0x101ea,0x1a301f30407642435201f17a43a603177552402f5125145a8a300257395eb5a73c702e56850d02f5125c468751b6710381f051703d45b50b5125ea55402f03881b2fd50b0721556b003c2da2b04592a078593b2b35926215945cda760162fa2da4592a01f07911582fa2da2a0459785),(0x65079440,1,0x11f32895100273b556856856e45e02b24057c02b5146d573253302f95327845b2e80276877c45227321f10276210381f393b50e02762186e07251b5c55120725227fe5825cd07244c45d51ba761582fa2da2a0459785288ab52d428901089b),(0x750f9440,1,0x15af0515120237c88fd51b91951ba088320306870325e81f32b35140721fe50b76404e51002768751b91951ba0883202d686527023517a5967152f04e6e50382e81b59d801c63b),(0x6cc79440,1,0x128c28b30428f02502b5af10d66559851452767102e2a38a808015558654910d2da3016655115270280235175271b29d86e528f0255af30166573c45b52703d023517a5972552f04e6e510d0168520232d40a0010285513),(0x78cbd440,1,0x12a32724088f5038023a262db03d0407a451b75b03856004056896165d2be53c2be32f02f7480402a302e5a403a02f2bc0246260172a605844d9df55607215402f46080712b32f12267012212b63c05817132f0296708b99a62560240dd51302046404402f0dd8dc207513)]

def blockj31 : List ProofJob := [(0x6d8b0c80,1,0x101785d05b8e71f009505103e1f15f05c502424070a02e5684546505304545fc1f00391bc0245df0930510932435f002c0246320515301f19da45464f2431f160b1bc7571ed9997e8686),(0x6ccb0c80,1,0x107176e36c46646505b01741b0174650172a30125a42a3ae6a6e6b8a784679fa2a687d7b42f3a8159a0160dc00d26f06a1f003a940),(0x754f0c80,1,0x152e25a5f523f5195f50386151fd03e0870264000244681ee26f513241a553382cb0515f012804d03b1f19690276d91ee39046650f),(0x6482d034c80,1,0x114695d06d36305851402c5b002fa7b1460295f35b002803755606c7cf5db7cf14506d63e0295ca75a67c5237fa05803982c),(0x5d4ad034c80,1,0x105b1c71c60141c902951408b5ed6fb7c908002351709b5540375231c602709351b19b0371c350f12f5530271c850b1c55239f3667037513),(0x7542d034c80,1,0x102f72e02f55d7450300360580353635530275d867a1c51745491080726a2036058a000341619a6625),(0x7182d034c80,1,0x155d514a1b10b029a3514f0341c116406c0308e757f14779d17d6e6),(0x7482d034c80,1,0x102715915903086614fa7b7f103a06c7cf14503502676582c),(0x7d42d034c80,1,0x102974553396603802b03e10951e6dc6a9122945),(0x7886d034c80,1,0x1a0487a56f7255d87a967d9f7549),(0x554ad034c80,1,0x106f02919d1071070589eb02905b65094503c5e905804e02c937),(0x754ad034c80,1,0x105b03010703a9eb02905b65094503851e51c0ad06c9a46e6),(0x5ccad034c80,1,0x108e58d6dc76d519a8206f037023039032513),(0x78c2d034c80,1,0x103012b0f302f1ca26267a06c0300275e90260321080246e6),(0x7d0ad034c80,1,0x1a0487a56f7a967d9f7549),(0x7d4ad034c80,1,0x15461c66a351e52403c1c003803402c01104e08b037513)]

def blockj32 : List ProofJob := [(0x54cad034c80,1,0x154602072d6f45d80e103502c02318b7d4),(0x5886d034c80,1,0x1a8361651c014035734),(0x6186d034c80,1,0x1519474ad525f0551b273f),(0x4d4f5074c80,1,0x11c18ed07202d531514a532d955d6435282b267d55287451051b1fd51b4765c60bc51420150b20186a07c0707820721fd12b10902e9fe5d60720245d618b0360312b0511),(0x65875074c80,1,0x172e16516503902e03157e5120397f82128fb0275ab2b28fb5ab2b25c172e0290392b254f07210952803b83503151b5dc01f8eb0506508745b801f6e77c7),(0x61c75074c80,1,0x11f30292d920002780c5825332d99245282d94475270bc5142018672bc5172dc0344759ba8005688ed81851203002f2d554e),(0x5d4f5074c80,1,0x18fb72958272951251e0345520511c62ec2b25520d450b2016a51fe0728db5d78e65f30d2943),(0x45079074c80,1,0x1728522588a538311c65351c676951b32250b5120510d503232376950e033a745e85128286c601c024709),(0x65079074c80,1,0x103b5940340385175a85355885ec1c35109af0d403b7d3a200276e705901f5128289040d251f),(0x6c818cb4c80,1,0x10b047c03e192072a4947d03d08b68551ba08832a475ff51216d03e0829f306f627),(0x60818cb4c80,1,0x119b05b46312b16d74d0e17d703e56325903e16d03a02c9b25118099b2627),(0x74858cb4c80,1,0x150b94902944a65250b02d03a5b0),(0x6c838cb4c80,1,0x167e4678a98a995c6fc56f22b52386f02f03a22e74d2a62f35371fb5101fb06a54907205506f69b1fe07294e),(0x4d938cb4c80,1,0x172f69452748367b03e527a0c03b88c4820275f578b12d03b5549611c302b5d0),(0x4c838cb4c80,1,0x102f51905b519a8205b03d02f03502f7d551a21a02954b07a03503706a06f7d4),(0x60838cb4c80,1,0x103e0e9ae95809d00d6a050d41070530303cf36436418508503902302473e)]

def blockj33 : List ProofJob := [(0x6c82d0f4c80,1,0x10b047c03e192072a4947d03d08b68551ba08832a475ff51216d03e0829f306f627),(0x6c83d0f4c80,1,0x167e4678a98a995c6fc56f22b52386f02f03a22e74d2a62f35371fb5101fb06a54907205506f69b1fe07294e),(0x4d93d0f4c80,1,0x172f69452748367b03e527a0c03b88c4820275f578b12d03b5549611c302b5d0),(0x4c83d0f4c80,1,0x102f51905b519a8205b03d02f03502f7d551a21a02954b07a03503706a06f7d4),(0x7545d4f4c80,1,0x11c602b64232467b03156caee52403b51b9b43e21c350d1c650b3e25525888e97242191f10d453d6ba02f2100242422af513),(0x6549d4f4c80,1,0x151425a5f5ad70936942825fc25a03b5dfa0c0911c354c54f03a09267e0375df242390632),(0x7549d4f4c80,1,0x19f402a7ce7265fc02e0178380511f10932b26bc7572572581c3513),(0x7d0f4c80,0x1021202110213,0x15b505b27248146627203e48428faed6d763b02e5a480904e73f72f72f02e1c648367d9c25d052a1f306fa750330d203a54ea750375e85c102e2456d80d251705b03b3349f123f6dd03b52b2452652450392b35a603d8f03ea9b902459802976a637ae26f60c33ea02686c02482903751d03553b03c03e0e9ae95809d00d6a050d41070530303cf36436418508503902302473e0640d206a762785),(0x5d4f4c80,0x1021602150214,0x10716547740d448e0321c602b48225a2b269c02602a7a204a6d41ee51364302909381301725b02e01783823f2b258752f88c49480a282454913527ad35d709303e24302c57f4952820586865b590702948248d01727648255351725a5c103a0581f004e24251177425a1f152702e52877452223e482ad62b224252b6441f102e2412411fa52b09b25752b7b324281d5d112f53b0350580401f0242511),(0x6d034c80,0x101ff01f401fb01fa01fe01fc0200020201f9020101f601f801f501fd01f701f3,0x11c21c103a5af05b0355238b71b25f80200387fd07a5e95b46505e91c705554e02047326218e06d7c907a03003404e0587088bb5aea8303e0140357341b95a302d03503c7d75a202703a0517a75235620f10290507fd1c45e91c00cf6140cf1596b51645291ca05007a5e901471690903867c52302852a3cb3cb5bb0500370c29669091101127cf0390320331b2064513),(0x6d0f4c80,0x10210,0x103e1eb51747b47a1c161605b5929c452b1f303e02605b034649a065c11ca5af6715c11ee47e03e1f39b36d769b9129d31f352776b02a6d789b1ee1f355e24055e9b30d254c2b350b94902944a65250b02d03a03160919b05b46312b16d74d0e17d703e56325903e16d03a02c9b25118099b26270d2040933),(0x58cb4c80,0x1020b0209020a,0x103e1eb51747b47a1c161605b5929c452b1f303e02605b034649a065c11ca5af6715c119261676e5929c452b6167a752b8350431f0035688a064805c147f1ca5af6715c11ee47e03e1f39b36d769b9129d31f352776b02a6d789b1ee1f355e24055e9b30d254c2b35ad0d2040933),(0x754b4c80,1,0x190026562875f1fd9d8a2701d09305109302b3ad5f363225b5f503e2725925fc5a402b02428b21e39051348b28eabb25a1fa5b825b03402709310662c5e103b5d604e21e03b93752e09302a7ce6e902e0178380515cc0282572581c351152e6420a364648a02b81c0d403581c0295f002703872703b51e5651fd2af51701f0350cf46328b2420640d2513),(0x7d4f4c80,1,0x106d7af86252224502b4820272b252749764302909302b25b02e01783823f2b258752f88c4948620d448e02757e67d25702359834907102e53502909302903e2436b0495a8049805827f63b04304377425a02e1f153502e52877425a522ad367d24252b6441f102e03d7b324281d01fa5903b5eb14653d6ba56324202482903506e4931f0242511),(0x554f4c80,1,0x15b57af8545300d502924576723b5176df6df02764d034026a2a5b506f7af02948248d01723e5c104e1f024250f6df6df7b36f52760d223c50c64925a245767a726be75f0d580361123f64902723f25a04ea1d3613605b67630d50394166a82570281fe54e0d50393e2492a540346ba58621062506c0d048a1f60d289b),(0x78cb4c80,0x1020d020c020e020f,0x15b505b27248146627203e48428faed6d763b02e5a480904e73f72f72f02e1c648367d9c25d05291f306fa750330d203a54ea750375e85c102e2456d80d251776e03b3349f123f6dd03b52b2452652450392b35a603d8f03ea9b902459802976a637ae26f60c33ea02686c02482903752a03551d03c53b0640d206a762785)]

def blockj34 : List ProofJob := [(0x618b4c80,1,0x151406752202e6df49002b09250c0355df6b31b50926ab02945471b09352869c52e02e64648a02b81c0353db50c0315280271b50906ab0312e903102b6ab71b09552e51e6d850e0332c952b69c57e686ae35250431f302744a9610725140721fe50b4490585231f087e02b94106d1f05f8),(0x75074c80,0x10206020302050204,0x11c1a062e865164e2e70335e82450291f35680315353ac03157e2990355107270127295f17295ac1f306d02e51402e5350d42e70d460a61e0341fa88c72c8280d4a090315f10399162b20242e950c0d56b42e49492e90315d461d0b950d76403551001f51d1ca53b0350cf06403604e035511),(0x79074c80,0x102080207,0x124130805904d0805e802b53056508030808047855e0340d412f1c350d5305658ff47850b56508033050b5ab0d406c12f12f1c35100510d52a30320594024027d353030808033050b0d450b2a30330595e3a742c76e775754e72852e53004e05650c0241c705650f0671f32454770175bb2aa0cf16102f01c024035513),(0x754f4c80,1,0x180a7af26503801d02923e7656ca01d0d501d48d0d575f76724251701d0435b506f7af02948248d01723e5c104e1f024250f7b327602608054e03849326503880361103802608054e23f01764925a7656ca6be75f0d503da0c04ea1d36101f76312804d24576a7656ba56303502462506c03506c0142201f06e6),(0x61034c80,1,0x15b57f703852202b5e905605686e0500370d805551702a02b0db0db02b5f10d10d10d00d09f886b03c0d387e73e0b00bf0589d793347206d02a0505220da5e986e0d90370d85e99f886b03c0d387e73e0bf06d0ad05804e73d4620d81640275e90560563ca35d35d1850cf01b05e0cf0cf05801c035061513),(0x7d4b4c80,1,0x11f302b40546e01754d09503e4540293de87363a44352252260a09204e54123f52202b0954660954543de04e52d092517034acd2420d270c8fd3de53577277250b40567d03025023c22082727252202e63708349002b09250c0510926ab01f4059cd5d41fd0282af54e0350cf064242827),(0x71534c80,1,0x13ac02e53c02e4052722450f14896f804e45150c04d6311841f35300d57f324503d76723b51701f4774057ce51b5a46ba79e02803654e0d41463ac4059467f649b6490292cc14653052848850b2c952ba520335e371f04e5b80d802802b0366257a748a03524250f),(0x794b4c80,1,0x151e51957e02a5da05102652b48e4540295226495e352264909b51952703803424252b8ac36c6500510d40265271f348c48c0268620d448e561a8003d09b25a67d02348a59801f6685175540362af54e0350f424202b1be48a513),(0x75534c80,1,0x11f351e02952e6420d405103581c5f503e2725925fc5a402b02428b21e39051348b28eabb25a1fa5b825b03402709310662c5e103b5d604e21e03b9374930295f002703872703b51e5651fd2af51701f0350cf48a2429c3511),(0x714b4c80,1,0x140503848702b4899c46ca02b5272724860381841f37f324503d23e767a7201f47740548652e5a46ba79e02803654e3ac405946527488486a521460510262c9adf1c00d80300d12780366e603548202b0e7278242513),(0x7d8f4c80,1,0x15b502b09502b03e63709505145402f56e1f102c02454e3ad51e4545225c4a8052749a0930510930298e552f24050f28a02b45464f27b5140396493ad20a01f22406aa6c),(0x79534c80,1,0x151e0f794702e51e24202659846649c0f14896f804e45150c0296311f38620d448e561a8003d25a67d02348a59801f6689aa5d40362af54e7a71be24248a50f),(0x7d534c80,1,0x11f302b40501752202b0954660954543de04e52d092517034acd2420d270c8fd3de53577277250b40567d03025023c22082749601f4059cd5d41fd0282af54e0350cf064242709),(0x71074c80,1,0x102b24105163659824161e34c90a0275e102b8ae51e83301f0517288e153004e05650c0c06ab03802803151f24516403901786c5f304e034513),(0x7d074c80,1,0x147914613603103457f57a34d1f324564351703903004a5866250296491360310262e970269c0380370296495a40380350260346db689),(0x5d0f4c80,1,0x19e954627202a41b02a4652a35a42a3ae6a6ea784679fa2a687d7b42f3a8159a0160dcaa70141f003a940)]

def blockj35 : List ProofJob := [(0x758f4c80,1,0x15b503109503109502951e09551b1f102c02454e02b51e4545220317f628e67c49953303964902b20a01f22406aa6c),(0x7d034c80,1,0x107118e5467c907a06d2452620275cc02d52b0d00d06a454602d03a10916402954b07a01f0363ca35d35d1b202b06102d032513),(0x798b4c80,1,0x194771e52724547001fa598338ae7190269d75a03a83a80263a903505889b),(0x718b4c80,1,0x151401c0a302e49128a02e0a383306724568b7c80a380354c1b502305854e01f035a70),(0x54c2cc20838c80,1,0x1a635c652e88924673b),(0x6cc20838c80,0x10234,0x16fb08708702719e03d62e02352303e62c12e50b54d5375ea87f6c019b5105228f59110345237d70b067e08b02366e08703ea025d874d0e105ba020ce05003b52302a19e10702b05554c02a7d72590325c602b06c654a2f09777106c11207b07b58d6dc02d02460903707b58d51402d05511f50f5c606c08f90b1226b20120c512203a8b601213266708b741),(0x4cc20838c80,1,0x15b554608769424b03d5c412202352354d12e19e6c02488dd73e098a4b8f505091103452303e54603d02c6ff50f06d5225370e95ea62e69852205809162e19b54c06a03b02c02d68a2596f76f769524907176f76f51209711207ba635c605817424673b0375c609069508f05305524651f03d87903d02708e65324673b08c03a02c82a),(0x45020838c80,1,0x15b55f19f208908908709ba4b07280b51c52e62c05809a07c09358909906f50d098a4b69403707209751c0855220955fe80b0930915d009308e0795d008546454d69580a5fe76f5120973d23d236a36a34a07b07ea7e07b90d5122c107902478203709069508f07983208d03207b51488908c07902478208c06a03a083941),(0x65020838c80,1,0x154d5f10869f20875ea07209a07c08351c08508305003b09350c02a09208307954c02a08506c08f3d23d236a36a07e07c03207f07b1fe6c608d07c08906f51f070086055665513),(0x74860838c80,1,0x108d4a50c503e4a42f203e07b4a60837275100501854a390d5c04a24a208c5376dc05019c5120e302f14603a5a0),(0x74c60838c80,1,0x107e2f2a7e26f03e07b03f5fd2e365108e5c02ce2ce2c114905805303053c0300120559a12cb07c51302d0280505a0),(0x754e0838c80,1,0x103262c09a1d45f503eae909c50b0998725d65f502603e0305f502902a03004d0550280e60cb5130240e650c),(0x6c820838c80,1,0x1a780e29fa8bc87d05807b0bea81),(0x7d4a0838c80,1,0x15220950580e94a702b9a80970940955370946660996c90930915d0),(0x754a0838c80,1,0x19f405810709208356151b04d54c02b9a82f20e61d108e5d0),(0x750a0838c80,1,0x103e0e9ae95809d00d6a050d41070539a08b6)]

def blockj36 : List ProofJob := [(0x750e0838c80,1,0x103203e0e9ae95809d00d6a0502605303c6b2),(0x758a0838c80,1,0x108e5ff03d08e02b08356151b85ca260237a550f),(0x7880c838c80,1,0x19e65242a6ac412551a0c20201600265fe7ee6a170f5330c207c57c95e),(0x64c0c838c80,1,0x1a4e95014354657a76c8a60469c9541),(0x61c34c2c838c80,1,0x102f9b65615256a5a2f),(0x65834c2c838c80,1,0x10e07ac0806e11090e46bd51c),(0x65434c2c838c80,1,0x150b58da451228b9),(0x44c2502c838c80,1,0x106f14011a9e755d08b53111a5c551451950e11a59306950d05b14003c61711a61051211a53764892f06c11a5e790193503704a66711768a),(0x54c2502c838c80,1,0x150ea1853717153105211780705252511a61711752311a905549),(0x6d0e502c838c80,1,0x183e259a850297d22a350d),(0x7552502c838c80,1,0x16219fd50e05820450b11752011a3737ac51c6c5),(0x5192502c838c80,1,0x151802f5c507252014a63e),(0x6d0a502c838c80,1,0x15127d002612217150d17150d670),(0x7502502c838c80,1,0x1a7952037162e94a),(0x4903502c838c80,1,0x1a0ba857d21fb0262a35a0),(0x6583502c838c80,1,0x10e09fd50b2047730e011a7ac58982d07774b)]

def blockj37 : List ProofJob := [(0x4552902c838c80,1,0x17fc06f19e0ce55419e50b0ce1226983d902712e91151c0ce6981673d907a69812e07a51c96d6c53d77b9),(0x54c2902c838c80,1,0x1a0112ea841fe06d5253b9a0e6b664550c),(0x7542902c838c80,1,0x168050e6e85dd9673c5789),(0x4d87542c838c80,1,0x169969911d3ab50b52040c537080553a1216c11f06f16b02616f513),(0x61c3542c838c80,1,0x1520594a125190805168f85a1),(0x4507542c838c80,1,0x102f15417117016f02f51b16d58016b9fe055117513),(0x6507542c838c80,1,0x111d03063316c50b61f02711705511f50f),(0x5cc7542c838c80,1,0x1080533029525205080525029699),(0x7982c838c80,1,0x16126b082e5fe50b582a3d52565151290c51b82e5fe50b53362144f44e05845d55661215503e08f03c07251b5c55120725227fe5825cd07244c45d51ba768a808015558654945f45f03d50b5fe02f1fe15551250b5121fe5cd1fe653520a7650b45d7386a65256b0449055864511),(0x6502c838c80,0x1024b024a0249024c024d02480247,0x106f25914a9e72a67216c55453702f953a06c05851b2a606a5ed53205b36f90e50e0c506c2f99df90b50b529a7951b1fe512037537023a1c05b12e0290ce80219e05205809c80291c2a67f507f5e76fd537770050114510a7951b1fe0581225c087806a78212e05263324b05263391ca0e51a5ad7fa06a7d4),(0x7902c838c80,1,0x10805cd37351b5a720461061007a08096d6c53d750d5141fe5255141fe5250273715253d525902f68050e6e85dd9673c578925902f08f05803d22e86806f8b6a0103ea840728163b96b6a770589ff07211d64863c15750b59311d7d26b20ed026039a0d513),(0x7542c838c80,0x102530256025502570254,0x15c519440b40a12272011d51c02fa7a6995db1079036995dc02f6400df12240e50b2f316e6a240d02b5a15a116c02953705008050e2f351916c0585a172069953268d5a168d8ba5a103d16c5296e803005852010769952a21c16e61f13102720205578251d51b20507216951077102b0e053b03e5ea11f06f08b0772f3513),(0x7482c838c80,1,0x150e5dc7b20c506d5c505855503e2f603e9ff5c00322a60296b002905277061011a11d7ad73b1959b61545c602912205503a93407f6c60722025100275db51b03080503053751a0508b95207d1a19520a2f4a202905208011a2050e405051c50b1fe19c63c9f6a458b92f02a305573d),(0x6902c838c80,0x1025002520251,0x108e80787f5cd373a080ed50c52a05b90e3d650d71d1fb52305b3d60800e73d650d9e087202719b5151fe1fe94e02902f37106a0ed5493d5259a0e51da0b0581fb2a370d112a188689df1fb0246090542a69221fe1fe3d864865b5241fe0800543d72a352f11f51107aa183716c00585e17d26b202c0ed06a7d4),(0x74c2c838c80,0x1024402450246,0x17fe2f794a0296572f603e9ff5c00582f502f62e5202f42a602b54b6b0a3d03258980580b6c15db07f5250720809020538a511d2f80e00c55536dc50e11d55603e2f60295c00728050725379bf07f6c603252e0c59f60292a676407220251012212b63c5d12c458d1fe0c57ad0246090582cb11f06f0262f0513),(0x7502c838c80,0x1024f024e,0x10e09f950b2f767e7216c56210e050b5199f95122f902fa7a2a66122a66c105890b5259f56709ec8056c102907f5c05fe05007757f9ec6c15db5c00be2f80e00270c502754b03e53710450d0302a651c02f15515415451403c1539e611a593ad511a03411751125902f5c514a14f5126bf2a651a3702f951d06c2a653b03b586765513)]

def blockj38 : List ProofJob := [(0x4506c838c80,1,0x1194193ae803e19b02605b03012b51c19103e7fd5c610951c19010a87019b03012b15252319a0581996a11525f819119803e7fd5c610951c19018f563a696790295d803e54603d02c6ff50f08e0b011a0585c611a15268502f19750b12e10710750b11a6ff5d06d503b10450c679a690165d802710903e1913b911d10616e16a66e11d9fc16e52318f03a039152511),(0x6506c838c80,1,0x106f1911909fc6ff7085c51a003d03011a18e08b5d058d02f1a07269e112e50b51412e03e51c10619f12d65352008b54c67f10703d18d0ad93406f51412e19e51c02712e51c69819d0201040ad93403d05b191190679a6976d0ce90319112e02956f02010607a10454c10602074d03e12d50b10716d03e1045236c006951011d15206a08b82a),(0x7182c838c80,1,0x18805ff50ba1b06d14750d44d5100c544955605858214a55665155514a5568a7a4755644c4506408805ff61788955553317150b44f53344e171554030a357d01710275e102f1cd7710e05ff11a5ff0295c07b451a0306578166576576570550dd52f44a513),(0x78c2c838c80,1,0x103e13191c50b5cd03e12d50b10705867082e5e105812b51255310978965312352551205817151a67e33177162c2f977007f11d7b45c09ec52563c0725195dd12ca7712267a0305256b207290c07255351c5370c2a0d07c50f06f52f2a3511),(0x7442c838c80,1,0x110a50b5dc7b20c55c50df0809e255353751612294a0be2f302f72003208055580f10a11a11d03051405511f50c1957b27a112244b05503a11751107f6c607220251005017452008e17157f0df5537208ba51c50b37102919c6b20e00c51226d511a6b20dd9dc449627),(0x5506c838c80,1,0x11949e265750e54b19151c4ae06d6f515551c1b403063350b1d308003003d03002608b69b02954b0351940b011a02f11a02d07708b06a51115502f19750b51964f11a12b6ff6c96d507a03b10450c5140df06d02758986111d56f2f80e09f57c903e53710450d0329f551251c18f03b9f3627),(0x7d42c838c80,1,0x140a1cd02f37003c03e3da59307251c4301220720f036d54c8e95540b005861052052056f62c62c1223e450b07240d08002f42e42f5dd02b08051a07a03d80b37050e32402b11f0775d00726a663312207a67a56f11754c11a1546a20b09ce10650c08f0260695d0),(0x5552c838c80,1,0x17fc67f03e37206a5ed6de22e02937203b53187a19e92355619e51c0ce12b53169412e6335ea0290ce69819d0290205ea87f6335ea87f6333702f97a110789202905210764f05251c82d2f07b906c4199f350f),(0x7882c838c80,1,0x16c191c9f60c47f955d56f1fe9fc6171076536705145e10581715123245dd7896531565255121710c151067e3317716c177007f11d7b45c02f30290e305502403a2a3511),(0x5d52c838c80,1,0x19b56de12e19e0ce6fe54b56f62c72607a51c62c22e05890e65319ea024b909c83807a2855f590219e02b5865d007a13150b6e85dd55353750e05852078903954c),(0x7842c838c80,1,0x110a06c2f99f651903555351417250b10a06c10750b5c05145e155350b7890e00580e052551202f3317716c102987a10450d2a663c2f30290550dda0d627),(0x7506c838c80,1,0x10e20306a60586126a594e50e54b19103056f06d87a53799f02987f51c10751c54b03552519112e54b03b5230771045d02a60be10702c03906aa3b),(0x7552c838c80,1,0x167f0b003e5206d96de22e02937203b5310ce19b79f19e50b0ce69846703d62c12e5db92302046707a03e12e54b51c0e23700df7a105282da7a06c03b02c12b02668a),(0x754ec838c80,1,0x11945ea51c0270b0083909a4a03e5370290ce5545370721b40505da12b50c12e6330950720954890720910999dc0805138e254b05203020503051c2a70ad41950c),(0x6d8ac838c80,1,0x105b0271d34b402754b4b64b503d5616b251c03c72002c08e9a903da4c0930910ad5411d247d51408b5f855308e02703dacc5600b654b02c685),(0x7d4ec838c80,1,0x19b551c53703e12e5db0ce55402f52e50e12e52046755d5f505802b55d19b54c0930580f10770cb08e6c92a60302050305a156f)]

def blockj39 : List ProofJob := [(0x7d46c838c80,1,0x102f51c03e12e54b51c53350e029a1746712e4b072002f08065051212e02f71d09250c0df1728ba5a108b75a6c9),(0x5cc6c838c80,1,0x154d54b23090909220254c87908352552503c0580329f551202403b02350f0294ad52252251c4a956001602485c50f),(0x7cc6c838c80,1,0x16be50b03d02923008308f03b54972655454b9a05234ac67a0585805ac02f03d2a63d211111109a02418c023a3b),(0x7546c838c80,1,0x102f0e256fa4a46724b4af51956151b0ad5101b40df68d1076bd5a108b75a6c9),(0x7d4ac838c80,1,0x102f51c62c12e5db0ce51692246712e4b20804b302b6b054b0e62a68ba5a108b54c),(0x7d52c838c80,1,0x19b508e7a922e90e9e1a024b909c83807a1b72a655390c58911a78903a54c),(0x7d8ec838c80,1,0x10580b01940584ac03276451b4ac51b08351b4b80277c907a18f7b62a65db03051202c685),(0x5882c838c80,1,0x10804ab57a63e03d1fe01f5120586c71600295fe7ee6a170f0290b710a87c50f),(0x7cc2c838c80,1,0x15dc11205855567e0525db52586f8070c403d02b51205203c5d82f303474b),(0x754ac838c80,1,0x14aca4a19e22e51409308356151b0ad5156fd09553702b0910260996c941954c),(0x750ac838c80,1,0x167e4678a98a995c6fc56f22b52386f02f03a22e2a62f394e),(0x750ec838c80,1,0x167e4678a98a995c6fc56f22b52303c2a62f394e),(0x7d8ac838c80,1,0x14b40b01947a108e02b08356151b03a02f02350f2a653702911a51208b03a69b),(0x798ec838c80,1,0x103e4a986f76e03c2a656151c0801552a72a652f5492f72f702c523),(0x650ac838c80,1,0x17fc90761fa8206d03d61f6a108b06f741),(0x70c2c838c80,1,0x153351c2a60580c41715557a903d0290452a60242a4549)]

def blockj40 : List ProofJob := [(0x5482c838c80,1,0x104d12203d80f15761f045106076012537645541045524),(0x550ac838c80,1,0x10b047c03e192072a4947d03d08b6850850dc03903a06f08b511),(0x794ec838c80,1,0x150e03e19402f4672a61096bd94a03a039549),(0x6d8ec838c80,1,0x105b7214a956050b4ac50b4ac19258202c685),(0x6cc6c838c80,1,0x103221c21c09209208303b52307672501622c08202422d023513),(0x7d86c838c80,1,0x11940b01947a154b2a653702911a51208b03a69b),(0x718ec838c80,1,0x102f4b706d03e19486f9942a612b06d51a058523),(0x618ac838c80,1,0x172b09550e03d06d54b03d54b03b02c688),(0x7d82c838c80,1,0x12a605844d9df55607215402f0772560240dd511),(0x550ec838c80,1,0x10b047c03e192072a4908503d0dc03906f08b50f),(0x61c74878c80,1,0x12b59242005881fd50da5f0c5a482dd2dd2dc55d5a84524522b25102b551b747a484a25f42a366886556c3ea4518ad6f80246f902f2d8513),(0x6cc34878c80,1,0x191b56c1fd03402f07f03b1fd5cc5122a62037f30502a61fd6b08001fd07a71f51403b0b95153ea02e55d54f19950d03002a0bd50f),(0x65874878c80,1,0x103b7022b65ab91b95ba0f0276165205f47755352a35202d40312408a540f16c2a37a30311fa02a626),(0x65474878c80,1,0x103b5272b603b93d03b63e0346400348aaaed5f303665c),(0x694f4878c80,1,0x103854d03e2021fd2037f5202a2d8e62e102420e511),(0x69474878c80,1,0x13e750d0e72c22c30e757a9185cc2b002f8dc689)]

def blockj41 : List ProofJob := [(0x60c34878c80,1,0x10325197fb86503c02905002420e03a105511),(0x61cf4878c80,1,0x193c55666975f06a510),(0x5d974878c80,1,0x15f456802755203e60a4bc2b156d),(0x4cc34878c80,1,0x17a602671d2a603307a02c07c0380397c6),(0x61074878c80,1,0x172783303d2a02a00c38dc598),(0x79cf4878c80,1,0x156c58851b0298dd2a050c),(0x71934878c80,1,0x15a403187651275ca67),(0x6dcb4878c80,1,0x12d40312b52403023032400502fe2a070d),(0x7d974878c80,1,0x154f5306b303e034a67),(0x6dc74878c80,1,0x12a303460c03403002f2bc024626),(0x754b4878c80,1,0x150b03465203d10803d03552b),(0x75cb4878c80,1,0x12b530006d30088402d03b5ac),(0x75534878c80,1,0x150b0346526fa10803d527),(0x554b4878c80,1,0x150b94903b67c50d),(0x5d978878c80,1,0x108055450e0804bf0515ea7b15125dd03b7d36951312fa512),(0x658b8878c80,1,0x10325ab03e69951e08058816c03e02d0309d80242a1513)]

def blockj42 : List ProofJob := [(0x65478878c80,1,0x12fa53c03e5546420510335b22a303c05603506903863f),(0x55978878c80,1,0x152850b5350270775bd02b06c06c2fa2a1510),(0x6d0b8878c80,1,0x12a403d53c051a5a51e69c056024598),(0x7d4950b8c80,1,0x11ee1f355e24055e9b30d254c),(0x4d9350b8c80,1,0x172f69452748367b03e527a0c03b88c4820275f578b12d03b5549611c302b5d0),(0x448714b8c80,1,0x15ea1f074e81077d45b2fd6690262c950c2a002b02d4be03803a036511),(0x654b14b8c80,1,0x15715715d4a7f8830d52fa23b03626fa3a),(0x458f14b8c80,1,0x150b4c427233502e77d0f148903302b33145150f04d4c002b4bf50f),(0x5d8754b8c80,1,0x103254f6718e25282d152202e56c56c72a522031050a3f7276462dd8de0386c9),(0x454b94b8c80,1,0x15fc64409b5a803b78b4831f174e1c61f109852b34b09b52743725a0264c725a3d18f002b627),(0x654b94b8c80,1,0x19138ac6e052766978b6e00290d42456fa47e02325773c),(0x4543d4b8c80,1,0x187962105802f77d24063302653755d02802aa2b0260e072622502643650c8f80df0bf0586109f905862e5332fb50b5e305502c26f0397c6),(0x5547d4b8c80,1,0x10322d152e56c03852e0505a151940f2e402b2cc2cc03e5a19b91fa8de626),(0x6dcbd4b8c80,1,0x103e41b0b245405124050b9ef07a1f008e0282d2511),(0x448714f8c80,1,0x11f074e81077da522400299527f96a3a2ba522fd6690262c950c2a003e6f85b202b18f02e0978f04be036511),(0x454b94f8c80,1,0x15fc64409b5a803b78b4831f174e1c61f109852b34b09b52743725a0264c725a3d18f002b627)]

def blockj43 : List ProofJob := [(0x75455538c80,1,0x11f307151405158251454f27202620304e1ff8e40390d55925b25350383df50c5681283a304d0512dd6ba2e15f3210626),(0x71495538c80,1,0x157e0515dc03e88302b48902705b71b5300378a2ad776703823c598),(0x6d4d5538c80,1,0x180e80e7b323f0271f01f051e0807ba02746d03861125b23c50d),(0x55875538c80,1,0x11f37635d42b52722b40382e42d02e42e43a304d2dd02602f04e02a024626),(0x5d8b5538c80,1,0x162857e50b62d6f924053c095acd26f03870c),(0x7545d538c80,1,0x10279515a867b5b255258851b51b95102b6427f45888e91f172403e53d6ba2105f326f2b1513),(0x6551d538c80,1,0x11f30719160265a78e046d7b150d3de25888c4830831c651e0270e75b24d472655350d483695038a2c),(0x550b8c80,0x102a3,0x103e1eb51747b47a1c161605b5929c452b1f303e02605b034649a065c11ca5af6715c119261676e5929c452b6167a752b8350431f0035688a064805c147f1ca5af6715c11ee47e03e1f39b36d769b9129d31f352776b02a6d71f07da03702964902703152b02d0b061651c01404e02a7090b00bf05b02604e03593303a040827),(0x714b8c80,0x102a702a602a5,0x11f09b0a5157e0515dc6694894c63a323c52b1f002e4ac1ee23d50c74e8104a95df77d4c11f150b23f02b33c45152b03e03102b6465354c252b23e4c002e53002b45464f03107703aa2b52a1cd1cd1f34a151da7f8105284c10d5ad323e36b6db03a93977403d77452260c6fa25726f5985c40261ee03a2579992a34bd2d14c145b05166982f2a002b02d2fa02403a0360387912fa02b03a939),(0x74878c80,0x1029802920296029c02950291028e0297029b029a029d0299028a028c028f028d0294028b02930290,0x14bb2b68845f18845aca7d9ac3ea50b0392b45b203203d2a010550c93b03d71e2a30242b250c2d130003d032668024735a5f2d078f4ba6ed9ce67c50d06d69d63803b03251902e2a35126082722ef2e42728e02029c550d5f22e42e45a451402e03d10550d0430292a303b03d02da305c25ae45b2fe8f502d2a05bd5a376a0260c305003552f82964a5584a2a6b02d52a02d51d03c53b04304a03a2a0036626),(0x78878c80,0x1029e02a1029f02a202a0,0x16fa7d366903a2b050c53252803d08006c2b02a150c5295305eb2d269c03a51051e7d302e93c0513a908002e53503e2e402d51202b3088ff5ea03b02d51229502b2be02b5f402b2be5ac52a5122a453c0563a651f51d64302529652e5303e705650c0243a605650f2b302b4be32602b2b351429b56e5ac1f32724bd77102653b0432e45a42a3ae6a6e01747202d1b903a02f2b00242a0513),(0x754b8c80,0x102a8,0x11f338a5f45221f15af56f72808e54c0325f475b8de5d052248325803a5d00930324ac77408e50d0932dd03b25854c09341125854c62853009125b02909050d04343703d0d252b7690290bf08e54c2d42d425b4c802e87645455e05003a26f2d202608e51302909125b41109103854c0294c753b2a302d03e0d50330326120337a15ab0267a60322d402703007d04d02c5119ed45302c0380397c61f903a2580d226f418513),(0x7d4b8c80,0x102ad02ac02ab,0x11cd1f351424003e24050d52288303156f52257e50b03e33403d03023c50c62857e50bacd26f03870c2430bf41854c09552224377d3044cbae328f23f03e08330150d6285302400b202b09250d45427202b33c45152b03a52b0434ca03b3349f123f0bf02b54c1ee1f350b02b03b0d29a91f30310bf41823d5d052a02b54d88303e1eb301adf52202e0932400293de72409254c2a351d47202d53b03a41823c939),(0x55538c80,0x102b202b102b0,0x107163806f67f65437791403b06f0d541b01737706e26f50c6435225285284d250d3de09525b25b03b96002423c82752a5285282401f05225300378a203b76547e23c73c80e03b6be08351e1ed50d4d403e63708079f23f56323b50d51451e24050d27227262d62d6fa9609b00d270c08374651e02861162d48e0d55da039240027038a3c51d01d36e2fa53b06c08947e4181f650f),(0x750b8c80,0x102a4,0x15b505b27248146627203e48428faed6d763b02e5a480904e73f72f72f02e1c648367d9c203b65f1f306fa750330d203a54ea750375e85c102e2456d80d251776e03b3349f123f6dd03b52b2452652450392a32e4037a0487a56f7255d803c7a903402667c5232b09f773e02d1b903c9f865236403c08503c0d32b00230d2a3b47206a1f00d202b940),(0x75538c80,0x102b402b3,0x180a04e06c63b0430431f303b06f0d541b01737706e26f50c53023f4d50515281fd10863002703d08302708355446d0386111fd03861102e52e5284d54d250d62d03b96024002425870c6fa08380e25b23c50d46652802e51e03723c5bd6be50b4d403e63708079f23f0386112401f05226690398ec59880e80e02756323b50d0518f326f23c50c01d51d85446601736e2a353b06c02a06c2281f0626)]

def blockj44 : List ProofJob := [(0x60838c80,0x1023b02400241023d023e023f023a02390238023702350236023c,0x107107008b06f5f15ac9f202608808709b6940e902734a85c5495c2098a4b03e0970978ec5490de5ae0b019b03e06d74d03d0e105808b66e0265a30b65a202a0f45621df02a55806405b03d74d03d0e180919808b51146445c07d6f70325fd03069580a05806a0285a00973d23d236a36a34a07b54503704102b32a0580539b78050300e402683208d06903a5a001253a041012a6601508c06a03a058086513),(0x4c838c80,0x102430242,0x11b007a9e871d5ed1b704801d51595002007612b5158785150395151818b71555f80481b703e8704678b708b66774f7fc90761fa8206d03d61f6a106f7d41b605e8a72a68a701f02016087c54116012208f0726c017280f5b301610607670e20c20c15802015703702714303951551d04553b15710d03901d155012511),(0x5d538c80,0x102b602b5,0x172f51d77471b03e6e025752b2b402426f59802726f81d54d1c64832720d50918110932b42b455e1fd12e07a08f03b03050f58702425723c39051151425a25a25a03e02b5fc27254f03e1fd1f15ab03b5df23c39063209b25a8620f152203e6e025752b23e5c42b403b52b4d603248341b0931f15c42b475b25708e2586c95145f525a2720275f50bf78b4d702003b0770141ee39051313153b02610a04026f50c),(0x6c838c80,0x102750269026c026702760283027d0286026f0282026d027b0289027c026e028702740279027a027e0281028502700273026b0261026502600272028402710288025802620266025b025a025d025f025902780263025e027f02680277025c0280026a0264,0x11944aa4a91cd08e05b0e02a603b66750f08e03e2592a605866750f03100103000102f00102e00102d00102c00102b00145f02a0010270b06a206d4ae5f802900102800102700118f4a802600102500102400102300115803e03c02f51c03d2f72a608b66750f1580220010210010480200011b703e05551507a03c04803e22e02a19b51501f00101e00101d001a864b102f51c0292a60dd06a08b03a02c51397096f84196e8bd79084083f7d98e103d03b20250c08522d7b67d878f2f76ed69d6083316727d661404561b5ad10a08c03a82a),(0x7d4f8c80,1,0x190003e0247ba0b252252288305156f23f52252252861601703023c50c83d57e50bacd26f03870c0380955145b624377d30403824003828f23c54c52224023f30109250c4669f402e86325a2726fa75b08e2585d05195f50386151fd03e0870264000244681ee26f5132a30322d152e81703152ea3e5193a65eb03e82f0331fa8de2b062602d1b91ca26f50c),(0x754f8c80,1,0x11f338a03b36c0510935f363225b0325f475b8de5d052e03e1fd25a67b0384800305110380935b603e77403508e50c41130425b095535519090ae428c81c02762d03862d5da24003986ea3c08302762d4d2038994023240028038a3c54f6718e252891b52256c56c2d0522031a3e0a603e03102b64653504d03328c1fa0242b06262a302d1b91f626f28c418511),(0x794b8c80,0x102aa02a9,0x11f15afa516e0051a510f103b78b4818630d250c74e02e1f14ac4a91ed50c09850d09b53302652743736c25a4c94c766833402e03d0f148903302b33145150f48b451a2c53024003802f03a5a01f341b5bb2401f023e03d24002952203d03b76523c36973c6be5da03803aa2a2a32d156c45b9ba6377fb42250d02403a03665c34826f02b73d),(0x714f8c80,0x102ae,0x11f057ea512fd5286160174c62d023c52b1f034b74e81077d2fd4c123f4372d002b6ab1cd1f35715715d4a7f8830d52fa23b03626fa3aa7f8105284c10d5ad323e36b6db03a9392a34bd2d14c18755a13f859266982f2a003b61d56f02b03379d2fa0240360387da02602d369762939),(0x7c838c80,1,0x108b5145cc02f52b9ba5cc69c08908908805b1b40836dd5276d85890de5190351f327209351e03c08e0770386c903b8615cc527155a0554b03b10766573c1ee03e19b03e05b02d03c06a02b02d73d45c07d0296f71ee06a03b51f87d3d23d236a36a07b07d0c50305cc06a51054b2a35a407f5875f303665c1eb0dd10706a627),(0x794f8c80,0x102af,0x11f15afa516e0051a5103b25726f50c1f12fd74e02e03e1f12fd09850d09b03e6f55274375f418e7fd02b23d52f5131f34669138ac6e052766978b6e00290d42456fa47e02325702b7da2a32d11fd55e050a3f5190a9aec6377fb42250d03302403678102602d34876226f47e513),(0x6d8b8c80,1,0x105b0270121f305b5124cf02764d5140254cd2d250d04303e8d60b20510915eb02f2c950c1580242d250f2d42d40514540320914c75226466460c850d23d02802b4c50985132d47225af09b2405220a678702715828c08e50f87645450b5b65e309b03208064607f3f52c950c2cc8ff1d24d02fa23d50c09802b024a2b8536d01f0685),(0x7c878c80,1,0x154d74e5ac02e2d175c53302652745b72766966902e2d19bc03102603a51f2d172751403a8f073f1f32f027256c72a45b05161d3485d05ea9bc52853067103a04e03650f7662a05a42a3ae6a6e2a08f003a689),(0x7d538c80,1,0x104377425a03260c8dd26f5980275631ee81d0321f109325a91703b58752f26f82751425a27225b54f0e808423c6328559f40292725c403b75b41808e2586c946e2a38ef91902e5eb03e53d03379d0280318de62602d06e1f0a2c),(0x758b8c80,1,0x14a02725e30321f01eb9a928f03d0321f052b1f04c950c2401f102f1eb02f30150f09b5e369c03a02f59828f2fd9129d31f352702d03d6d763b2f02a379d03e28fab55e303e032033a650333000295826a502f02a89b4cb06a63b),(0x7d8b8c80,1,0x105b0271f30585104cf02727238a03d0292d52d502b5102d202459804303e0d502d23d1f008e50f2fd03d9b009850c35003b24002d1f008e50c1f302e34b03d09b2408ac23d5101ee47e03e02d6d769b2a305b5a460747203301607a8dd02a29106a5131f0685),(0x70878c80,1,0x17a42a464229602753c592a5a51e69c2b052b68b0293e729450c52e5303e705650c02d5f33e70c051102b29b51452745b03a7cc1f327208f64365d02403a03103451160b0172a05f38ec513)]

def blockj45 : List ProofJob := [(0x54878c80,1,0x10292a35ac2ad29c02b29951a2b403b03403103405052f93376a0260c30505867c00402a82882ae64e7400277f20172a051502b2ae2a302663663d1f459a00d02202603663d),(0x74838c80,1,0x106d54612e03052b06d6f59126f851a87d07b0c566751f54ba780e29fa8bc87d05807b0bea811eb02c968),(0x718b8c80,1,0x157109502e5682d250d0335257257a441102e4cc2d250d68706d2725197220580386c902763802e09503352503a03b6882a35a460703ba70),(0x718f8c80,1,0x15144d34d306d2727ab02648905102d23c02b28c05862602763802e09503352503a03b6882a35a406d607040a70),(0x798f8c80,1,0x149f2724a07a428f64203a6862a38ae5305550258ae2da3012a002363f2f02f0026040a6c),(0x554a50b1080,1,0x15684da48e45450b02e03e0f150b4899b952b4dd4890344dc4db6db5d04d94164860d250c),(0x650b1080,0x102d5,0x16f802851702574602723f0d536241608002754e00e54d6f80310240281ed5117460271f01f023f0d541635f9f050f02e23e02923e4053ac02e02a033020873a2b27953b2657a024503d761a720433495715715d42fda7f24003d23e9b00d567d76102326f5985eaa7f8105280d223b4be04e62702924503d23e761a726be5300d56a302a03d04ea1d9ad99205835627523b7c5),(0x44871080,1,0x109f0553ac1f04d81f04054d12c902854134405540535653c02a0112753a950f2795ea1f074e81077d2400299527f96a3a2ba5203e6f85b202b09702a0384be18c0365110d41463ac405946527488486a521c001402b0280d50366e62ae4582cc56182f56182f2cc64d5b334329d12810205e0362750147c5),(0x54871080,1,0x14d80513f502854129c27991b4c10505a13f857103b61d56f02e0971fa04e18c02862640576a48666654e1282ae45805156182f0512cc64d5b329d12859a99b00f275036a39),(0x78c9d475080,1,0x103254f6718e252891b52256c56c2d0522031a3e0a603e03102b64653562c03020503070e03002b07259304d5d60300501fa8fa2b0626),(0x5d4f5080,1,0x102728703b6320254d602753ca0c1f71eea2c00d54d09103e4ec05058663227202a6a88120110d263201d9f40292721fd1b70ee4182b008e25803b5130430272728122b01f76320129138d403b5d70120ee02753c0275f502709310603b5d65145f56a662c5e16a610603b02813219b5111f71ee3900841f99a700d4881f328726f942),(0x5d475080,0x102d9,0x10325f00513df0a35152ae02651404e56d6152b90171fa00f04e6c82ad29c5281fd53052804d9160a65f01fd3373370a06ea01d2ab4e353b5f002703804d03b51e56532003071c2af54e241a553382cb0515f08dd1250261fa5110160202875e2),(0x718b5080,1,0x142962875f81103804e81c77509f4e74e63015860905117214897a2028a274e561525b4e402e83802e0955356462e628ba2725b0513370510a35b33df1280a0026090287511),(0x718f5080,1,0x125a1f125a0b202b4ed0161fa58639051191702a51e12e53709c0925800835370cea1719e52005002b0af02625828c51303881201a1f7287258511),(0x58ca50b9080,1,0x15fc64409b5a803b78b4831f174e1c61f109852b09b52743736c0264c702625703b34802b627),(0x78ca50b9080,1,0x19138ac6e052766978b09b03d25a8620d424533b1fd0480f402347e598)]

def blockj46 : List ProofJob := [(0x7d8a50b9080,1,0x14cd09f27b02b5305eb5fc25a0515141c602b09850c33bab325d024759098513),(0x718a50b9080,1,0x10297f681152749109b0d42458f425a33b02352f73c),(0x74ca50b9080,1,0x109b53302ba8003d09b25a33b01405648b02348a73c),(0x650b9080,0x102e002e102df02de02e2,0x164433b79e5df02664449551504005b56148e2570d1014a3300d54d64433b02e5866326514540295fc4954c40f82570261ee51375c1f10276444955154980176e067102681d56124102b53002656d48e0d1257014a3353242926052943602609b53302ba8003d09b33b01405648b02348a73c04301d5ad64446c4680265304545fc0298f41ee81d3460f40480160221f724225746c513),(0x54879080,1,0x15f0aec3390a65152ad29c5289160a97871fd53c02e57111004a5152b403b2d156c050a3f0a95141096bd94a0291fa8743475117875545fd02603654e04004a34601201d8fc57a54f0518044250510c85150514250173055153462950165630365e2),(0x718f9080,1,0x11f15220511f17f61f151471b1f125a51e5275da02b51502b0937221fd25a02652b49128a01725a4ef72245471b0a60906a3511ad70a304d1fdadb41f50f3391280a048c759276513),(0x6d8b9080,1,0x171a52f5150263a951042685d01d0405f418e19402f02b23d52f51364c1be00f3a901463f),(0x550fd080,1,0x16be3de03809561f8349d162d3aa52d04006d55d48e01d03823c0805116fa62d90a23c02824050f5194541f00776116152404df23c3aa93f5143ad62d23c52d0383aa02870a55d51951e02861148e08001d03870c46e52202652e57e50b62d62d02e48e61503e12e7700ce1916be0f051c02026f084038028a3c4660172ab01704006201a23c1f2513),(0x5507d080,1,0x17625f057e3a35152ae29c0406b39163a65f01fd5b32a84f352e2d152e81777503152ea3e3a602e54f0302050305a109702626f2b002862640503b5d49ab2af62524102723f0389da5f003b6665d72ae54f5b30515eb03082f0512cc02a5b37e801a02663d),(0x718bd080,1,0x161e03e0247ba83553c09503804e7ba09252d51402b083759a2851405124050d6f904e240a2828f08323f28f4f29ab09251123f4ee5220514e25140514f10928e40936160262e6a2823f04d2870280350920a0513),(0x7d8bd080,1,0x146e09503e57e45a0247ba24023f4050d50270955b602a46609524165145a5284e63a952f23d51102b61c01904a0a03a9513),(0x5d531480,1,0x10270b653352059252405b74205b53d9a10a059853057a0585fb4fe0240900a050fad705b02b07756d020acf0580a0ad90b66e96688da5df5c41fd52053355266f07f04a94b0a05f8),(0x650b1480,1,0x151464d5220515194e25140514f109250c0930275681fd5351b50922e650c57e02a0a94549f40267875865986428380951fd51e02e5541b509028b50c48604302763802e0950335259cc688017022a70),(0x55531480,1,0x16385da0a050c5715544fd0260928274914e550b49102609502635452f59861d5104fc08323e58645e73f01738b1f391551a0d502e6e950b51a02e51a2e007f51a0245f8),(0x75531480,1,0x10a30a35da0a050c530095554524571027666035a2842928a50b75c0925156a302635252f59861d5106a108050f08323e52f28773f01738b02e57a2e007f28757f1f058673f),(0x654b1480,1,0x105b71b05b03b1fa02702494205b01725a4891fa02870d02a34956348905119402923c02b28c05862668b80354c0260a002605862500d018058014287511)]

def blockj47 : List ProofJob := [(0x7d531480,1,0x10b60402795330280900350a050f25a1fda0953305b02b07756d0160240580a050f76274707f7120240580a050f),(0x78871480,1,0x102753004d56e3370a36fd56e04a07f41f94b29633459805b0a342301c30a01702094b),(0x550fd480,1,0x105b1f361e9007a05e806c61e08008351a08051701706a57f4ff0d571e0d553335623d51744102725d685),(0x78cb50550c0,1,0x15b607168b05158251454f27202620304e1ff8e40390d55925b25350383df8e41283a304d0512a40497a11075252f350b2f305210764f05251c82d96d5936c54ab0267b95000502e121052f626),(0x648710950c0,1,0x156823e20b9462cc0805170391fc26e6d782b2cc9155037c771e2c951775a23b5e2),(0x650b10950c0,1,0x16df6d602e51e23c52b0370171ed5860d223b513),(0x7d4fd0950c0,1,0x17b346d7f06be0298635e861d083a545535df01423c026080511),(0x710950c0,0x102f502f4,0x151474253002f5869f05134d45535170296d63ef25701408051101426e50c0d5ab623b26e50c8830290568515c155e0177ab23b02659851e7f62767e961156856801423c50c46f0291ed51725d51005b51e7f627651e7e96112425680141ed70a01d51d3c129520b02950471e01423b54e52220b1f03c15500336db29223b51104933f53b3441af0560344ff23b011511),(0x750550c0,0x102f3,0x11f328b4264263979d55f17465611f157e53d0d51fd0551fd0d51280282108985191fa52d3f201d1fc0289282ad2601f391551a50b51a02e51a04951a2a83442415af53550155e5240d53e23e252804d41629504904e3df0260147da5b67630d50394166a82570281fe54e0d50393e2492a540490502105866252d71af07f07f7ae29502601b65a02600ead25e2),(0x7d0950c0,0x102f6,0x15147429170959f05416fb5197c306d51e52751929501704e61109e01123ca2a5141f077205108002623c2407da7424ff85127350c56102646d77223c7ba48945152b1fa23c3e050c01d80e80e74651e0286110265da03c5da70a0d551470208304e026a282950492444365152420260d202623c01151110306923f45e011a3c),(0x7d4b50c0,1,0x1abb74202661106c57f06d1ee02951e0383e301461134950651e7f651e2950146110515141f00511f00807ba3e35637b346d6be0298635e861d083a545535df05123f01402785e0805137424ff85127350c05153009550b74205301a45e23ca38),(0x514b50c0,1,0x16be02f5866d75130d5ab623b26e50c8830290568515c18d77ab23b0265980291ed51741805b4367ed02627129520b02927171e01423b54e56120b1f02715500336db29223bab001d05175f2c951701202623b5e21f44ff26e01423b09b513),(0x554750c0,1,0x101c9d55f101d2ad29c04028a04d04951a2a81f42ab5b607154d5d42b52722b42d00513a351e2a40497a105282d5cd37362e52054ba7a50005003a2e1acf62676312804d24576a0390490500355866252d759a21006839463d),(0x714b50c0,1,0x15020175147425024f704e6112714d45535170296d63ef25701408051101426e50c5357421ee02923f2767e96110512601ee02923f27651e7e961146e4f702951e7e96112956dd01a23b026a39),(0x5d4b50c0,1,0x19170959f05411f885e014035a1d51408302b09579d23c2405117ed02656102646d77223c7ba48945152b1fa23c3e050c03883508304e026a2829501210101b0143e023c28723f513),(0x74cb505d0c0,1,0x154d9b432467b03156caee52403b51b9b43e21c350d1c650b3e255258851b53056508033050b0d41fda2056c1c867a1c850b5a112f02b21079c2422af513)]

def blockj48 : List ProofJob := [(0x78cb505d0c0,1,0x103252e9515a867b5b255221351b95102e76a55450e03b91556f50e68d9035205145a113186e79c26f2b1513),(0x6d43509d0c0,1,0x15078630331fd07d5df0581fd07a5ab1f11c75c50505cc07a1fc6a25df0d51c605859407a1fa5b803e55e03e1fd12e07a08f5b81fd1f15ab03b5df1c609267e0375df55d1f10505cc55209204a56d0110271641fa077513),(0x7909d0c0,1,0x16446287a26d85fc81151e5fc02a51e7fb5251f17b150d45402e48931450d5630293183186d81fa81d4f009b25a8130a052b02e09b4548eb0285df05b02b3a951005b1c67753183188eb07a1fa5b85082570276324d602724102b53002656d6440d448e02603e6e025752b07a7161ee9382ad02a04d33a0285d70243190207a357131504a5d72ad85a0343162577c5),(0x7509d0c0,0x10301,0x16a802b0a05df31501d1ee25750f5f57a207a02b23e0246322722721fd07a7612570286325144d702003b0770143901ee5130171c623f54f07a0207222575df49453302602a5500270d50201ee3ef50c5710918130a081c9b41ee01d257ad831872204a56d2ad33602431602057103355231876102804a6322ad12802453b0154e525831309e7c5),(0x7505d0c0,0x1030002ff,0x102466f7f85f10174240b664e71e0245df04d62401704d53061f83404d02002152d12842754f56e56504a52dab733a3151ee0775115bb29a51902755266f54f64f0285df0321f172453d0327242191f153d02a21604a63a02001502600d21029701a2aa511),(0x750dd0c0,1,0x106f07154666663b09f5050437b346d6be0298635e801185e9ee51302746d08356346d77223c7ba62d07a99202724070c4d64944d455351753323f0238d40805114d408324075c2ad07a0230141ed02723b5132ad0242ad02a06e01d06c014785),(0x590bd0c0,1,0x16446287a26d85fc27881151e5fc02a51e7fb5251f17b150d45402e48931450d5630293183186d81fa81d4f025a9b43180271ee50650f02e09b4548eb0285df43d9b47f031825750663202a02933a0285d70122780207a357131504a5d70129ad0200163460232762577c5),(0x5507d0c0,1,0x10121f103471229c0407122a81288efaef2b302e5a408002e03e5b268d82d07d74b09702626f75762676902424266682c2ae7f25eb53d5ebada02a5b359a02600d21001a29763d),(0x6c818cb14c0,1,0x16fb19e92390e50badc0ce6fe9e00b26fe0806330806332590b30245ed02f6bf51a0240b014750f06f0b008067a6e1a4d34202f90c68d55651b6c506c5140b306c34290b50b58d5e75140b305806c34202907f6fe58d5125c007a0b306c34251a58d5195566b27fa06a08b741),(0x60818cb14c0,1,0x10320839230830589230b30b334268b0b307f65307f0b050d03208350e0b30b334268b0b350b0b050d0af0550235a003c6d901604d0550af665513),(0x74858cb14c0,1,0x106d31a0b260a0321ee51a2e22b503154f0312b50b01fd50c50a5871f00266362b2513),(0x58cb14c0,0x1030a03080309,0x15b552262d8858f32580af70a09b0b202728f6e067102b5332b502352b02e2b502758779e23c25828c50f4c152262d24060a6942b596025802b70a02a6e002725b6e067123e8854be52b52e5f50916370932b50278e60af3905085114c102a03908051e0800b361e7d334234203c0562b20695a001252aaae0800320b23930b30b32b50268db73c51d59a03c01653b00d06a0140581f0940),(0x7c840,0x100df00db00de00dc00dd,0x13452af04d0316775865983581f3036026780025aad51a2bc04029951534435289e03702e050712356040ab335402689751e05b58204d03702705b01202b5b13520102995415322ab03702a26503404a54e0100147c26b464d02794829f34434e0130406696438e90315eb03903051a02b57f34d04a6a102051101d51d04353b02357e0559ae51f02334601434403d0106893432a86d00362b901429c511),(0x78840,0x100d700d500da00d300d600cf00d900d800d200d100d400d0,0x104a7ef5ae01702731802a1fd55402e57a1c301463a0389ee02e67b52403402710d01452d02a13200f52d5a304952e87604d55e76034171002756e9f13406c408001752f54e29501d04679c63d5a266529e31d5625580802ab64d5280388d402854e6b829d01756e01f5456b504a02501770b29801702b2bf2bf05812b32f12267007703102f5a002710d0359296b429d51d99d00853b2a800100603d010511),(0x74c40,0x10131012b012d0130012f012c0127012801290126012a012e,0x12af2b10172b128550d00a0179980242855415ae2af5192b128501451f5a301d31eac239701d2a81f459a06859501d3ad28a03907c02f5416f20221f051f28c02039502a0293592ab0102aa7c25a228b06c01752f5156e90171f39482ad1f05955625582ab3595e72ab7660137e95105451f42a85e701f01303770b2ab3830317cc04002a0122885f39c05116b52b152935c31e52a35b5bb040690285a39),(0x78c80,0x102cc02c202bf02bd02d402d302c402c902c502c702ce02ca02cd02d202bc02c602bb02b802be02b702cb02ba02b902d002cf02c802c302c102d102c0,0x106f1f32a351e6074be38706e50f4a14a05b520a2a302d06aa6c5b520a2a302d06aa6c01d001a8697096f05b51427238a2a351e6074721b91f068505b5141f068584149f96e0276380279d301c05850d8bd79084083f465a7d7a428f02e2d250d2d250d2724a07a428f64203a6862a364328f0255e303b2a085c63f2f02f003aa6c01c78f01c6ed1cb69d01d6083495f249e5c201d5ae00b5a35a21f456201361453a0135740155d101553b05d1ca04050c)]

def blockj49 : List ProofJob := [(0x6c800,0x10057004d00580054005b00510056004a0047005900550046004f0048004e00490050004c0053004b005a0052,0x110400f03c18107a05b00d07a7160265ed1ed1cb0670640777fa51175d75501802202c5138401e400f01402502906d03e02c57c03c0141020ed71615c68483f103a7d78f6ed0ed69d1011020cf75001464c9440159441085c50300770ad9055117167ed0180645110ed10107107a05b6f47087161035460481b80b067e5466ff03902a51105c0cf1b60280040140fe01202c01d82a5ae5a35a21005626140ff61b52a0185bb018545abc511),(0x79440,0x101eb01ed01ec01ee,0x167b6212fd0276212fd0b00247082df0b063b01728868728c28c28c28c45a04005162428a6385500230405ca28851004007a95356c04a7ba46102745e56103124050d6df02a3b524356e3b505132495354b95357e63e51903495302902a4613b50519533240266683a603177503080404d95302800f52d2d728a2781f36b41f38590090435bb98f6d028850d),(0x75000,1,0x100f64d9e302600f22550f00d00e0678f902302b0140a068806551e51424165152d09e0ea00f04002651426503d53353c5170172636a304e2610275136b80130a005e09c50f02a10210102a06f03e65403305b0870985226690398ec5981cc06d02a64d72203822518c1f67c606f0d4023033adc7656ca5190171f91f90336a406d03305b8d625a7656ca03302d0295e302b06425f02722504e0325130610610096b71f625e01001489c),(0x78c40,0x1015301540151015501520150,0x104a0253ae8d629523c79c62534671a2ad8f138d0272b35c403b55368062e5203e13725171647a5210a3907a02401a5e253a0238d685d70b05b54f02964202307f1fa51005502094ba2e34657452a02b55002b20792951d02b3c95142ae07a6cb02b01d0402ae2c021652d2c02ae53c2ae0262bc02550f2079295d90235af0559ae51f0238502921259c579101528604001a010511),(0x7c800,0x1005c,0x106b71d0130640260225110251af08058602b6e50200611640266e564b8b700d0185f80481011ee5145cc02f52b10a02e05b02e1cc0de54b06454b64c03b08615806a7c607107019b18e9e361f5cc02d52b1b50d00d06a454602d61f71b035061a3a5225711ba0801f28111f002602351f04802d0450261b106116402351301d10153b02502351a1600168586c816000955b04501901810d01301806401d01800389c),(0x68c00,0x10082007f007e00810080007d,0x10690226861fc02a1f35461fc0120b350d64b0670220665140227f71fc0121fc0b35f806553a0b606b0931fd02923e02d024a3325b5140bf0bf1fa64c0281ee2581f95110262538355c654f02881c02a2535c503002b0300265b80eb039a2909e25aa29ae35221ed52d09e0ea9880b6ad6ae30ec60c1f97f123b5111fc0120601fc0610a009c50c57404406306252a06157d55babe51d7c500197c04000a511),(0x75040,0x101a801a1019e01a701a301a601a5019a019801a401a20199019701a0019f019d019b019c,0x106b78f01c6da8d300f5410170406f202655051a42929c6193ed2ae02766623e50f4280136d42970225112ae01251a02571201329903d5416ed5861fa63a3f21fc1f701a63a69d28801c9d55f12ae01d2a81f459a3940685e27505ae29c5a312869302754b8340137e952d5a21f42a82a801d3f202604e63a0137e952d5622ac5583eba6b5ad3e900601a63d),(0x74c00,1,0x107100501624701602322551f0265460481f60648e104821e7c971d5ac04000d8d204000b01d6e502664321b7c903b01302402a0235136432215192247b602d02e22102d9bc637512a2d0260370240320239a702507164c06903d70d16000955b04501904d01c53d03290a01205053d0325cc9bf0330515127f207401c06a0426c803700b01d01900389c),(0x71480,0x102f002eb02ee02ed02ef02ec02f1,0x10401f505851f9e3a3001c1f80436d3024a7002305801950ca6b4fa27901c3ac7627477122870240580a051101d06b01c4d902e04d28a0a057f02701b0a005828750f52a0431cb51d0431f453b0133000231f80a328a30a01257a28a02351a02e04d2187f807f51a34f04a70d2ad51903412b06d51a02960703801c02305570b1f40162aeace63d7534f81f501873f),(0x64c40,0x1010f01060109010d0108010e010a010c010b01070105011001040103,0x106f34938a01406e50c13b2b12b128550d67235c31e5ae35b5a359704d5973952ad31e0265507a57c204335935a06e1f71f035f5115a236204306f35f59565209502756301170a34904606c1f05e2562558aaf0408f450daaf74a9986da51a2880145b700636201764e01705b5e704d1f370b5140230070fe29928569b54535a34953a35953234396200404028550f),(0x74c80,0x1022c022b02280226022a0230021d02180223021e0217021a022f02320233022002250227021c0229021f021b022e02220221022d023102190224,0x106f1f30277675c185305852d48601f51904e51006406e50c47147018403849d24547003804301fa598338ae7190269d75a03a83a802605868601c51406724555d40580354c0351b205862501f035a7051402364d0438531f05f8a8601d97046f96f46e84101d96e8bd79084083fa7d78f6ed8bb7d661434353a0135322a85290135d10cf53b5292e5040064511),(0x60800,0x1000d000c0008000b000e000f000a0009,0x106b00f0265140560260670b360351402505600e0320839230830580ce90307f0b050d03c01605504d0af66551306497d05600705e0b300a02350f64b0675140227f70560120560b35f806561451e51454d05552d09e0ea9880b60265140ec51e8a802b0ec0d503d57e51c0eb0539d70550275130560120600560610a009c50c06461b04452a06155babe51d01a53b7dd00305c00a511),(0x74840,0x100b400b900b800ab00b700b100b500ac00ad00b300b600ae00b000b200af,0x12b02af04d3127c41f131b5eb5140120293195600380132ab0267802ae9d194803803d57f8d3515608ad602a0145b102a27876131802b01204a56d0388d35b15f201c00a64e51e64351085e51253d2a80259486f567731206a01d01463f5c22ac01d5ae04329e5a329c5a22ab5622aa83c2a95ad1f4a8d00d8ce0142a550f),(0x71080,0x102d602d802d7,0x123e5503ac1f04d81f04054e17585b64df04a27502851127a51474253002f5869f05134e023e51e7f602a01161102a0141ed70948723e2422ab02009c01a5e223e4059da48905177d26053c85a2753a950f2795196db48650f48950b4894372722b30174dc0874da48b0d26c903802e4545194df48650d4866ab4362ab4db4d648450f00f01c04352a3490130085bb6d0275697),(0x7c400,1,0x17ef04200e0235e302005b01ba2e61c01f7a605a0335e301201603e02f03f0247c67c802b6a45715c65175da6e704b0270590505635c105703805603501602f03f87389d0420259d957a05505404b52f02604950f02b8a551903f0525fd52f0305115715c65175fd02603054e04500d02004904a04b51104499d00904100404400403d01089c),(0x68c40,0x101450143014601410147014201440140,0x10120403e52bb01204a06e50d0226863ae6142bb02a34601254f01764202307f1fa51005502094b2865f834661b02b3c95143b807a6cb02b2079295d10078f450daaf74a9986da51a02376263e01f70b01328801d01238a03d5e204a57e0559ae51f3c30270300280126cb3461670200103449c579100604028601001a511)]

def blockj50 : List ProofJob := [(0x7d080,0x102e702ea02e902e8,0x100f01c09f23f6384e20384e403e24004a0282d25110384e24ee4f624004a0283aa51309f62402a4f83ad0380a303d52d5222420265da02701601409c70a52262d02e2407a453719e0ce08358001425807723c0af5130383aa01d09c70c5147421e009e5141f077205108002623c24051191748e4f702951e02a01461143685a45e01401a5116b40a34f251d46e01353ba8d00a697),(0x7d440,0x101ef,0x18593ec99302f5a001764d546ab460cab929768404920759502b04401194c02302b01494c34402a6a353367903156001c7159292bc53b01f03224540052e9b852b6da53c5689612be07246365d52e9b852b5689612be07246365d04001703a15901446204403552f0312075136d020701d0142862ae513),(0x79080,0x102e502e602e302e4,0x125a25a48f02e1250266324f14ef0255b63393390271ee4950a602651327a49842951a04025d51549809b0b209b59202659848556302e0281be0269381fa01a1f90269386446281fd5e302e5fc09f31925a0174364d601766c42953081152252809b25a02e0a902e05066609850f2603397ae0142750264ed50f42952943652a01c46e04351d01353b6d025d01a46c50f),(0x750c0,0x102fa02fe02fd02fb02fc,0x106b0170401f301706c51504000e42928a01201406c50c4261e054604985106c63b04306f67f07154666663b09f50504351e5fc02a64451e7fb5251f17b150d45402e48931450d5637605861ee9386f57f00d298d1ee3ef5130490171fa06e1f07bf01709f0176a354652400e66c57434946e5d135c01353b01d00b1f2014288511),(0x75080,0x102dd02da02dc02db,0x101c02501701605800f28799934925b1f338a5b60254980384ee0931250266320384e43df3df1ee5da0a32875136b40b63155f51fd5e302b23e0246324955144d702003b0770143901ee5130171c671e1ee02725750f1fa2584917bf3ac26025b09309b0a65921f003502608e5130931fd0320d52404e604e26f02608e5130273df7ae4e501101a2870d25135bb75300400b01a28749b511),(0x7d000,0x100840087008300860085,0x106b01c6a351471c0679ad1f00267802670678f902304801b5e30160a05f80330300500a351503e2870296e128603e0ee02608e26f2826c81df25351902b71c5b802a26900d2810eb50c532004064a680200255c402c02302b0a92510270500fb51a5da52d0280315fd53d16001701602701c54155b04501953b12801500624400b01a511),(0x70c80,0x101f201f001f1,0x15b554646d08323e62d25b08302762d468038994023240028038a3c24123f0380515f053c03b2cc9690266d902424070a64446802725b64446c4680261ee81d01701d02703918b26e0231ee93852a24081002e4682722cb02b6ab5226be5300d502604ea1d25a34960b18b03426ea2a00b51d64b53b7de55b00200a1f0040511),(0x70840,0x100890088008a,0x102503412550c03429250c0238d61f194c52a53c8338ae03860b9091101127cf0282935f304e0345135e701211c11c2962a202f9c05a002529f6282a02981fa2a10bc54f5270c22945b82930c050c02329e5611100c07a773c03829d0c003d29350f51d99d00904353b1f499b29212576b010513),(0x7d040,0x101c101bf01bd01be01bc01bb01ba01c0,0x100f06c0320175221f367c027292026a264053aa60309f3ec01702529c0a303d51555835c04354502340501752f3a950f06c4054413e401706c3ac40204e51f01303d0a098d3a95130a36b553c5a45f37596e603901d4053ac02902a8515c127943d0265147255610260d103168985302601427529250c52942a5ad0096d02993e97bf),(0x550c0,0x102f902f702f8,0x14266388a026004901406c50c0175460170491af06c68604306f67f07154666663b09f50504351e5fc02a64451e7fb5251f17b150d45402e48931450d5637605861ee9386f57f00d298d1ee3ef5130490171fa06e1f07bf01709f0176a354652400e66c00d52a46f49e51d35c31e53b33f288566),(0x7d480,0x102f2,0x102364d02685305850d41843d01d04031502601c02a06859576e02327838aa309d364d5140430176d00221f069b05b0400510400517a004e51001253308051701758669b1f301d4ff03894751429c23d51729c02406a25d65f0132ad63703051a0296070670240205e200d003a8d01931250c),(0x71440,0x101e401e801de01e901e701e101e201df01e301e601dc01db01e501dd01e0,0x104a7ef4449d560a5ac02e06d02f6bf51a0267cc02328500f03d5a07500495ae5a30245e32ae94c64a61453a01f57452a2b1aa85bb02504d52476052407244594401604a58606a51157a03b03e60a03065702f03590551103867800d01806a3120262995130150062852b950f),(0x64c00,0x1006d006c00650063006400690066006e006b006a006800670062,0x10051f91fa06f0161aa06d9d205822550c6f40431f01f250c06f51902604006f7a55410431f61f71f01f28985c21f80209d21fa0195f81f71f605e5ae21e02623d7c907a23d5ac1fa1f90400061fa0432030240ff6e56cd61f0267cc20703d01d50f558009a6b52a1f45bb1f41fa10a03d034a8a1010401f2019513),(0x79480,1,0x13ac0406870a328c00c01d01004301728c42928a05b0437a428f6421581f085c50f8d20172880260a068642928a6b80170a001968801328c2d728a0265305550258ae56151c0801552a72a652f54910d2a02da3016655138338ae6661b204e0239a72880a02889315c36d028850d),(0x75400,1,0x106b8549e30178ca00f68604328c28b28b0675147f755000d03d5f804828a5b57a628f03302b5339940b605806a02a89b5b502353c02d06d02d5141b50160640b66a128a030785044a9c2890450251fa04d53d05003d57f5195ac0276f201628a06403d6c80151f003d01d285511),(0x74400,1,0x10200256b8aaf53d00e02302202102385100f51f61c7a603b0337c80177e802f01b0247c67c802b6a40360170350145f303101b89d01c0160258640239b902602a51f01f7f094801a75d6d401e51185901901a00701901801ba8801489c)]

def blockj51 : List ProofJob := [(0x7d0c0,0x103060307,0x102a0b60a33150242ad06e50d00f5467f807a02706e63b04300e51d0230300770356321f84360931fd07a02d5f3a3353302602a0d50201ee3ef50c0d572a07a02003002a25726f63246e0178351fdadba274362ab6b80171280120ed01b2583130620357c501353b6d0289697),(0x7d400,1,0x100d01d06954d0130b351f0437600165466b800d0b350d01500e0675e30130b351f0220660260700260887a629403306d7c80160b32250242217c60702280329c60b602d8ef02d0350160640b602329003702422151300701c22101d28d0b328f513),(0x5d0c0,0x10305030203030304,0x102a0b60a33150242ad06e50d54602406e01d63b04352909f6a354652400e7424ff51e08352072271527350f08352427627655080d25d26e02651376101a59500e5d113253b6d0289697),(0x7d500,1,0x185828c02a00d2780670170220b306e50f2796d610401b9933870280645130132ad05119402960702604e51f03d02404763d06850d),(64,0x10333030b0330033203230329032a032d0318032003220324031d030f031a032603210311032b032803160313031f030e0319030c030d031c03270331032e0325031203150317032c03140310031b031e032f,0x102800179800f04304303227802238751f06b01d28b1f864d05b8d20172885636872e81cb2b10132887530194f602289b0054268549e30177e86860675147f755003d5f82b175300d77b5b50179e30177e868664b02700100b7de55b978aa004050f02600102500100e02400102300100d02200102100100c02000101f00101e00101d001a8600b97096f84196e8bd00a79084000983f634a7d78f6ed8bb7d600583c0045ad539)]

def d583 : DomainData := ((0xffffffffffffffff,11),(591,821),(127,0x10334),[blockr0,blockr1,blockr2,blockr3,blockr4,blockr5,blockr6,blockr7,blockr8,blockr9,blockr10,blockr11,blockr12,blockr13,blockr14,blockr15,blockr16,blockr17,blockr18,blockr19,blockr20,blockr21,blockr22,blockr23,blockr24,blockr25,blockr26,blockr27,blockr28,blockr29,blockr30,blockr31,blockr32,blockr33,blockr34,blockr35,blockr36,blockr37,blockr38,blockr39,blockr40,blockr41,blockr42,blockr43,blockr44,blockr45,blockr46,blockr47,blockr48,blockr49,blockr50,blockr51,blockr52,blockr53,blockr54,blockr55,blockr56,blockr57,blockr58,blockr59,blockr60,blockr61,blockr62,blockr63,blockr64,blockr65,blockr66,blockr67,blockr68,blockr69,blockr70,blockr71,blockr72,blockr73,blockr74,blockr75,blockr76,blockr77,blockr78,blockr79,blockr80],[blockj0,blockj1,blockj2,blockj3,blockj4,blockj5,blockj6,blockj7,blockj8,blockj9,blockj10,blockj11,blockj12,blockj13,blockj14,blockj15,blockj16,blockj17,blockj18,blockj19,blockj20,blockj21,blockj22,blockj23,blockj24,blockj25,blockj26,blockj27,blockj28,blockj29,blockj30,blockj31,blockj32,blockj33,blockj34,blockj35,blockj36,blockj37,blockj38,blockj39,blockj40,blockj41,blockj42,blockj43,blockj44,blockj45,blockj46,blockj47,blockj48,blockj49,blockj50,blockj51])

def domains : Domains := [[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15],[d16,d17,d18,d19,d20,d21,d22,d23,d24,d25,d26,d27,d28,d29,d30,d31],[d32,d33,d34,d35,d36,d37,d38,d39,d40,d41,d42,d43,d44,d45,d46,d47],[d48,d49,d50,d51,d52,d53,d54,d55,d56,d57,d58,d59,d60,d61,d62,d63],[d64,d65,d66,d67,d68,d69,d70,d71,d72,d73,d74,d75,d76,d77,d78,d79],[d80,d81,d82,d83,d84,d85,d86,d87,d88,d89,d90,d91,d92,d93,d94,d95],[d96,d97,d98,d99,d100,d101,d102,d103,d104,d105,d106,d107,d108,d109,d110,d111],[d112,d113,d114,d115,d116,d117,d118,d119,d120,d121,d122,d123,d124,d125,d126,d127],[d128,d129,d130,d131,d132,d133,d134,d135,d136,d137,d138,d139,d140,d141,d142,d143],[d144,d145,d146,d147,d148,d149,d150,d151,d152,d153,d154,d155,d156,d157,d158,d159],[d160,d161,d162,d163,d164,d165,d166,d167,d168,d169,d170,d171,d172,d173,d174,d175],[d176,d177,d178,d179,d180,d181,d182,d183,d184,d185,d186,d187,d188,d189,d190,d191],[d192,d193,d194,d195,d196,d197,d198,d199,d200,d201,d202,d203,d204,d205,d206,d207],[d208,d209,d210,d211,d212,d213,d214,d215,d216,d217,d218,d219,d220,d221,d222,d223],[d224,d225,d226,d227,d228,d229,d230,d231,d232,d233,d234,d235,d236,d237,d238,d239],[d240,d241,d242,d243,d244,d245,d246,d247,d248,d249,d250,d251,d252,d253,d254,d255],[d256,d257,d258,d259,d260,d261,d262,d263,d264,d265,d266,d267,d268,d269,d270,d271],[d272,d273,d274,d275,d276,d277,d278,d279,d280,d281,d282,d283,d284,d285,d286,d287],[d288,d289,d290,d291,d292,d293,d294,d295,d296,d297,d298,d299,d300,d301,d302,d303],[d304,d305,d306,d307,d308,d309,d310,d311,d312,d313,d314,d315,d316,d317,d318,d319],[d320,d321,d322,d323,d324,d325,d326,d327,d328,d329,d330,d331,d332,d333,d334,d335],[d336,d337,d338,d339,d340,d341,d342,d343,d344,d345,d346,d347,d348,d349,d350,d351],[d352,d353,d354,d355,d356,d357,d358,d359,d360,d361,d362,d363,d364,d365,d366,d367],[d368,d369,d370,d371,d372,d373,d374,d375,d376,d377,d378,d379,d380,d381,d382,d383],[d384,d385,d386,d387,d388,d389,d390,d391,d392,d393,d394,d395,d396,d397,d398,d399],[d400,d401,d402,d403,d404,d405,d406,d407,d408,d409,d410,d411,d412,d413,d414,d415],[d416,d417,d418,d419,d420,d421,d422,d423,d424,d425,d426,d427,d428,d429,d430,d431],[d432,d433,d434,d435,d436,d437,d438,d439,d440,d441,d442,d443,d444,d445,d446,d447],[d448,d449,d450,d451,d452,d453,d454,d455,d456,d457,d458,d459,d460,d461,d462,d463],[d464,d465,d466,d467,d468,d469,d470,d471,d472,d473,d474,d475,d476,d477,d478,d479],[d480,d481,d482,d483,d484,d485,d486,d487,d488,d489,d490,d491,d492,d493,d494,d495],[d496,d497,d498,d499,d500,d501,d502,d503,d504,d505,d506,d507,d508,d509,d510,d511],[d512,d513,d514,d515,d516,d517,d518,d519,d520,d521,d522,d523,d524,d525,d526,d527],[d528,d529,d530,d531,d532,d533,d534,d535,d536,d537,d538,d539,d540,d541,d542,d543],[d544,d545,d546,d547,d548,d549,d550,d551,d552,d553,d554,d555,d556,d557,d558,d559],[d560,d561,d562,d563,d564,d565,d566,d567,d568,d569,d570,d571,d572,d573,d574,d575],[d576,d577,d578,d579,d580,d581,d582,d583]]

def owners : List (List Nat) := [digits 10 16 0x6158561585615816058160581605816058160581,digits 10 16 0x6198661986619866198661986619866158561585,digits 10 16 0x6298a6298a629866198661986619866198661986,List.replicate 16 394,digits 10 16 0x655956559564190641906419062d8b62d8b62d8b,digits 10 16 0x775d5755d5755d5755d5755cb72dcb725c972595,digits 10 16 0x7a9e0781e0781e0781dd775dd775dd775dd775dd,List.replicate 16 490,digits 10 16 0x7c9f27c9f27c9f27c9f27c9f27a9ea7a9ea7a9ea,digits 10 16 0x7d5f57d5f27c9f27c9f27c9f27c9f27c9f27c9f2,List.replicate 16 501,digits 10 16 0x7e1f87e1f87e1f87e1f77ddf77ddf77ddf77ddf7,digits 10 16 0x7fdff7fdff7fdfd7f5fd7f5f87e1f87e1f87e1f8,List.replicate 16 511,digits 10 16 0x80a0280a0280a027fdff7fdff7fdff7fdff7fdff,digits 10 16 0x82e0b82e0b82e0b82e0982609826098260982602,List.replicate 16 523,digits 10 16 0x8320c8320c8320c8320c8320c8320c82e0b82e0b,List.replicate 16 524,List.replicate 16 524,digits 10 16 0x83a0d8360d8360d8360d8360d8360d8320c8320c,digits 10 16 0x846118460f83e0f83e0f83e0f83a0e83a0e83a0e,digits 10 16 0x85a1685a15852148521384e1284a1284a1284611,digits 10 16 0x866188621886218862188621885e1785e1785e16,digits 10 16 0x87e1f87e1f87e1f8721c8721c8721c8721986619,List.replicate 16 544,digits 10 16 0x8862188621886218862188620882208822088220,List.replicate 16 545,digits 10 16 0x88e2388e2388a2288a2288a22886218862188621,digits 10 16 0x8aa298a6298a6298a62789a2689a2688e2388e23,digits 10 16 0x8ae2b8ae2b8ae2b8ae2b8ae2b8ae2b8ae2b8aa2a,digits 10 16 0x8be2f8be2f8be2f8be2d8b62d8b62d8ae2b8ae2b,List.replicate 16 559,List.replicate 16 559,digits 10 16 0x8da368da338ce338ce338ca328ca328ca328ca2f,digits 10 16 0x8fa3e8f63d8f63d8da368da368da368da368da36,digits 10 16 0x91e4591645912449123f8fe3e8fa3e8fa3e8fa3e,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 16 583,List.replicate 4 583]

def targetTable : Nat := 4596679377998753786

def domainTest := domainCheck domains owners targetTable 1412

def jobTest := globalJob domains owners targetTable book

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD0 : SectionOK domainTest 0 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD1 : SectionOK domainTest 12 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD2 : SectionOK domainTest 24 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD3 : SectionOK domainTest 36 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD4 : SectionOK domainTest 48 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD5 : SectionOK domainTest 60 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD6 : SectionOK domainTest 72 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD7 : SectionOK domainTest 84 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD8 : SectionOK domainTest 96 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD9 : SectionOK domainTest 108 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD10 : SectionOK domainTest 120 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD11 : SectionOK domainTest 132 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD12 : SectionOK domainTest 144 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD13 : SectionOK domainTest 156 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD14 : SectionOK domainTest 168 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD15 : SectionOK domainTest 180 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD16 : SectionOK domainTest 192 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD17 : SectionOK domainTest 204 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD18 : SectionOK domainTest 216 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD19 : SectionOK domainTest 228 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD20 : SectionOK domainTest 240 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD21 : SectionOK domainTest 252 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD22 : SectionOK domainTest 264 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD23 : SectionOK domainTest 276 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD24 : SectionOK domainTest 288 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD25 : SectionOK domainTest 300 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD26 : SectionOK domainTest 312 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD27 : SectionOK domainTest 324 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD28 : SectionOK domainTest 336 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD29 : SectionOK domainTest 348 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD30 : SectionOK domainTest 360 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD31 : SectionOK domainTest 372 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD32 : SectionOK domainTest 384 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD33 : SectionOK domainTest 396 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD34 : SectionOK domainTest 408 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD35 : SectionOK domainTest 420 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD36 : SectionOK domainTest 432 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD37 : SectionOK domainTest 444 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD38 : SectionOK domainTest 456 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD39 : SectionOK domainTest 468 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD40 : SectionOK domainTest 480 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD41 : SectionOK domainTest 492 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD42 : SectionOK domainTest 504 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD43 : SectionOK domainTest 516 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD44 : SectionOK domainTest 528 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD45 : SectionOK domainTest 540 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD46 : SectionOK domainTest 552 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD47 : SectionOK domainTest 564 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hD48 : SectionOK domainTest 576 8 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 18000 in
lemma hDAll : SectionOK domainTest 0 584 := (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend hD0 (sectionAppend hD1 hD2)) (sectionAppend hD3 (sectionAppend hD4 hD5))) (sectionAppend (sectionAppend hD6 (sectionAppend hD7 hD8)) (sectionAppend hD9 (sectionAppend hD10 hD11)))) (sectionAppend (sectionAppend (sectionAppend hD12 (sectionAppend hD13 hD14)) (sectionAppend hD15 (sectionAppend hD16 hD17))) (sectionAppend (sectionAppend hD18 (sectionAppend hD19 hD20)) (sectionAppend hD21 (sectionAppend hD22 hD23))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend hD24 (sectionAppend hD25 hD26)) (sectionAppend hD27 (sectionAppend hD28 hD29))) (sectionAppend (sectionAppend hD30 (sectionAppend hD31 hD32)) (sectionAppend hD33 (sectionAppend hD34 hD35)))) (sectionAppend (sectionAppend (sectionAppend hD36 (sectionAppend hD37 hD38)) (sectionAppend hD39 (sectionAppend hD40 hD41))) (sectionAppend (sectionAppend hD42 (sectionAppend hD43 hD44)) (sectionAppend (sectionAppend hD45 hD46) (sectionAppend hD47 hD48))))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ0 : SectionOK jobTest 0 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ1 : SectionOK jobTest 10 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ2 : SectionOK jobTest 20 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ3 : SectionOK jobTest 30 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ4 : SectionOK jobTest 40 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ5 : SectionOK jobTest 50 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ6 : SectionOK jobTest 60 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ7 : SectionOK jobTest 70 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ8 : SectionOK jobTest 80 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ9 : SectionOK jobTest 90 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ10 : SectionOK jobTest 100 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ11 : SectionOK jobTest 110 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ12 : SectionOK jobTest 120 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ13 : SectionOK jobTest 130 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ14 : SectionOK jobTest 140 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ15 : SectionOK jobTest 150 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ16 : SectionOK jobTest 160 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ17 : SectionOK jobTest 170 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ18 : SectionOK jobTest 180 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ19 : SectionOK jobTest 190 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ20 : SectionOK jobTest 200 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ21 : SectionOK jobTest 210 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ22 : SectionOK jobTest 220 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ23 : SectionOK jobTest 230 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ24 : SectionOK jobTest 240 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ25 : SectionOK jobTest 250 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ26 : SectionOK jobTest 260 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ27 : SectionOK jobTest 270 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ28 : SectionOK jobTest 280 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ29 : SectionOK jobTest 290 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ30 : SectionOK jobTest 300 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ31 : SectionOK jobTest 310 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ32 : SectionOK jobTest 320 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ33 : SectionOK jobTest 330 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ34 : SectionOK jobTest 340 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ35 : SectionOK jobTest 350 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ36 : SectionOK jobTest 360 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ37 : SectionOK jobTest 370 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ38 : SectionOK jobTest 380 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ39 : SectionOK jobTest 390 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ40 : SectionOK jobTest 400 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ41 : SectionOK jobTest 410 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ42 : SectionOK jobTest 420 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ43 : SectionOK jobTest 430 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ44 : SectionOK jobTest 440 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ45 : SectionOK jobTest 450 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ46 : SectionOK jobTest 460 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ47 : SectionOK jobTest 470 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ48 : SectionOK jobTest 480 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ49 : SectionOK jobTest 490 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ50 : SectionOK jobTest 500 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ51 : SectionOK jobTest 510 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ52 : SectionOK jobTest 520 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ53 : SectionOK jobTest 530 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ54 : SectionOK jobTest 540 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ55 : SectionOK jobTest 550 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ56 : SectionOK jobTest 560 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ57 : SectionOK jobTest 570 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ58 : SectionOK jobTest 580 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ59 : SectionOK jobTest 590 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ60 : SectionOK jobTest 600 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ61 : SectionOK jobTest 610 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ62 : SectionOK jobTest 620 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ63 : SectionOK jobTest 630 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ64 : SectionOK jobTest 640 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ65 : SectionOK jobTest 650 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ66 : SectionOK jobTest 660 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ67 : SectionOK jobTest 670 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ68 : SectionOK jobTest 680 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ69 : SectionOK jobTest 690 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ70 : SectionOK jobTest 700 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ71 : SectionOK jobTest 710 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ72 : SectionOK jobTest 720 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ73 : SectionOK jobTest 730 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ74 : SectionOK jobTest 740 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ75 : SectionOK jobTest 750 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ76 : SectionOK jobTest 760 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ77 : SectionOK jobTest 770 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ78 : SectionOK jobTest 780 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ79 : SectionOK jobTest 790 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ80 : SectionOK jobTest 800 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ81 : SectionOK jobTest 810 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ82 : SectionOK jobTest 820 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ83 : SectionOK jobTest 830 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ84 : SectionOK jobTest 840 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ85 : SectionOK jobTest 850 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ86 : SectionOK jobTest 860 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ87 : SectionOK jobTest 870 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ88 : SectionOK jobTest 880 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ89 : SectionOK jobTest 890 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ90 : SectionOK jobTest 900 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ91 : SectionOK jobTest 910 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ92 : SectionOK jobTest 920 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ93 : SectionOK jobTest 930 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ94 : SectionOK jobTest 940 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ95 : SectionOK jobTest 950 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ96 : SectionOK jobTest 960 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ97 : SectionOK jobTest 970 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ98 : SectionOK jobTest 980 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ99 : SectionOK jobTest 990 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ100 : SectionOK jobTest 1000 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ101 : SectionOK jobTest 1010 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ102 : SectionOK jobTest 1020 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ103 : SectionOK jobTest 1030 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ104 : SectionOK jobTest 1040 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ105 : SectionOK jobTest 1050 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ106 : SectionOK jobTest 1060 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ107 : SectionOK jobTest 1070 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ108 : SectionOK jobTest 1080 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ109 : SectionOK jobTest 1090 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ110 : SectionOK jobTest 1100 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ111 : SectionOK jobTest 1110 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ112 : SectionOK jobTest 1120 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ113 : SectionOK jobTest 1130 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ114 : SectionOK jobTest 1140 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ115 : SectionOK jobTest 1150 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ116 : SectionOK jobTest 1160 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ117 : SectionOK jobTest 1170 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ118 : SectionOK jobTest 1180 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ119 : SectionOK jobTest 1190 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ120 : SectionOK jobTest 1200 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ121 : SectionOK jobTest 1210 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ122 : SectionOK jobTest 1220 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ123 : SectionOK jobTest 1230 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ124 : SectionOK jobTest 1240 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ125 : SectionOK jobTest 1250 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ126 : SectionOK jobTest 1260 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ127 : SectionOK jobTest 1270 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ128 : SectionOK jobTest 1280 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ129 : SectionOK jobTest 1290 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ130 : SectionOK jobTest 1300 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ131 : SectionOK jobTest 1310 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ132 : SectionOK jobTest 1320 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ133 : SectionOK jobTest 1330 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ134 : SectionOK jobTest 1340 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ135 : SectionOK jobTest 1350 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ136 : SectionOK jobTest 1360 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ137 : SectionOK jobTest 1370 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ138 : SectionOK jobTest 1380 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ139 : SectionOK jobTest 1390 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ140 : SectionOK jobTest 1400 10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
lemma hJ141 : SectionOK jobTest 1410 2 := by
  refine ⟨?_,?_,True.intro⟩ <;> decide +kernel

set_option maxRecDepth 18000 in
lemma hJAll : SectionOK jobTest 0 1412 := (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend hJ0 hJ1) (sectionAppend hJ2 hJ3)) (sectionAppend (sectionAppend hJ4 hJ5) (sectionAppend hJ6 hJ7))) (sectionAppend (sectionAppend (sectionAppend hJ8 hJ9) (sectionAppend hJ10 hJ11)) (sectionAppend (sectionAppend hJ12 hJ13) (sectionAppend hJ14 (sectionAppend hJ15 hJ16))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend hJ17 hJ18) (sectionAppend hJ19 hJ20)) (sectionAppend (sectionAppend hJ21 hJ22) (sectionAppend hJ23 (sectionAppend hJ24 hJ25)))) (sectionAppend (sectionAppend (sectionAppend hJ26 hJ27) (sectionAppend hJ28 hJ29)) (sectionAppend (sectionAppend hJ30 hJ31) (sectionAppend hJ32 (sectionAppend hJ33 hJ34)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend hJ35 hJ36) (sectionAppend hJ37 hJ38)) (sectionAppend (sectionAppend hJ39 hJ40) (sectionAppend hJ41 (sectionAppend hJ42 hJ43)))) (sectionAppend (sectionAppend (sectionAppend hJ44 hJ45) (sectionAppend hJ46 hJ47)) (sectionAppend (sectionAppend hJ48 hJ49) (sectionAppend hJ50 (sectionAppend hJ51 hJ52))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend hJ53 hJ54) (sectionAppend hJ55 hJ56)) (sectionAppend (sectionAppend hJ57 hJ58) (sectionAppend hJ59 (sectionAppend hJ60 hJ61)))) (sectionAppend (sectionAppend (sectionAppend hJ62 hJ63) (sectionAppend hJ64 hJ65)) (sectionAppend (sectionAppend hJ66 hJ67) (sectionAppend hJ68 (sectionAppend hJ69 hJ70))))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend hJ71 hJ72) (sectionAppend hJ73 hJ74)) (sectionAppend (sectionAppend hJ75 hJ76) (sectionAppend hJ77 hJ78))) (sectionAppend (sectionAppend (sectionAppend hJ79 hJ80) (sectionAppend hJ81 hJ82)) (sectionAppend (sectionAppend hJ83 hJ84) (sectionAppend hJ85 (sectionAppend hJ86 hJ87))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend hJ88 hJ89) (sectionAppend hJ90 hJ91)) (sectionAppend (sectionAppend hJ92 hJ93) (sectionAppend hJ94 (sectionAppend hJ95 hJ96)))) (sectionAppend (sectionAppend (sectionAppend hJ97 hJ98) (sectionAppend hJ99 hJ100)) (sectionAppend (sectionAppend hJ101 hJ102) (sectionAppend hJ103 (sectionAppend hJ104 hJ105)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend hJ106 hJ107) (sectionAppend hJ108 hJ109)) (sectionAppend (sectionAppend hJ110 hJ111) (sectionAppend hJ112 (sectionAppend hJ113 hJ114)))) (sectionAppend (sectionAppend (sectionAppend hJ115 hJ116) (sectionAppend hJ117 hJ118)) (sectionAppend (sectionAppend hJ119 hJ120) (sectionAppend hJ121 (sectionAppend hJ122 hJ123))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend hJ124 hJ125) (sectionAppend hJ126 hJ127)) (sectionAppend (sectionAppend hJ128 hJ129) (sectionAppend hJ130 (sectionAppend hJ131 hJ132)))) (sectionAppend (sectionAppend (sectionAppend hJ133 hJ134) (sectionAppend hJ135 hJ136)) (sectionAppend (sectionAppend hJ137 hJ138) (sectionAppend hJ139 (sectionAppend hJ140 hJ141))))))))

set_option maxRecDepth 19000 in
lemma lastFloor : LowU true 0xffffffffffffffff targetTable 12 := certifiedDomain hDAll hJAll 583 (by decide)

lemma gateLower14 (s : Nat) (hs : HasCircuitSize 6 (fOf targetTable) s) : 14 ≤ s := by
  obtain ⟨C, legal, size, computes⟩ := hs
  have negs := markov2_of_chain (tab := targetTable) (p0 := 1) (p1 := 37) (p2 := 39) (p3 := 63) legal computes
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have bins := lowU_to_circ_lb lastFloor (by decide) C legal (fun h => by cases h) computes
  have part := countP_split C.gates
  change C.gates.length ≤ s at size
  omega

end PEqualNP.Outside.V_meta_127248__k14

theorem PEqualNP.Outside.V_meta_127248__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4596679377998753786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4596679377998753786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127248__k14.upper, PEqualNP.Outside.V_meta_127248__k14.gateLower14⟩
