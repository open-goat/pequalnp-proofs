import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94758__k9
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega


def effIn (g : Gate) : List Nat :=
  match g.op with
  | GateOp.not => g.inputs.take 1
  | _ => g.inputs

def bOf (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem stepAnd2_none (a1 a2 : SVal) (nw : Nat) (h : (∃ v, a1 = SVal.c v) ∨ (∃ v, a2 = SVal.c v)) :
    (stepAnd2 a1 a2 nw).2 = none := by
  rcases a1 with b1 | i1 <;> rcases a2 with b2 | i2 <;> (try cases b1) <;> (try cases b2) <;> simp_all [stepAnd2]

theorem stepOr2_none (a1 a2 : SVal) (nw : Nat) (h : (∃ v, a1 = SVal.c v) ∨ (∃ v, a2 = SVal.c v)) :
    (stepOr2 a1 a2 nw).2 = none := by
  rcases a1 with b1 | i1 <;> rcases a2 with b2 | i2 <;> (try cases b1) <;> (try cases b2) <;> simp_all [stepOr2]

theorem step_none_of_const (g : Gate) (mp : List SVal) (nw k : Nat) (v : Bool)
    (hk : k ∈ effIn g) (hv : svGet mp k = SVal.c v) : (stepGate g mp nw).2 = none := by
  rcases g with ⟨op, ins⟩
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> cases op <;>
    simp_all [effIn, stepGate, stepNot1]
  all_goals first
    | (apply stepAnd2_none; rcases hk with rfl | rfl <;> simp_all)
    | (apply stepOr2_none; rcases hk with rfl | rfl <;> simp_all)
    | skip

theorem stepAnd2_const (a1 a2 : SVal) (nw : Nat) (h : a1 = SVal.c false ∨ a2 = SVal.c false) :
    ∃ v, (stepAnd2 a1 a2 nw).1 = SVal.c v := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · rcases a1 with b1 | i1
    · cases b1 <;> exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩

theorem stepOr2_const (a1 a2 : SVal) (nw : Nat) (h : a1 = SVal.c true ∨ a2 = SVal.c true) :
    ∃ v, (stepOr2 a1 a2 nw).1 = SVal.c v := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · rcases a1 with b1 | i1
    · cases b1 <;> exact ⟨true, rfl⟩
    · exact ⟨true, rfl⟩

theorem step_const (g : Gate) (mp : List SVal) (nw k : Nat)
    (hk : k ∈ effIn g) (hv : svGet mp k = SVal.c (bOf g)) : ∃ v, (stepGate g mp nw).1 = SVal.c v := by
  rcases g with ⟨op, ins⟩
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> cases op <;>
    simp only [effIn, bOf, List.mem_cons, List.not_mem_nil, or_false, List.take, List.mem_singleton] at hk hv <;>
    simp only [stepGate, stepNot1]
  all_goals first
    | exact ⟨_, rfl⟩
    | (subst hk; rw [hv]; exact ⟨_, rfl⟩)
    | (apply stepAnd2_const; rcases hk with rfl | rfl <;> simp [hv])
    | (apply stepOr2_const; rcases hk with rfl | rfl <;> simp [hv])
    | skip

theorem reduce_append (l1 l2 : List Gate) (nw : Nat) (mp : List SVal) :
    reduceGates nw (l1 ++ l2) mp =
      ((reduceGates (nw + (reduceGates nw l1 mp).2.length) l2 (reduceGates nw l1 mp).1).1,
       (reduceGates nw l1 mp).2 ++
         (reduceGates (nw + (reduceGates nw l1 mp).2.length) l2 (reduceGates nw l1 mp).1).2) := by
  induction l1 generalizing nw mp with
  | nil => simp [reduceGates]
  | cons g l1 ih =>
    simp only [List.cons_append, reduceGates]
    cases h : (stepGate g mp nw).2 with
    | none => simp only [ih]
    | some g' =>
      have e : ∀ L, nw + 1 + L = nw + (L + 1) := fun L => by omega
      simp only [ih, e, List.length_cons, List.cons_append]

theorem reduce_len1 (gs : List Gate) (nw : Nat) (mp : List SVal) :
    (reduceGates nw gs mp).1.length = mp.length + gs.length := by
  induction gs generalizing nw mp with
  | nil => simp [reduceGates]
  | cons g gs ih =>
    simp only [reduceGates]
    cases h : (stepGate g mp nw).2 with
    | none => simp [ih]; omega
    | some g' => simp [ih]; omega

theorem reduce_prefix (gs : List Gate) (nw : Nat) (mp : List SVal) (k : Nat) (hk : k < mp.length) :
    svGet (reduceGates nw gs mp).1 k = svGet mp k := by
  induction gs generalizing nw mp with
  | nil => simp [reduceGates]
  | cons g gs ih =>
    simp only [reduceGates]
    cases h : (stepGate g mp nw).2 with
    | none =>
      simp only
      rw [ih _ _ (by simp; omega)]; exact svGet_append_lt _ _ _ hk
    | some g' =>
      simp only
      rw [ih _ _ (by simp; omega)]; exact svGet_append_lt _ _ _ hk


def dg : Gate := ⟨GateOp.and, []⟩

def RM (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (j : Nat) : List SVal × List Gate :=
  reduceGates nw0 (gs.take j) mp0

theorem take_succ_getD (gs : List Gate) (j : Nat) (h : j < gs.length) :
    gs.take (j + 1) = gs.take j ++ [gs.getD j dg] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem rm_succ (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (j : Nat) (h : j < gs.length) :
    RM nw0 mp0 gs (j + 1) =
      ((RM nw0 mp0 gs j).1 ++ [(stepGate (gs.getD j dg) (RM nw0 mp0 gs j).1 (nw0 + (RM nw0 mp0 gs j).2.length)).1],
       (RM nw0 mp0 gs j).2 ++ ((stepGate (gs.getD j dg) (RM nw0 mp0 gs j).1 (nw0 + (RM nw0 mp0 gs j).2.length)).2).toList) := by
  unfold RM
  rw [take_succ_getD gs j h, reduce_append]
  cases hs : (stepGate (gs.getD j dg) (reduceGates nw0 (gs.take j) mp0).1
      (nw0 + (reduceGates nw0 (gs.take j) mp0).2.length)).2 <;> simp [reduceGates, hs, -List.getD_eq_getElem?_getD]

theorem rm_len1 (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (j : Nat) (h : j ≤ gs.length) :
    (RM nw0 mp0 gs j).1.length = mp0.length + j := by
  unfold RM; rw [reduce_len1]; simp; omega

theorem rm_E_succ (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (j : Nat) (h : j < gs.length) :
    (RM nw0 mp0 gs (j + 1)).2.length ≤ (RM nw0 mp0 gs j).2.length + 1 := by
  rw [rm_succ nw0 mp0 gs j h]
  cases (stepGate (gs.getD j dg) (RM nw0 mp0 gs j).1 (nw0 + (RM nw0 mp0 gs j).2.length)).2 <;> simp

theorem rm_E_none (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (j : Nat) (h : j < gs.length)
    (hn : (stepGate (gs.getD j dg) (RM nw0 mp0 gs j).1 (nw0 + (RM nw0 mp0 gs j).2.length)).2 = none) :
    (RM nw0 mp0 gs (j + 1)).2.length = (RM nw0 mp0 gs j).2.length := by
  rw [rm_succ nw0 mp0 gs j h, hn]; simp

theorem rm_E_le (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (a : Nat) :
    ∀ d, a + d ≤ gs.length → (RM nw0 mp0 gs (a + d)).2.length ≤ (RM nw0 mp0 gs a).2.length + d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have := rm_E_succ nw0 mp0 gs (a + d) (by omega)
    have := ih (by omega)
    rw [← Nat.add_assoc]; omega

theorem rm_zero (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) : (RM nw0 mp0 gs 0).2.length = 0 := by
  simp [RM, reduceGates]

theorem rm_full (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) :
    RM nw0 mp0 gs gs.length = reduceGates nw0 gs mp0 := by
  simp [RM]

theorem count2 (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (j1 j2 : Nat) (h12 : j1 < j2)
    (h2 : j2 < gs.length)
    (hn1 : (stepGate (gs.getD j1 dg) (RM nw0 mp0 gs j1).1 (nw0 + (RM nw0 mp0 gs j1).2.length)).2 = none)
    (hn2 : (stepGate (gs.getD j2 dg) (RM nw0 mp0 gs j2).1 (nw0 + (RM nw0 mp0 gs j2).2.length)).2 = none) :
    (reduceGates nw0 gs mp0).2.length + 2 ≤ gs.length := by
  have a1 := rm_E_le nw0 mp0 gs 0 j1 (by omega)
  have b1 := rm_E_none nw0 mp0 gs j1 (by omega) hn1
  have a2 := rm_E_le nw0 mp0 gs (j1 + 1) (j2 - (j1 + 1)) (by omega)
  have b2 := rm_E_none nw0 mp0 gs j2 h2 hn2
  have a3 := rm_E_le nw0 mp0 gs (j2 + 1) (gs.length - (j2 + 1)) (by omega)
  rw [rm_zero] at a1
  simp only [Nat.zero_add] at a1
  have e2 : j1 + 1 + (j2 - (j1 + 1)) = j2 := by omega
  have e3 : j2 + 1 + (gs.length - (j2 + 1)) = gs.length := by omega
  rw [e2] at a2; rw [e3, rm_full] at a3
  omega

theorem rm_mono (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (a : Nat) :
    ∀ d, a + d ≤ gs.length → ∀ k, k < mp0.length + a →
      svGet (RM nw0 mp0 gs (a + d)).1 k = svGet (RM nw0 mp0 gs a).1 k := by
  intro d
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro hd k hk
    rw [← Nat.add_assoc, rm_succ nw0 mp0 gs (a + d) (by omega)]
    rw [svGet_append_lt _ _ _ (by rw [rm_len1 _ _ _ _ (by omega)]; omega)]
    exact ih (by omega) k hk

theorem rm_input (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (j : Nat) (hj : j ≤ gs.length)
    (k : Nat) (hk : k < mp0.length) : svGet (RM nw0 mp0 gs j).1 k = svGet mp0 k := by
  have := rm_mono nw0 mp0 gs 0 j (by omega) k (by omega)
  simp only [Nat.zero_add] at this
  rw [this]; simp [RM, reduceGates]

theorem rm_gate (nw0 : Nat) (mp0 : List SVal) (gs : List Gate) (J j : Nat) (hJ : J < j) (hj : j ≤ gs.length) :
    svGet (RM nw0 mp0 gs j).1 (mp0.length + J) =
      (stepGate (gs.getD J dg) (RM nw0 mp0 gs J).1 (nw0 + (RM nw0 mp0 gs J).2.length)).1 := by
  have := rm_mono nw0 mp0 gs (J + 1) (j - (J + 1)) (by omega) (mp0.length + J) (by omega)
  rw [show J + 1 + (j - (J + 1)) = j by omega] at this
  rw [this, rm_succ nw0 mp0 gs J (by omega)]
  have hl := rm_len1 nw0 mp0 gs J (by omega)
  rw [← hl]; exact svGet_append_eq _ _

theorem eval_congr (g : Gate) (w0 w1 : List Bool)
    (h : ∀ k ∈ effIn g, w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, ins⟩
  cases op with
  | not =>
    rcases ins with _ | ⟨a, rest⟩
    · rfl
    · simp only [effIn, List.take, List.mem_singleton, forall_eq] at h
      simp only [GateOp.eval, List.map_cons, List.headD_cons, h]
  | and | or | mod _ | maj =>
    have : (ins.map fun i => w0.getD i false) = ins.map fun i => w1.getD i false :=
      List.map_congr_left (fun k hk => h k hk)
    simp only [this]

theorem fold_agree (gs : List Gate) (S : Nat → Prop) :
    ∀ (w0 w1 : List Bool), w0.length = w1.length →
    (∀ k, ¬ S k → w0.getD k false = w1.getD k false) →
    (∀ j, j < gs.length → S (w0.length + j) ∨ ∀ k ∈ effIn (gs.getD j dg), ¬ S k ∨ w0.length + j ≤ k) →
    ∀ k, ¬ S k → (foldWires gs w0).getD k false = (foldWires gs w1).getD k false := by
  induction gs with
  | nil => intro w0 w1 _ hag _; simpa [foldWires] using hag
  | cons g gs ih =>
    intro w0 w1 hl hag hok
    have hf : ∀ w, foldWires (g :: gs) w = foldWires gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) :=
      fun w => rfl
    rw [hf, hf]
    apply ih
    · simp [hl]
    · intro k hk
      by_cases hk1 : k < w0.length
      · rw [List.getD_append _ _ _ _ hk1, List.getD_append _ _ _ _ (by omega)]; exact hag k hk
      · by_cases hk2 : k = w0.length
        · subst hk2
          rw [List.getD_append_right _ _ _ _ (le_refl _), List.getD_append_right _ _ _ _ (by omega)]
          simp only [Nat.sub_self, hl, List.getD_cons_zero]
          have h0 := hok 0 (by simp)
          simp only [Nat.add_zero, List.getD_cons_zero, dg] at h0
          rcases h0 with h0 | h0
          · rw [hl] at hk; exact absurd h0 (by rw [hl]; exact hk)
          · apply eval_congr
            intro k' hk'
            rcases h0 k' hk' with h' | h'
            · exact hag k' h'
            · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    · intro j hj
      have := hok (j + 1) (by simp; omega)
      simp only [List.length_append, List.length_singleton] 
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this


theorem red_inv {n : Nat} (i : Fin (n + 1)) (b : Bool) (C : Circuit) (hC : FanInTwo C) :
    ∀ x : Fin n → Bool,
      (reduceGates n C.gates (initMap n i b)).2.length ≤ C.gates.length ∧
      (∀ g' ∈ (reduceGates n C.gates (initMap n i b)).2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires (reduceGates n C.gates (initMap n i b)).2 (List.ofFn x)) (svGet (reduceGates n C.gates (initMap n i b)).1 k)) := by
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  exact fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan

theorem out_wire {n : Nat} (i : Fin (n + 1)) (b : Bool) (f : (Fin (n + 1) → Bool) → Bool)
    (g : (Fin n → Bool) → Bool) (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (y y' : Fin n → Bool) (hnc : g y ≠ g y') (C : Circuit) (hC : FanInTwo C)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) :
    ∃ idx, svGet (reduceGates n C.gates (initMap n i b)).1 C.output = SVal.w idx := by
  have hinv := red_inv i b C hC
  cases hsv : svGet (reduceGates n C.gates (initMap n i b)).1 C.output with
  | w idx => exact ⟨idx, rfl⟩
  | c bv =>
    exfalso
    have e : ∀ z : Fin n → Bool, g z = bv := by
      intro z
      have h0 := (hinv z).2.2 C.output
      rw [hsv, SVal.eval] at h0
      rw [← h_eq z, ← hev (insertBit i b z)]
      exact h0
    exact hnc ((e y).trans (e y').symm)

theorem finish2 {n : Nat} (i : Fin (n + 1)) (b : Bool) (f : (Fin (n + 1) → Bool) → Bool)
    (g : (Fin n → Bool) → Bool) (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (y y' : Fin n → Bool) (hnc : g y ≠ g y') (m : Nat) (hs : ∀ t : Nat, HasCircuitSize n g t → m ≤ t)
    (C : Circuit) (hC : FanInTwo C)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (hcount : (reduceGates n C.gates (initMap n i b)).2.length + 2 ≤ C.gates.length) :
    m + 2 ≤ C.gates.length := by
  have hinv := red_inv i b C hC
  obtain ⟨idx, hidx⟩ := out_wire i b f g h_eq y y' hnc C hC hev
  let C' : Circuit := ⟨(reduceGates n C.gates (initMap n i b)).2, idx⟩
  have hC' : FanInTwo C' := (hinv y).2.1
  have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
    intro x
    change SVal.eval (foldWires (reduceGates n C.gates (initMap n i b)).2 (List.ofFn x)) (SVal.w idx) = g x
    rw [← hidx, ← (hinv x).2.2 C.output, ← h_eq x]
    exact hev (insertBit i b x)
  have hm : m ≤ (reduceGates n C.gates (initMap n i b)).2.length :=
    hs _ ⟨C', hC', Nat.le_refl _, hev'⟩
  omega

theorem init_agree {n : Nat} (i : Fin (n + 1)) (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j) (S : Nat → Prop) (hS : S i.val) :
    ∀ k, ¬ S k → (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
  intro k hk
  by_cases hkn : k < n + 1
  · rw [getD_ofFn x0 false k hkn, getD_ofFn x1 false k hkn]
    apply h_diff
    intro he
    apply hk
    have : k = i.val := congrArg Fin.val he
    rw [this]; exact hS
  · rw [getD_ofFn_ge x0 false k (by omega), getD_ofFn_ge x1 false k (by omega)]

theorem svGet_init {n : Nat} (i : Fin (n + 1)) (b : Bool) : svGet (initMap n i b) i.val = SVal.c b := by
  unfold svGet initMap
  rw [getD_ofFn _ (SVal.c false) i.val i.isLt]
  simp

theorem drop2 {n : Nat} (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool)
    (g0 g1 : (Fin n → Bool) → Bool)
    (h0 : ∀ x : Fin n → Bool, f (insertBit i false x) = g0 x)
    (h1 : ∀ x : Fin n → Bool, f (insertBit i true x) = g1 x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y0' : Fin n → Bool) (hnc0 : g0 y0 ≠ g0 y0')
    (y1 y1' : Fin n → Bool) (hnc1 : g1 y1 ≠ g1 y1')
    (m : Nat) (hs0 : ∀ t : Nat, HasCircuitSize n g0 t → m ≤ t)
    (hs1 : ∀ t : Nat, HasCircuitSize n g1 t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 2 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  have hszC : C.gates.length ≤ t := hsz
  have fin : ∀ b : Bool, (reduceGates n C.gates (initMap n i b)).2.length + 2 ≤ C.gates.length →
      m + 2 ≤ t := by
    intro b hb
    cases b
    · have := finish2 i false f g0 h0 y0 y0' hnc0 m hs0 C hC hev hb; omega
    · have := finish2 i true f g1 h1 y1 y1' hnc1 m hs1 C hC hev hb; omega
  have ow : ∀ b : Bool, ∃ idx, svGet (reduceGates n C.gates (initMap n i b)).1 C.output = SVal.w idx := by
    intro b
    cases b
    · exact out_wire i false f g0 h0 y0 y0' hnc0 C hC hev
    · exact out_wire i true f g1 h1 y1 y1' hnc1 C hC hev
  have hlen0 : ∀ b, (initMap n i b).length = n + 1 := by intro b; simp [initMap]
  have hessC : ∀ S : Nat → Prop, ¬ S C.output →
      (∀ k, ¬ S k → (foldWires C.gates (List.ofFn x0)).getD k false = (foldWires C.gates (List.ofFn x1)).getD k false) →
      False := by
    intro S hS hag
    apply h_ess
    rw [← hev x0, ← hev x1]
    exact hag C.output hS
  by_cases hex : ∃ j, i.val ∈ effIn (C.gates.getD j dg)
  · have hPlt : ∀ j, i.val ∈ effIn (C.gates.getD j dg) → j < C.gates.length := by
      intro j hj
      by_contra hc
      rw [List.getD_eq_default _ _ (by omega)] at hj
      simp [dg, effIn] at hj
    obtain ⟨j0, hj0⟩ := hex
    have hJ : i.val ∈ effIn (C.gates.getD (Nat.findGreatest (fun j => i.val ∈ effIn (C.gates.getD j dg)) C.gates.length) dg) :=
      Nat.findGreatest_spec (P := fun j => i.val ∈ effIn (C.gates.getD j dg)) (hPlt j0 hj0).le hj0
    generalize hJdef : Nat.findGreatest (fun j => i.val ∈ effIn (C.gates.getD j dg)) C.gates.length = J at hJ
    have hJmax : ∀ j, J < j → j ≤ C.gates.length → i.val ∉ effIn (C.gates.getD j dg) := by
      intro j h1 h2
      rw [← hJdef] at h1
      exact Nat.findGreatest_is_greatest (P := fun j => i.val ∈ effIn (C.gates.getD j dg)) h1 h2
    have hJlt := hPlt J hJ
    have hRi : ∀ b j, j ≤ C.gates.length →
        svGet (RM n (initMap n i b) C.gates j).1 i.val = SVal.c b := by
      intro b j hj
      rw [rm_input _ _ _ _ hj _ (by rw [hlen0]; exact i.isLt)]
      exact svGet_init i b
    have hnJ := step_none_of_const (C.gates.getD J dg) _ (n + (RM n (initMap n i (bOf (C.gates.getD J dg))) C.gates J).2.length)
      i.val _ hJ (hRi (bOf (C.gates.getD J dg)) J hJlt.le)
    obtain ⟨v, hv⟩ := step_const (C.gates.getD J dg) (RM n (initMap n i (bOf (C.gates.getD J dg))) C.gates J).1
      (n + (RM n (initMap n i (bOf (C.gates.getD J dg))) C.gates J).2.length) i.val hJ
      (hRi (bOf (C.gates.getD J dg)) J hJlt.le)
    have hg : ∀ j, J < j → j ≤ C.gates.length →
        svGet (RM n (initMap n i (bOf (C.gates.getD J dg))) C.gates j).1 (n + 1 + J) = SVal.c v := by
      intro j h1 h2
      have := rm_gate n (initMap n i (bOf (C.gates.getD J dg))) C.gates J j h1 h2
      rw [hlen0] at this
      rw [this, hv]
    by_cases hA : ∃ j, j < J ∧ i.val ∈ effIn (C.gates.getD j dg)
    · obtain ⟨j, hj, hPj⟩ := hA
      exact fin _ (count2 n _ C.gates j J hj hJlt
        (step_none_of_const _ _ _ _ _ hPj (hRi _ j (by omega))) hnJ)
    by_cases hB : ∃ j, J < j ∧ j < C.gates.length ∧ (n + 1 + J) ∈ effIn (C.gates.getD j dg)
    · obtain ⟨j, hj1, hj2, hj3⟩ := hB
      exact fin _ (count2 n _ C.gates J j hj1 hj2 hnJ
        (step_none_of_const _ _ _ _ v hj3 (hg j hj1 hj2.le)))
    push_neg at hA hB
    by_cases hoS : C.output = i.val ∨ C.output = n + 1 + J
    · obtain ⟨idx, hidx⟩ := ow (bOf (C.gates.getD J dg))
      rw [← rm_full] at hidx
      rcases hoS with ho | ho
      · rw [ho, hRi _ _ le_rfl] at hidx
        exact SVal.noConfusion hidx
      · rw [ho, hg _ hJlt le_rfl] at hidx
        exact SVal.noConfusion hidx
    · exfalso
      apply hessC (fun k => k = i.val ∨ k = n + 1 + J) hoS
      apply fold_agree C.gates _ _ _ (by simp)
        (init_agree i x0 x1 h_diff _ (Or.inl rfl))
      intro j hj
      simp only [List.length_ofFn]
      by_cases hjJ : j = J
      · left; right; omega
      · right
        intro k hk
        by_cases hki : k = i.val
        · subst hki
          exfalso
          rcases Nat.lt_or_gt_of_ne hjJ with hlt | hgt
          · exact hA j hlt hk
          · exact hJmax j hgt hj.le hk
        · by_cases hkJ : k = n + 1 + J
          · rcases Nat.lt_or_gt_of_ne hjJ with hlt | hgt
            · right; omega
            · exact absurd (hkJ ▸ hk) (hB j hgt hj)
          · left; intro h; rcases h with h | h <;> contradiction
  · push_neg at hex
    by_cases ho : C.output = i.val
    · obtain ⟨idx, hidx⟩ := ow false
      rw [← rm_full, ho, rm_input _ _ _ _ le_rfl _ (by rw [hlen0]; exact i.isLt), svGet_init] at hidx
      exact SVal.noConfusion hidx
    · exfalso
      apply hessC (fun k => k = i.val) ho
      apply fold_agree C.gates (fun k => k = i.val) _ _ (by simp) (init_agree i x0 x1 h_diff (fun k => k = i.val) rfl)
      intro j _
      right
      intro k hk
      left
      intro hki
      subst hki
      exact hex j hk


theorem leaf1 {n : Nat} (g : (Fin n → Bool) → Bool) (r : Fin n → Bool) (hT : g r = true)
    (hp : ∀ o : Fin n, ∃ x : Fin n → Bool, g x ≠ x o) :
    ∀ t : Nat, HasCircuitSize n g t → 1 ≤ t := by
  rintro t ⟨C, _, hsz, hev⟩
  by_contra h
  have h0 : C.gates = [] := by
    have : C.gates.length ≤ t := hsz
    exact List.eq_nil_of_length_eq_zero (by omega)
  have he : ∀ x : Fin n → Bool, g x = (List.ofFn x).getD C.output false := by
    intro x
    rw [← hev x]
    simp [Circuit.eval, Circuit.wires, h0]
  by_cases ho : C.output < n
  · obtain ⟨x, hx⟩ := hp ⟨C.output, ho⟩
    apply hx
    rw [he x, getD_ofFn x false C.output ho]
  · have := he r
    rw [getD_ofFn_ge r false C.output (by omega)] at this
    rw [hT] at this
    exact Bool.noConfusion this



def fn0 (x : Fin 1 → Bool) : Bool := (1 : ℕ).testBit (tableIndex x)

theorem low0 : ∀ t : ℕ, HasCircuitSize 1 fn0 t → 1 ≤ t :=
  leaf1 fn0 (rowVec 1 0) (by decide) (by decide)

def fn1 (x : Fin 2 → Bool) : Bool := (1 : ℕ).testBit (tableIndex x)

theorem low1 : ∀ t : ℕ, HasCircuitSize 2 fn1 t → 2 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn0
    (by decide)
    (rowVec 2 0) (rowVec 2 1) (by decide) (by decide)
    (rowVec 1 0) (rowVec 1 1) (by decide)
    1 low0

def fn2 (x : Fin 3 → Bool) : Bool := (87 : ℕ).testBit (tableIndex x)

theorem low2 : ∀ t : ℕ, HasCircuitSize 3 fn2 t → 3 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn2 fn1
    (by decide)
    (rowVec 3 2) (rowVec 3 3) (by decide) (by decide)
    (rowVec 2 0) (rowVec 2 1) (by decide)
    2 low1

def fn3 (x : Fin 3 → Bool) : Bool := (19 : ℕ).testBit (tableIndex x)

theorem low3 : ∀ t : ℕ, HasCircuitSize 3 fn3 t → 3 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn3 fn1
    (by decide)
    (rowVec 3 4) (rowVec 3 5) (by decide) (by decide)
    (rowVec 2 0) (rowVec 2 1) (by decide)
    2 low1

def fn4 (x : Fin 4 → Bool) : Bool := (5407 : ℕ).testBit (tableIndex x)

theorem low4 : ∀ t : ℕ, HasCircuitSize 4 fn4 t → 5 ≤ t :=
  drop2 ⟨1, by decide⟩ fn4 fn2 fn3
    (by decide) (by decide)
    (rowVec 4 4) (rowVec 4 6) (by decide) (by decide)
    (rowVec 3 0) (rowVec 3 3) (by decide)
    (rowVec 3 0) (rowVec 3 2) (by decide)
    3 low2 low3

def fn5 (x : Fin 5 → Bool) : Bool := (357897727 : ℕ).testBit (tableIndex x)

theorem low5 : ∀ t : ℕ, HasCircuitSize 5 fn5 t → 6 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn5 fn4
    (by decide)
    (rowVec 5 12) (rowVec 5 14) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    5 low4

def fn6 (x : Fin 4 → Bool) : Bool := (5431 : ℕ).testBit (tableIndex x)

theorem low6 : ∀ t : ℕ, HasCircuitSize 4 fn6 t → 5 ≤ t :=
  drop2 ⟨2, by decide⟩ fn6 fn2 fn3
    (by decide) (by decide)
    (rowVec 4 2) (rowVec 4 6) (by decide) (by decide)
    (rowVec 3 0) (rowVec 3 3) (by decide)
    (rowVec 3 0) (rowVec 3 2) (by decide)
    3 low2 low3

def fn7 (x : Fin 5 → Bool) : Bool := (353703223 : ℕ).testBit (tableIndex x)

theorem low7 : ∀ t : ℕ, HasCircuitSize 5 fn7 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn7 fn6
    (by decide)
    (rowVec 5 1) (rowVec 5 9) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 low6

def fn8 (x : Fin 6 → Bool) : Bool := (1248927926772383615 : ℕ).testBit (tableIndex x)

theorem low8 : ∀ t : ℕ, HasCircuitSize 6 fn8 t → 8 ≤ t :=
  drop2 ⟨2, by decide⟩ fn8 fn5 fn7
    (by decide) (by decide)
    (rowVec 6 3) (rowVec 6 7) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 9) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 low5 low7

def fn9 (x : Fin 7 → Bool) : Bool := (9591946297811353805528974996960927743 : ℕ).testBit (tableIndex x)

theorem low9 : ∀ t : ℕ, HasCircuitSize 7 fn9 t → 9 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn9 fn8
    (by decide)
    (rowVec 7 33) (rowVec 7 35) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 7) (by decide)
    8 low8

def wit : Circuit := Circuit.mk [Gate.mk GateOp.and [0, 6], Gate.mk GateOp.or [5, 7], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.and [2, 4], Gate.mk GateOp.or [0, 10], Gate.mk GateOp.and [2, 3], Gate.mk GateOp.or [9, 12], Gate.mk GateOp.and [11, 13], Gate.mk GateOp.not [14]] 15

theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946297811353805528974996960927743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946297811353805528974996960927743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t := low9

end PEqualNP.Outside.V_meta_94758__k9


theorem PEqualNP.Outside.V_meta_94758__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946297811353805528974996960927743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946297811353805528974996960927743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_94758__k9.upper, PEqualNP.Outside.V_meta_94758__k9.lower⟩
