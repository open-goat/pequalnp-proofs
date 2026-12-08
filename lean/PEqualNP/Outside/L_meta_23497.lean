import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_23497_aux

open PEqualNP.CircuitLowerBounds

def T4 : Nat := 0xce
def FULL4 : Nat := 0x3ff
def NT4 : Nat := 0x331

def INP4fwd : List Nat := [0x00f, 0x072, 0x1a4, 0x348]
def INP4rev : List Nat := [0x348, 0x1a4, 0x072, 0x00f]

def pair10 : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

def vec6 (i j : Fin 6) : List Bool :=
  List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)

def vec6p (p : Fin 10) : List Bool :=
  let ab := pair10.getD p.val (0, 0)
  List.ofFn fun k : Fin 6 => decide (k.val = ab.1 ∨ k.val = ab.2)

inductive SG where
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def st {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

def swap13 (m : Nat) : Nat :=
  (m &&& 0x0c5) |||
  (((m >>> 1) &&& 1) <<< 3) ||| (((m >>> 3) &&& 1) <<< 1) |||
  (((m >>> 4) &&& 1) <<< 9) ||| (((m >>> 9) &&& 1) <<< 4) |||
  (((m >>> 5) &&& 1) <<< 8) ||| (((m >>> 8) &&& 1) <<< 5)

def pop9 (n : Nat) : Nat :=
  st ((n &&& 0x155) + ((n >>> 1) &&& 0x155)) fun a =>
  st ((a &&& 0x133) + ((a >>> 2) &&& 0x133)) fun b =>
  ((b &&& 0x00f) + ((b >>> 4) &&& 0x00f)) + (b >>> 8)

def clearBit (m k : Nat) : Nat :=
  m &&& (0x3ff ^^^ (1 <<< k))

def containsVal : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, v => match Nat.beq x v with | true => true | false => containsVal xs v

def checkPairWithT (t va : Nat) : List Nat → Bool
  | [] => false
  | vb :: xs =>
    match Nat.beq (va &&& vb) t with
    | true => true
    | false =>
      match Nat.beq (va ||| vb) t with
      | true => true
      | false => checkPairWithT t va xs

def checkAnyPairT (t : Nat) : List Nat → Bool
  | [] => false
  | va :: xs =>
    match Nat.beq (va ^^^ FULL4) t with
    | true => true
    | false =>
      match checkPairWithT t va xs with
      | true => true
      | false => checkAnyPairT t xs

def findNeeded1 (need : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | v :: xs, k =>
    match Nat.beq (need &&& (1 <<< k)) 0 with
    | true => findNeeded1 need xs (k - 1)
    | false => v

def findNeeded2T (t need : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | v :: xs, k, found =>
    match Nat.beq (need &&& (1 <<< k)) 0 with
    | true => findNeeded2T t need xs (k - 1) found
    | false =>
      match Nat.beq found 1024 with
      | true => findNeeded2T t need xs (k - 1) v
      | false =>
        match Nat.beq (found &&& v) t with
        | true => true
        | false => Nat.beq (found ||| v) t

def canReach1T (t nw : Nat) (ws : List Nat) (need : Nat) : Bool :=
  st (pop9 need) fun nc =>
  match Nat.beq nc 2 with
  | true => findNeeded2T t need ws (nw - 1) 1024
  | false =>
    match Nat.beq nc 1 with
    | true =>
      st (findNeeded1 need ws (nw - 1)) fun va =>
      match Nat.beq (va ^^^ FULL4) t with
      | true => true
      | false => checkPairWithT t va ws
    | false =>
      match Nat.beq nc 0 with
      | true => checkAnyPairT t ws
      | false => false

def inBand (lo hiComp val : Nat) : Bool :=
  st val fun v =>
  match Nat.beq (v &&& lo) lo with
  | true => Nat.beq (v &&& hiComp) 0
  | false => false

def checkPairWithBand (lo hiComp va : Nat) : List Nat → Bool
  | [] => false
  | vb :: xs =>
    match inBand lo hiComp (va &&& vb) with
    | true => true
    | false =>
      match inBand lo hiComp (va ||| vb) with
      | true => true
      | false => checkPairWithBand lo hiComp va xs

def checkAnyPairBand (lo hiComp : Nat) : List Nat → Bool
  | [] => false
  | va :: xs =>
    match inBand lo hiComp (va ^^^ FULL4) with
    | true => true
    | false =>
      match checkPairWithBand lo hiComp va xs with
      | true => true
      | false => checkAnyPairBand lo hiComp xs

def findNeeded2Band (lo hiComp need : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | v :: xs, k, found =>
    match Nat.beq (need &&& (1 <<< k)) 0 with
    | true => findNeeded2Band lo hiComp need xs (k - 1) found
    | false =>
      match Nat.beq found 1024 with
      | true => findNeeded2Band lo hiComp need xs (k - 1) v
      | false =>
        match inBand lo hiComp (found &&& v) with
        | true => true
        | false => inBand lo hiComp (found ||| v)

def canReach1Band (lo hiComp nw : Nat) (ws : List Nat) (need : Nat) : Bool :=
  st (pop9 need) fun nc =>
  match Nat.beq nc 2 with
  | true => findNeeded2Band lo hiComp need ws (nw - 1) 1024
  | false =>
    match Nat.beq nc 1 with
    | true =>
      st (findNeeded1 need ws (nw - 1)) fun va =>
      match inBand lo hiComp (va ^^^ FULL4) with
      | true => true
      | false => checkPairWithBand lo hiComp va ws
    | false =>
      match Nat.beq nc 0 with
      | true => checkAnyPairBand lo hiComp ws
      | false => false

def checkRem2WithK (nw : Nat) (ws : List Nat) (need : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | wk :: rest, k =>
    let hitOr :=
      match Nat.beq (wk &&& NT4) 0 with
      | true => canReach1Band (T4 ^^^ wk) NT4 nw ws (clearBit need k)
      | false => false
    match hitOr with
    | true => true
    | false =>
      let hitAnd :=
        match Nat.beq (wk &&& T4) T4 with
        | true => canReach1Band T4 (wk ^^^ T4) nw ws (clearBit need k)
        | false => false
      match hitAnd with
      | true => true
      | false => checkRem2WithK nw ws need rest (k - 1)

def canReach2 (nw : Nat) (ws : List Nat) (need : Nat) : Bool :=
  match canReach1T NT4 nw ws need with
  | true => true
  | false => checkRem2WithK nw ws need ws (nw - 1)

def tryVal (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (nw : Nat) (ws : List Nat) (nn prevVal : Nat) (symB rp : Bool) (val : Nat) : Bool :=
  st val fun v =>
  match Nat.beq v 0 with
  | true => false
  | false =>
    match Nat.beq v FULL4 with
    | true => false
    | false =>
      match rp with
      | false =>
        match Nat.blt v prevVal with
        | true => false
        | false =>
          match containsVal ws v with
          | true => false
          | false =>
            match symB with
            | true => cont (nw + 1) (v :: ws) nn v true
            | false =>
              st (swap13 v) fun sv =>
              match Nat.blt sv v with
              | true => false
              | false =>
                cont (nw + 1) (v :: ws) nn v (match Nat.beq sv v with | true => false | false => true)
      | true =>
        match containsVal ws v with
        | true => false
        | false =>
          match symB with
          | true => cont (nw + 1) (v :: ws) nn v true
          | false =>
            st (swap13 v) fun sv =>
            match Nat.blt sv v with
            | true => false
            | false =>
              cont (nw + 1) (v :: ws) nn v (match Nat.beq sv v with | true => false | false => true)

def tryPairsJ (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (rem nw : Nat) (ws : List Nat) (prevVal : Nat) (symB : Bool)
    (vi ni : Nat) (iPrev : Bool) : List Nat → Nat → Bool
  | [], _ => false
  | vj :: rest, j =>
    st (clearBit ni j ||| (1 <<< nw)) fun nn =>
    match Nat.ble (pop9 nn) rem with
    | false => tryPairsJ cont rem nw ws prevVal symB vi ni iPrev rest (j - 1)
    | true =>
      match tryVal cont nw ws nn prevVal symB iPrev (vi &&& vj) with
      | true => true
      | false =>
        match tryVal cont nw ws nn prevVal symB iPrev (vi ||| vj) with
        | true => true
        | false => tryPairsJ cont rem nw ws prevVal symB vi ni iPrev rest (j - 1)

def tryPairsI (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (rem nw : Nat) (ws : List Nat) (need prevVal : Nat) (symB : Bool) : List Nat → Nat → Bool
  | [], _ => false
  | vi :: rest, i =>
    st (clearBit need i) fun ni =>
    match tryPairsJ cont rem nw ws prevVal symB vi ni (Nat.beq (i + 1) nw) rest (i - 1) with
    | true => true
    | false => tryPairsI cont rem nw ws need prevVal symB rest (i - 1)

def tryNots (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (rem nw : Nat) (ws : List Nat) (need prevVal : Nat) (symB : Bool) : List Nat → Nat → Bool
  | [], _ => false
  | vi :: rest, i =>
    st (clearBit need i ||| (1 <<< nw)) fun nn =>
    match Nat.ble (pop9 nn) rem with
    | false => tryNots cont rem nw ws need prevVal symB rest (i - 1)
    | true =>
      match tryVal cont nw ws nn prevVal symB (Nat.beq (i + 1) nw) (vi ^^^ FULL4) with
      | true => true
      | false => tryNots cont rem nw ws need prevVal symB rest (i - 1)

def dfsStep (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (rem nw : Nat) (ws : List Nat) (need prevVal : Nat) (symB : Bool) : Bool :=
  st (pop9 need) fun nc =>
  match Nat.ble nc (rem + 1) with
  | false => false
  | true =>
    let hitN :=
      match Nat.ble nc rem with
      | true => tryNots cont rem nw ws need prevVal symB ws (nw - 1)
      | false => false
    match hitN with
    | true => true
    | false => tryPairsI cont rem nw ws need prevVal symB ws (nw - 1)

def dfs : Nat → Nat → List Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _, _ => false
  | 1, nw, ws, need, _, _ => canReach1T T4 nw ws need
  | 2, nw, ws, need, _, _ => canReach2 nw ws need
  | r + 3, nw, ws, need, prevVal, symB =>
    dfsStep (dfs (r + 2)) (r + 3) nw ws need prevVal symB

def evalGateVal (ws : List Nat) : SG → Nat
  | .not a => (ws.getD a 0) ^^^ FULL4
  | .and a b => (ws.getD a 0) &&& (ws.getD b 0)
  | .or a b => (ws.getD a 0) ||| (ws.getD b 0)

def evalSG (gs : List SG) : List Nat :=
  gs.foldl (fun ws g => ws ++ [evalGateVal ws g]) INP4fwd

def evalSVal (ws : List Nat) : SVal → Nat
  | .c false => 0
  | .c true => FULL4
  | .w i => ws.getD i 0

def isConstSV : SVal → Bool
  | .c _ => true
  | .w _ => false

def foldGate (env : List SVal) (gs : List SG) (g : Gate) : List SVal × List SG :=
  match g.op with
  | .not =>
    match g.inputs with
    | [] => (env ++ [.c true], gs)
    | i :: _ =>
      match env.getD i (.c false) with
      | .c b => (env ++ [.c (!b)], gs)
      | .w u => (env ++ [.w (4 + gs.length)], gs ++ [.not u])
  | .and =>
    match g.inputs with
    | [] => (env ++ [.c true], gs)
    | [i] => (env ++ [env.getD i (.c false)], gs)
    | i :: j :: _ =>
      match env.getD i (.c false) with
      | .c false => (env ++ [.c false], gs)
      | .c true => (env ++ [env.getD j (.c false)], gs)
      | .w u =>
        match env.getD j (.c false) with
        | .c false => (env ++ [.c false], gs)
        | .c true => (env ++ [.w u], gs)
        | .w v =>
          if u == v then (env ++ [.w u], gs)
          else if u < v then (env ++ [.w (4 + gs.length)], gs ++ [.and u v])
          else (env ++ [.w (4 + gs.length)], gs ++ [.and v u])
  | .or =>
    match g.inputs with
    | [] => (env ++ [.c false], gs)
    | [i] => (env ++ [env.getD i (.c false)], gs)
    | i :: j :: _ =>
      match env.getD i (.c false) with
      | .c true => (env ++ [.c true], gs)
      | .c false => (env ++ [env.getD j (.c false)], gs)
      | .w u =>
        match env.getD j (.c false) with
        | .c true => (env ++ [.c true], gs)
        | .c false => (env ++ [.w u], gs)
        | .w v =>
          if u == v then (env ++ [.w u], gs)
          else if u < v then (env ++ [.w (4 + gs.length)], gs ++ [.or u v])
          else (env ++ [.w (4 + gs.length)], gs ++ [.or v u])
  | _ => (env ++ [.c false], gs)

def foldGates (env0 : List SVal) (gs0 : List SG) (gates : List Gate) : List SVal × List SG :=
  gates.foldl (fun acc g => foldGate acc.1 acc.2 g) (env0, gs0)

def envInit6 : List SVal := [.w 0, .w 1, .w 2, .w 3, .c false, .c false]

def gateWF (nw : Nat) : SG → Prop
  | .not a => a < nw
  | .and a b => a < b ∧ b < nw
  | .or a b => a < b ∧ b < nw

def WF (gs : List SG) : Prop :=
  ∀ k < gs.length, gateWF (4 + k) (gs.getD k (.not 0))

def readsSG (i : Nat) : SG → Prop
  | .not a => a = i
  | .and a b => a = i ∨ b = i
  | .or a b => a = i ∨ b = i

def Computes (gs : List SG) : Prop :=
  WF gs ∧ ∃ k < 4 + gs.length, (evalSG gs).getD k 0 = T4

def lexCode (gs : List SG) : Nat :=
  ((evalSG gs).drop 4).foldl (fun acc v => acc * 1024 + v) 0

def sgToGate : SG → Gate
  | .not a => { op := .not, inputs := [a] }
  | .and a b => { op := .and, inputs := [a, b] }
  | .or a b => { op := .or, inputs := [a, b] }

def mapIdx13 (i : Nat) : Nat :=
  if i == 1 then 3 else if i == 3 then 1 else i

def swapSG13 : SG → SG
  | .not a => .not (mapIdx13 a)
  | .and a b =>
    let a' := mapIdx13 a
    let b' := mapIdx13 b
    if a' < b' then .and a' b' else .and b' a'
  | .or a b =>
    let a' := mapIdx13 a
    let b' := mapIdx13 b
    if a' < b' then .or a' b' else .or b' a'

def swapIdxPair (u v i : Nat) : Nat :=
  if i == u then v else if i == v then u else i

def swapSGPair (u v : Nat) : SG → SG
  | .not a => .not (swapIdxPair u v a)
  | .and a b =>
    let a' := swapIdxPair u v a
    let b' := swapIdxPair u v b
    if a' < b' then .and a' b' else .and b' a'
  | .or a b =>
    let a' := swapIdxPair u v a
    let b' := swapIdxPair u v b
    if a' < b' then .or a' b' else .or b' a'

def swapAdj (gs : List SG) (k : Nat) : List SG :=
  let g1 := gs.getD (k - 1) (.not 0)
  let g2 := gs.getD k (.not 0)
  gs.take (k - 1) ++ [g2, g1] ++ (gs.drop (k + 1)).map (swapSGPair (4 + k - 1) (4 + k))

def needStep (nw : Nat) (need : Nat) : SG → Nat
  | .not a => clearBit need a ||| (1 <<< nw)
  | .and a b => clearBit (clearBit need b) a ||| (1 <<< nw)
  | .or a b => clearBit (clearBit need b) a ||| (1 <<< nw)

def envValid (nw : Nat) (env : List SVal) : Prop :=
  ∀ i, match env.getD i (.c false) with | .c _ => True | .w u => u < nw

def readsGateRaw (idx : Nat) (g : Gate) : Prop :=
  match g.op with
  | .not => match g.inputs with | a :: _ => a = idx | [] => False
  | .and => idx ∈ g.inputs.take 2
  | .or => idx ∈ g.inputs.take 2
  | _ => False

lemma st_eq {α : Type} (n : Nat) (f : Nat → α) : st n f = f n := by
  cases n <;> rfl

lemma getD_append_singleton {α : Type} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  by_cases hi : i < l.length
  · simp only [hi, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
  · simp only [hi, ↓reduceIte]
    by_cases heq : i = l.length
    · subst heq
      simp only [↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
      simp
    · simp only [heq, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by simp; omega)]

lemma foldGates_cons (env : List SVal) (gs : List SG) (g : Gate) (rest : List Gate) :
    foldGates env gs (g :: rest) = foldGates (foldGate env gs g).1 (foldGate env gs g).2 rest := by
  simp [foldGates]

lemma nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

lemma ne_of_nat_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := fun heq => by
  subst heq; rw [Nat.beq_refl] at h; cases h

lemma target_match_10 : ∀ p : Fin 10,
    let ab := pair10.getD p.val (0, 0)
    (16910 : Nat).testBit (6 * min ab.1 ab.2 + max ab.1 ab.2) = T4.testBit p.val := by
  decide +kernel

lemma inp_match_10 : ∀ (p : Fin 10) (k : Fin 6),
    (vec6p p).getD k.val false = (evalSVal INP4fwd (envInit6.getD k.val (.c false))).testBit p.val := by
  decide +kernel

lemma clearBit_lt512 (m k : Nat) (hm : m < 512) : clearBit m k < 512 := by
  unfold clearBit
  rw [Nat.and_comm]
  exact Nat.and_lt_two_pow _ (show m < 2 ^ 9 by omega)

lemma clearBit_testBit (m : Fin 512) (k j : Fin 9) :
    (clearBit m.val k.val).testBit j.val = (if j.val = k.val then false else m.val.testBit j.val) := by
  have hmask : ∀ (a b : Fin 9), (0x3ff ^^^ (1 <<< a.val)).testBit b.val = decide (b.val ≠ a.val) := by
    decide +kernel
  rw [clearBit, Nat.testBit_land, hmask k j]
  by_cases h : j.val = k.val
  · simp [h]
  · simp [h]

lemma pop9_sum : ∀ n : Fin 512,
    pop9 n.val =
      (if n.val.testBit 0 then 1 else 0) + (if n.val.testBit 1 then 1 else 0) +
      (if n.val.testBit 2 then 1 else 0) + (if n.val.testBit 3 then 1 else 0) +
      (if n.val.testBit 4 then 1 else 0) + (if n.val.testBit 5 then 1 else 0) +
      (if n.val.testBit 6 then 1 else 0) + (if n.val.testBit 7 then 1 else 0) +
      (if n.val.testBit 8 then 1 else 0) := by
  decide +kernel

lemma sum9_ite (a v : Nat) (ha : a < 9) :
    (if 0 = a then v else 0) + (if 1 = a then v else 0) + (if 2 = a then v else 0) +
    (if 3 = a then v else 0) + (if 4 = a then v else 0) + (if 5 = a then v else 0) +
    (if 6 = a then v else 0) + (if 7 = a then v else 0) + (if 8 = a then v else 0) = v := by
  interval_cases a <;> simp

lemma clearBit_pop9_ge (m : Fin 512) (k : Fin 9) :
    pop9 m.val ≤ pop9 (clearBit m.val k.val) + 1 := by
  have h1 := pop9_sum m
  have h2 := pop9_sum ⟨clearBit m.val k.val, clearBit_lt512 m.val k.val m.isLt⟩
  dsimp only [] at h1 h2
  have hbit : ∀ j, (hj : j < 9) → (clearBit m.val k.val).testBit j =
      if j = k.val then false else m.val.testBit j := fun j hj => clearBit_testBit m k ⟨j, hj⟩
  rw [hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
    hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega), hbit 7 (by omega),
    hbit 8 (by omega)] at h2
  have hle : ∀ j, (if m.val.testBit j = true then 1 else 0) ≤
      (if (if j = k.val then false else m.val.testBit j) = true then 1 else 0) +
      (if j = k.val then 1 else 0) := fun j => by
    by_cases hjk : j = k.val <;> cases m.val.testBit j <;> simp [hjk]
  have hs := sum9_ite k.val 1 k.isLt
  have h0 := hle 0; have h1' := hle 1; have h2' := hle 2; have h3 := hle 3
  have h4 := hle 4; have h5 := hle 5; have h6 := hle 6; have h7 := hle 7; have h8 := hle 8
  omega

lemma or_bit_pop9 (m : Fin 512) (k : Fin 9)
    (hz : m.val.testBit k.val = false) : pop9 (m.val ||| (1 <<< k.val)) = pop9 m.val + 1 := by
  have hlt : m.val ||| (1 <<< k.val) < 512 :=
    Nat.or_lt_two_pow (show m.val < 2 ^ 9 by omega)
      (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) k.isLt)
  have h1 := pop9_sum m
  have h2 := pop9_sum ⟨m.val ||| (1 <<< k.val), hlt⟩
  dsimp only [] at h1 h2
  have hsh : ∀ j, (1 <<< k.val).testBit j = decide (j = k.val) := by
    intro j; rw [Nat.testBit_shiftLeft]
    by_cases hjk : j = k.val
    · simp [hjk]
    · simp only [hjk, decide_false]
      by_cases hge : k.val ≤ j
      · simp only [hge, decide_true, Bool.true_and]
        cases hb : (1 : Nat).testBit (j - k.val)
        · rfl
        · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hb; omega
      · simp [hge]
  have hbit : ∀ j, (if (m.val ||| (1 <<< k.val)).testBit j = true then 1 else 0) =
      (if m.val.testBit j = true then 1 else 0) + (if j = k.val then 1 else 0) := fun j => by
    rw [Nat.testBit_lor, hsh j]
    by_cases hjk : j = k.val
    · subst hjk; simp [hz]
    · simp [hjk]
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6, hbit 7, hbit 8] at h2
  have hs := sum9_ite k.val 1 k.isLt
  omega

lemma swap13_lt1024 (x : Fin 1024) : swap13 x.val < 1024 := by
  have hb : ∀ (a s : Nat), s < 10 → ((a &&& 1) <<< s) < 2 ^ 10 := fun a s hs => by
    have h1 : (a &&& 1) < 2 := Nat.and_lt_two_pow a (by decide : 1 < 2 ^ 1)
    rw [Nat.shiftLeft_eq]
    have h2 : 2 ^ s ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (a &&& 1) * 2 ^ s ≤ 1 * 2 ^ 9 := Nat.mul_le_mul (by omega) h2
    omega
  have hc : x.val &&& 0x0c5 < 2 ^ 10 := Nat.and_lt_two_pow _ (by decide : 0x0c5 < 2 ^ 10)
  unfold swap13
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow hc (hb _ 3 (by omega))) (hb _ 1 (by omega)))
    (hb _ 9 (by omega))) (hb _ 4 (by omega))) (hb _ 8 (by omega))) (hb _ 5 (by omega))

lemma swap13_T4 : swap13 T4 = T4 := by decide

lemma xor_full4_lt (x : Nat) (hx : x < 1024) : x ^^^ FULL4 < 1024 :=
  Nat.xor_lt_two_pow (show x < 2 ^ 10 by omega) (by decide : FULL4 < 2 ^ 10)

lemma and_lt1024 (x y : Nat) (hx : x < 1024) : x &&& y < 1024 := by
  rw [Nat.and_comm]
  exact Nat.and_lt_two_pow _ (show x < 2 ^ 10 by omega)

lemma or_lt1024 (x y : Nat) (hx : x < 1024) (hy : y < 1024) : x ||| y < 1024 :=
  Nat.or_lt_two_pow (show x < 2 ^ 10 by omega) (show y < 2 ^ 10 by omega)

lemma eq_of_bits10 (x y : Nat) (hx : x < 1024) (hy : y < 1024)
    (h : ∀ p : Fin 10, x.testBit p.val = y.testBit p.val) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 10
  · exact h ⟨k, hk⟩
  · have hx' : x < 2 ^ k := lt_of_lt_of_le (show x < 2 ^ 10 by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    have hy' : y < 2 ^ k := lt_of_lt_of_le (show y < 2 ^ 10 by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hx', Nat.testBit_lt_two_pow hy']

lemma swap13_testBit (m : Nat) (k : Fin 10) :
    (swap13 m).testBit k.val = m.testBit ([0, 3, 2, 1, 9, 8, 6, 7, 5, 4].getD k.val 0) := by
  have hc0 : (0x0c5 : Nat).testBit 0 = true := by decide
  have hc1 : (0x0c5 : Nat).testBit 1 = false := by decide
  have hc2 : (0x0c5 : Nat).testBit 2 = true := by decide
  have hc3 : (0x0c5 : Nat).testBit 3 = false := by decide
  have hc4 : (0x0c5 : Nat).testBit 4 = false := by decide
  have hc5 : (0x0c5 : Nat).testBit 5 = false := by decide
  have hc6 : (0x0c5 : Nat).testBit 6 = true := by decide
  have hc7 : (0x0c5 : Nat).testBit 7 = true := by decide
  have hc8 : (0x0c5 : Nat).testBit 8 = false := by decide
  have hc9 : (0x0c5 : Nat).testBit 9 = false := by decide
  fin_cases k <;>
    simp [-Nat.and_one_is_mod, swap13, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      (by decide : (1 : Nat).testBit 1 = false), (by decide : (1 : Nat).testBit 2 = false),
      (by decide : (1 : Nat).testBit 3 = false), (by decide : (1 : Nat).testBit 4 = false),
      (by decide : (1 : Nat).testBit 5 = false), (by decide : (1 : Nat).testBit 6 = false),
      (by decide : (1 : Nat).testBit 7 = false), (by decide : (1 : Nat).testBit 8 = false),
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]

lemma full4_testBit (p : Fin 10) : FULL4.testBit p.val = true := by
  fin_cases p <;> decide

lemma swap13_not (x : Fin 1024) : swap13 (x.val ^^^ FULL4) = swap13 x.val ^^^ FULL4 := by
  apply eq_of_bits10 _ _ (swap13_lt1024 ⟨x.val ^^^ FULL4, xor_full4_lt _ x.isLt⟩)
    (xor_full4_lt _ (swap13_lt1024 x))
  intro k
  have hidx : [0, 3, 2, 1, 9, 8, 6, 7, 5, 4].getD k.val 0 < 10 := by fin_cases k <;> decide
  rw [swap13_testBit, Nat.testBit_xor, Nat.testBit_xor, swap13_testBit,
    full4_testBit ⟨_, hidx⟩, full4_testBit k]

lemma swap13_and : ∀ (x y : Fin 1024), swap13 (x.val &&& y.val) = swap13 x.val &&& swap13 y.val := by
  intro x y
  apply eq_of_bits10 _ _ (swap13_lt1024 ⟨x.val &&& y.val, and_lt1024 _ _ x.isLt⟩) (and_lt1024 _ _ (swap13_lt1024 x))
  intro k
  rw [swap13_testBit, Nat.testBit_land, Nat.testBit_land, swap13_testBit, swap13_testBit]

lemma swap13_or : ∀ (x y : Fin 1024), swap13 (x.val ||| y.val) = swap13 x.val ||| swap13 y.val := by
  intro x y
  apply eq_of_bits10 _ _ (swap13_lt1024 ⟨x.val ||| y.val, or_lt1024 _ _ x.isLt y.isLt⟩) (or_lt1024 _ _ (swap13_lt1024 x) (swap13_lt1024 y))
  intro k
  rw [swap13_testBit, Nat.testBit_lor, Nat.testBit_lor, swap13_testBit, swap13_testBit]

lemma swap13_inp (i : Fin 4) : swap13 (INP4fwd.getD i.val 0) = INP4fwd.getD (mapIdx13 i.val) 0 := by
  fin_cases i <;> decide

lemma evalSG_append_one (gs : List SG) (g : SG) :
    evalSG (gs ++ [g]) = evalSG gs ++ [evalGateVal (evalSG gs) g] := by
  simp [evalSG]

lemma evalSG_len (gs : List SG) : (evalSG gs).length = 4 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [evalSG_append_one, List.length_append, List.length_singleton, ih, List.length_append,
      List.length_singleton]
    omega

lemma evalSG_prefix (gs : List SG) (g : SG) (i : Nat) (hi : i < 4 + gs.length) :
    (evalSG (gs ++ [g])).getD i 0 = (evalSG gs).getD i 0 := by
  rw [evalSG_append_one]
  have hlen : i < (evalSG gs).length := by rw [evalSG_len]; exact hi
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hlen,
    List.getD_eq_getElem _ _ hlen]

lemma evalSG_last (gs : List SG) (g : SG) :
    (evalSG (gs ++ [g])).getD (4 + gs.length) 0 = evalGateVal (evalSG gs) g := by
  rw [evalSG_append_one]
  have hlen : (evalSG gs).length = 4 + gs.length := evalSG_len gs
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton, hlen]; omega),
    List.getElem_append_right (by omega)]
  simp [hlen]

lemma evalSG_lt1024 (gs : List SG) : ∀ i, (evalSG gs).getD i 0 < 1024 := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i
    rcases i with _ | _ | _ | _ | i <;> simp [evalSG, INP4fwd]
  | append_singleton gs g ih =>
    intro i
    by_cases hi : i < 4 + gs.length
    · rw [evalSG_prefix gs g i hi]
      exact ih i
    · by_cases heq : i = 4 + gs.length
      · subst heq
        rw [evalSG_last]
        cases g with
        | not a => exact xor_full4_lt _ (ih a)
        | and a b => exact and_lt1024 _ _ (ih a)
        | or a b => exact or_lt1024 _ _ (ih a) (ih b)
      · have hge : (evalSG (gs ++ [g])).length ≤ i := by
          rw [evalSG_len, List.length_append, List.length_singleton]; omega
        rw [List.getD_eq_default _ _ hge]
        omega

lemma evalSVal_lt1024 (gs : List SG) (sv : SVal) : evalSVal (evalSG gs) sv < 1024 := by
  cases sv with
  | c b => cases b <;> simp [evalSVal, FULL4]
  | w i => exact evalSG_lt1024 gs i

lemma evalSVal_append (gs : List SG) (g : SG) (sv : SVal)
    (hsv : match sv with | .c _ => True | .w u => u < 4 + gs.length) :
    evalSVal (evalSG (gs ++ [g])) sv = evalSVal (evalSG gs) sv := by
  cases sv with
  | c b => cases b <;> rfl
  | w u => exact evalSG_prefix gs g u hsv

lemma evalGateVal_testBit (ws : List Nat) (g : SG) (p : Fin 10) :
    (evalGateVal ws g).testBit p.val =
      match g with
      | .not a => !((ws.getD a 0).testBit p.val)
      | .and a b => (ws.getD a 0).testBit p.val && (ws.getD b 0).testBit p.val
      | .or a b => (ws.getD a 0).testBit p.val || (ws.getD b 0).testBit p.val := by
  cases g with
  | not a => simp [evalGateVal, Nat.testBit_xor, full4_testBit p]
  | and a b => simp [evalGateVal, Nat.testBit_land]
  | or a b => simp [evalGateVal, Nat.testBit_lor]

lemma foldGate_len_env (env : List SVal) (gs : List SG) (g : Gate) :
    (foldGate env gs g).1.length = env.length + 1 := by
  dsimp only [foldGate]
  cases g.op <;> dsimp only []
  · rcases g.inputs with _ | ⟨i, _ | ⟨j, _⟩⟩ <;> dsimp only []
    · simp
    · simp
    · cases env.getD i (.c false) with
      | c b => cases b <;> simp
      | w u =>
        cases env.getD j (.c false) with
        | c b => cases b <;> simp
        | w v => dsimp only []; split_ifs <;> simp
  · rcases g.inputs with _ | ⟨i, _ | ⟨j, _⟩⟩ <;> dsimp only []
    · simp
    · simp
    · cases env.getD i (.c false) with
      | c b => cases b <;> simp
      | w u =>
        cases env.getD j (.c false) with
        | c b => cases b <;> simp
        | w v => dsimp only []; split_ifs <;> simp
  · rcases g.inputs with _ | ⟨i, _⟩ <;> dsimp only []
    · simp
    · cases env.getD i (.c false) <;> simp
  · simp
  · simp

lemma foldGate_env_prefix (env : List SVal) (gs : List SG) (g : Gate) (i : Nat) (hi : i < env.length) :
    (foldGate env gs g).1.getD i (.c false) = env.getD i (.c false) := by
  have helper : ∀ (sv : SVal), (env ++ [sv]).getD i (.c false) = env.getD i (.c false) := by
    intro sv; rw [getD_append_singleton]; simp [hi]
  dsimp only [foldGate]
  cases g.op <;> dsimp only []
  · rcases g.inputs with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> dsimp only []
    · exact helper _
    · exact helper _
    · cases env.getD a (.c false) with
      | c x => cases x <;> exact helper _
      | w u =>
        cases env.getD b (.c false) with
        | c y => cases y <;> exact helper _
        | w v => dsimp only []; split_ifs <;> exact helper _
  · rcases g.inputs with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> dsimp only []
    · exact helper _
    · exact helper _
    · cases env.getD a (.c false) with
      | c x => cases x <;> exact helper _
      | w u =>
        cases env.getD b (.c false) with
        | c y => cases y <;> exact helper _
        | w v => dsimp only []; split_ifs <;> exact helper _
  · rcases g.inputs with _ | ⟨a, _⟩ <;> dsimp only []
    · exact helper _
    · cases env.getD a (.c false) <;> exact helper _
  · exact helper _
  · exact helper _

lemma foldGate_step_inv (env : List SVal) (gs : List SG) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hwf : WF gs) (henv : envValid (4 + gs.length) env) :
    WF (foldGate env gs g).2 ∧ envValid (4 + (foldGate env gs g).2.length) (foldGate env gs g).1 ∧
    ((foldGate env gs g).2 = gs ∨ ∃ sg, (foldGate env gs g).2 = gs ++ [sg]) ∧
    (∀ p : Fin 10, ∀ wsB : List Bool,
      wsB.length = env.length →
      (∀ i, wsB.getD i false = (evalSVal (evalSG gs) (env.getD i (.c false))).testBit p.val) →
      ∀ i, (wsB ++ [g.op.eval (g.inputs.map fun idx => wsB.getD idx false)]).getD i false =
        (evalSVal (evalSG (foldGate env gs g).2) ((foldGate env gs g).1.getD i (.c false))).testBit p.val) := by
  have hkeep : ∀ (sv : SVal) (hsv : match sv with | .c _ => True | .w u => u < 4 + gs.length)
      (hsem : ∀ (p : Fin 10) (wsB : List Bool), wsB.length = env.length →
        (∀ i, wsB.getD i false = (evalSVal (evalSG gs) (env.getD i (.c false))).testBit p.val) →
        g.op.eval (g.inputs.map fun idx => wsB.getD idx false) = (evalSVal (evalSG gs) sv).testBit p.val),
      WF gs ∧ envValid (4 + gs.length) (env ++ [sv]) ∧ (gs = gs ∨ ∃ sg, gs = gs ++ [sg]) ∧
      (∀ p : Fin 10, ∀ wsB : List Bool, wsB.length = env.length →
        (∀ i, wsB.getD i false = (evalSVal (evalSG gs) (env.getD i (.c false))).testBit p.val) →
        ∀ i, (wsB ++ [g.op.eval (g.inputs.map fun idx => wsB.getD idx false)]).getD i false =
          (evalSVal (evalSG gs) ((env ++ [sv]).getD i (.c false))).testBit p.val) := by
    intro sv hsv hsem
    refine ⟨hwf, ?_, Or.inl rfl, ?_⟩
    · intro i
      rw [getD_append_singleton]
      split_ifs
      · exact henv i
      · exact hsv
      · trivial
    · intro p wsB hlen hmatch i
      rw [getD_append_singleton, getD_append_singleton, hlen]
      split_ifs
      · exact hmatch i
      · exact hsem p wsB hlen hmatch
      · simp [evalSVal]
  have hemit : ∀ (sg : SG) (hsg : gateWF (4 + gs.length) sg)
      (hsem : ∀ (p : Fin 10) (wsB : List Bool), wsB.length = env.length →
        (∀ i, wsB.getD i false = (evalSVal (evalSG gs) (env.getD i (.c false))).testBit p.val) →
        g.op.eval (g.inputs.map fun idx => wsB.getD idx false) = (evalGateVal (evalSG gs) sg).testBit p.val),
      WF (gs ++ [sg]) ∧ envValid (4 + (gs ++ [sg]).length) (env ++ [SVal.w (4 + gs.length)]) ∧
      (gs ++ [sg] = gs ∨ ∃ sg', gs ++ [sg] = gs ++ [sg']) ∧
      (∀ p : Fin 10, ∀ wsB : List Bool, wsB.length = env.length →
        (∀ i, wsB.getD i false = (evalSVal (evalSG gs) (env.getD i (.c false))).testBit p.val) →
        ∀ i, (wsB ++ [g.op.eval (g.inputs.map fun idx => wsB.getD idx false)]).getD i false =
          (evalSVal (evalSG (gs ++ [sg])) ((env ++ [SVal.w (4 + gs.length)]).getD i (.c false))).testBit p.val) := by
    intro sg hsg hsem
    refine ⟨?_, ?_, Or.inr ⟨sg, rfl⟩, ?_⟩
    · intro k hk
      rw [List.length_append, List.length_singleton] at hk
      rw [getD_append_singleton]
      split_ifs with hlt heq
      · exact hwf k hlt
      · subst heq; exact hsg
      · omega
    · intro i
      rw [getD_append_singleton]
      split_ifs
      · have h := henv i
        cases h' : env.getD i (.c false) with
        | c _ => trivial
        | w u => rw [h'] at h; simp; omega
      · simp
      · trivial
    · intro p wsB hlen hmatch i
      rw [getD_append_singleton, getD_append_singleton, hlen]
      split_ifs
      · rw [evalSVal_append gs sg _ (henv i)]; exact hmatch i
      · simp only [evalSVal, evalSG_last]; exact hsem p wsB hlen hmatch
      · simp [evalSVal]
  rcases hg with ⟨hop, hlen2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · dsimp only [foldGate]; rw [hop] at hkeep hemit ⊢
    rcases hinp : g.inputs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [hinp] at hkeep hemit; dsimp only []
      apply hkeep (.c true) trivial
      intro p _ _ _; simp [GateOp.eval, evalSVal, full4_testBit p]
    · rw [hinp] at hkeep hemit; dsimp only []
      apply hkeep (env.getD a (.c false)) (henv a)
      intro p wsB _ hmatch
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      exact hmatch a
    · have hrest : rest = [] := by rw [hinp] at hlen2; cases rest <;> simp at hlen2; rfl
      subst hrest
      rw [hinp] at hkeep hemit
      dsimp only []
      have ha := henv a; have hb := henv b
      cases hva : env.getD a (.c false) with
      | c ba =>
        cases ba
        · dsimp only []; apply hkeep (.c false) trivial
          intro p wsB _ hmatch
          simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [hmatch a, hva]; simp [evalSVal]
        · dsimp only []; apply hkeep (env.getD b (.c false)) hb
          intro p wsB _ hmatch
          simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [hmatch a, hmatch b, hva]; simp [evalSVal, full4_testBit p]
      | w u =>
        rw [hva] at ha
        cases hvb : env.getD b (.c false) with
        | c bb =>
          cases bb
          · dsimp only []; apply hkeep (.c false) trivial
            intro p wsB _ hmatch
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
            rw [hmatch b, hvb]; simp [evalSVal]
          · dsimp only []; apply hkeep (.w u) ha
            intro p wsB _ hmatch
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
            rw [hmatch a, hmatch b, hva, hvb]; simp [evalSVal, full4_testBit p]
        | w v =>
          rw [hvb] at hb
          dsimp only []
          by_cases huv : u = v
          · subst huv
            rw [show (u == u) = true from beq_self_eq_true u, ite_cond_eq_true _ _ (eq_true rfl)]
            apply hkeep (.w u) ha
            intro p wsB _ hmatch
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
            rw [hmatch a, hmatch b, hva, hvb]; simp [evalSVal]
          · have hbeq : (u == v) = false := beq_false_of_ne huv
            rw [hbeq, ite_cond_eq_false _ _ (eq_false Bool.false_ne_true)]
            by_cases hlt : u < v
            · simp only [hlt, ↓reduceIte]
              apply hemit (.and u v) ⟨hlt, hb⟩
              intro p wsB _ hmatch
              simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
              rw [hmatch a, hmatch b, hva, hvb]
              simp only [evalSVal, evalGateVal, Nat.testBit_land]
            · simp only [hlt, ↓reduceIte]
              apply hemit (.and v u) ⟨by omega, ha⟩
              intro p wsB _ hmatch
              simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
              rw [hmatch a, hmatch b, hva, hvb]
              simp only [evalSVal, evalGateVal, Nat.testBit_land, Bool.and_comm]
  · dsimp only [foldGate]; rw [hop] at hkeep hemit ⊢
    rcases hinp : g.inputs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [hinp] at hkeep hemit; dsimp only []
      apply hkeep (.c false) trivial
      intro p _ _ _; simp [GateOp.eval, evalSVal]
    · rw [hinp] at hkeep hemit; dsimp only []
      apply hkeep (env.getD a (.c false)) (henv a)
      intro p wsB _ hmatch
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      exact hmatch a
    · have hrest : rest = [] := by rw [hinp] at hlen2; cases rest <;> simp at hlen2; rfl
      subst hrest
      rw [hinp] at hkeep hemit
      dsimp only []
      have ha := henv a; have hb := henv b
      cases hva : env.getD a (.c false) with
      | c ba =>
        cases ba
        · dsimp only []; apply hkeep (env.getD b (.c false)) hb
          intro p wsB _ hmatch
          simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [hmatch a, hmatch b, hva]; simp [evalSVal]
        · dsimp only []; apply hkeep (.c true) trivial
          intro p wsB _ hmatch
          simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [hmatch a, hva]; simp [evalSVal, full4_testBit p]
      | w u =>
        rw [hva] at ha
        cases hvb : env.getD b (.c false) with
        | c bb =>
          cases bb
          · dsimp only []; apply hkeep (.w u) ha
            intro p wsB _ hmatch
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
            rw [hmatch a, hmatch b, hva, hvb]; simp [evalSVal]
          · dsimp only []; apply hkeep (.c true) trivial
            intro p wsB _ hmatch
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
            rw [hmatch b, hvb]; simp [evalSVal, full4_testBit p]
        | w v =>
          rw [hvb] at hb
          dsimp only []
          by_cases huv : u = v
          · subst huv
            rw [show (u == u) = true from beq_self_eq_true u, ite_cond_eq_true _ _ (eq_true rfl)]
            apply hkeep (.w u) ha
            intro p wsB _ hmatch
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
            rw [hmatch a, hmatch b, hva, hvb]; simp [evalSVal]
          · have hbeq : (u == v) = false := beq_false_of_ne huv
            rw [hbeq, ite_cond_eq_false _ _ (eq_false Bool.false_ne_true)]
            by_cases hlt : u < v
            · simp only [hlt, ↓reduceIte]
              apply hemit (.or u v) ⟨hlt, hb⟩
              intro p wsB _ hmatch
              simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
              rw [hmatch a, hmatch b, hva, hvb]
              simp only [evalSVal, evalGateVal, Nat.testBit_lor]
            · simp only [hlt, ↓reduceIte]
              apply hemit (.or v u) ⟨by omega, ha⟩
              intro p wsB _ hmatch
              simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
              rw [hmatch a, hmatch b, hva, hvb]
              simp only [evalSVal, evalGateVal, Nat.testBit_lor, Bool.or_comm]
  · dsimp only [foldGate]; rw [hop] at hkeep hemit ⊢
    rcases hinp : g.inputs with _ | ⟨a, rest⟩
    · rw [hinp] at hkeep hemit; dsimp only []
      apply hkeep (.c true) trivial
      intro p _ _ _; simp [GateOp.eval, evalSVal, full4_testBit p]
    · rw [hinp] at hkeep hemit; dsimp only []
      have ha := henv a
      cases hva : env.getD a (.c false) with
      | c ba =>
        dsimp only []; apply hkeep (.c (!ba)) trivial
        intro p wsB _ hmatch
        simp only [List.map_cons, GateOp.eval, List.headD_cons]
        rw [hmatch a, hva]
        cases ba <;> simp [evalSVal, full4_testBit p]
      | w u =>
        rw [hva] at ha
        dsimp only []; apply hemit (.not u) ha
        intro p wsB _ hmatch
        simp only [List.map_cons, GateOp.eval, List.headD_cons]
        rw [hmatch a, hva]
        simp only [evalSVal, evalGateVal, Nat.testBit_xor, full4_testBit p, Bool.xor_true]

lemma foldGate_len_gs_bounds (env : List SVal) (gs : List SG) (g : Gate) :
    gs.length ≤ (foldGate env gs g).2.length ∧ (foldGate env gs g).2.length ≤ gs.length + 1 := by
  dsimp only [foldGate]
  cases g.op <;> dsimp only []
  · rcases g.inputs with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> dsimp only []
    · omega
    · omega
    · cases env.getD a (.c false) with
      | c ba => cases ba <;> dsimp only [] <;> omega
      | w u =>
        cases env.getD b (.c false) with
        | c bb => cases bb <;> dsimp only [] <;> omega
        | w v => dsimp only []; split_ifs <;> simp
  · rcases g.inputs with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> dsimp only []
    · omega
    · omega
    · cases env.getD a (.c false) with
      | c ba => cases ba <;> dsimp only [] <;> omega
      | w u =>
        cases env.getD b (.c false) with
        | c bb => cases bb <;> dsimp only [] <;> omega
        | w v => dsimp only []; split_ifs <;> simp
  · rcases g.inputs with _ | ⟨a, _⟩ <;> dsimp only []
    · omega
    · cases env.getD a (.c false) <;> dsimp only [] <;> simp
  · omega
  · omega

lemma foldGates_len_le (env : List SVal) (gs : List SG) (gates : List Gate) :
    (foldGates env gs gates).2.length ≤ gs.length + gates.length ∧
    (foldGates env gs gates).1.length = env.length + gates.length := by
  induction gates generalizing env gs with
  | nil => simp [foldGates]
  | cons g rest ih =>
    rw [foldGates_cons]
    have hstep := (foldGate_len_gs_bounds env gs g).2
    have hlen1 := foldGate_len_env env gs g
    obtain ⟨h1, h2⟩ := ih (foldGate env gs g).1 (foldGate env gs g).2
    simp only [List.length_cons]
    constructor <;> omega

lemma foldGate_emit_inputs_nonconst (env : List SVal) (gs : List SG) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hemit : (foldGate env gs g).2.length = gs.length + 1) :
    ∀ idx, readsGateRaw idx g → isConstSV (env.getD idx (.c false)) = false := by
  rcases hg with ⟨hop, hlen2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  intro idx hread
  dsimp only [foldGate] at hemit
  dsimp only [readsGateRaw] at hread
  rcases hop with hop | hop | hop <;> rw [hop] at hemit hread
  · rcases hinp : g.inputs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hinp] at hread
    · simp [hinp] at hemit
    · have hrest : rest = [] := by rw [hinp] at hlen2; cases rest <;> simp at hlen2; rfl
      subst hrest
      rw [hinp] at hemit hread; dsimp only [] at hemit hread
      cases hva : env.getD a (.c false) with
      | c ba => rw [hva] at hemit; cases ba <;> simp at hemit
      | w u =>
        rw [hva] at hemit
        cases hvb : env.getD b (.c false) with
        | c bb => rw [hvb] at hemit; cases bb <;> simp at hemit
        | w v =>
          simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hread
          rcases hread with rfl | rfl
          · rw [hva]; rfl
          · rw [hvb]; rfl
  · rcases hinp : g.inputs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hinp] at hread
    · simp [hinp] at hemit
    · have hrest : rest = [] := by rw [hinp] at hlen2; cases rest <;> simp at hlen2; rfl
      subst hrest
      rw [hinp] at hemit hread; dsimp only [] at hemit hread
      cases hva : env.getD a (.c false) with
      | c ba => rw [hva] at hemit; cases ba <;> simp at hemit
      | w u =>
        rw [hva] at hemit
        cases hvb : env.getD b (.c false) with
        | c bb => rw [hvb] at hemit; cases bb <;> simp at hemit
        | w v =>
          simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hread
          rcases hread with rfl | rfl
          · rw [hva]; rfl
          · rw [hvb]; rfl
  · rcases hinp : g.inputs with _ | ⟨a, rest⟩
    · simp [hinp] at hread
    · rw [hinp] at hemit hread; dsimp only [] at hemit hread
      cases hva : env.getD a (.c false) with
      | c ba => rw [hva] at hemit; simp at hemit
      | w u => rw [← hread, hva]; rfl

lemma gate_eval_eq_of_reads (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w1 w2 : List Bool)
    (h : ∀ idx, readsGateRaw idx g → w1.getD idx false = w2.getD idx false) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) =
    g.op.eval (g.inputs.map fun i => w2.getD i false) := by
  rcases hg with ⟨hop, hlen2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop <;> rw [hop]
  · rcases hinp : g.inputs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · simp only [hinp, List.map_cons, List.map_nil, GateOp.eval]
      rw [h a (by simp [readsGateRaw, hop, hinp])]
    · have hrest : rest = [] := by rw [hinp] at hlen2; cases rest <;> simp at hlen2; rfl
      subst hrest
      simp only [hinp, List.map_cons, List.map_nil, GateOp.eval]
      rw [h a (by simp [readsGateRaw, hop, hinp]), h b (by simp [readsGateRaw, hop, hinp])]
  · rcases hinp : g.inputs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · simp only [hinp, List.map_cons, List.map_nil, GateOp.eval]
      rw [h a (by simp [readsGateRaw, hop, hinp])]
    · have hrest : rest = [] := by rw [hinp] at hlen2; cases rest <;> simp at hlen2; rfl
      subst hrest
      simp only [hinp, List.map_cons, List.map_nil, GateOp.eval]
      rw [h a (by simp [readsGateRaw, hop, hinp]), h b (by simp [readsGateRaw, hop, hinp])]
  · rcases hinp : g.inputs with _ | ⟨a, rest⟩
    · rfl
    · simp only [hinp, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
      rw [h a (by simp [readsGateRaw, hop, hinp])]

lemma foldGate_both45_const (env : List SVal) (gs : List SG) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h4 : env.getD 4 (.c false) = .c false) (h5 : env.getD 5 (.c false) = .c false)
    (hr4 : readsGateRaw 4 g) (hr5 : readsGateRaw 5 g) :
    isConstSV ((foldGate env gs g).1.getD env.length (.c false)) = true := by
  rcases hg with ⟨hop, hlen2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only [readsGateRaw] at hr4 hr5
  dsimp only [foldGate]
  rcases hop with hop | hop | hop <;> rw [hop] at hr4 hr5 ⊢
  · rcases hinp : g.inputs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hinp] at hr4
    · simp [hinp] at hr4 hr5; omega
    · have hrest : rest = [] := by rw [hinp] at hlen2; cases rest <;> simp at hlen2; rfl
      subst hrest
      rw [hinp] at hr4 hr5; dsimp only []
      simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr4 hr5
      rcases hr4 with h4a | h4b <;> rcases hr5 with h5a | h5b <;> try omega
      · subst h4a; subst h5b; rw [h4]; simp [getD_append_singleton, isConstSV]
      · subst h4b; subst h5a; rw [h5]; simp [getD_append_singleton, isConstSV]
  · rcases hinp : g.inputs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hinp] at hr4
    · simp [hinp] at hr4 hr5; omega
    · have hrest : rest = [] := by rw [hinp] at hlen2; cases rest <;> simp at hlen2; rfl
      subst hrest
      rw [hinp] at hr4 hr5; dsimp only []
      simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr4 hr5
      rcases hr4 with h4a | h4b <;> rcases hr5 with h5a | h5b <;> try omega
      · subst h4a; subst h5b; rw [h4, h5]; simp [getD_append_singleton, isConstSV]
      · subst h4b; subst h5a; rw [h5, h4]; simp [getD_append_singleton, isConstSV]
  · rcases hinp : g.inputs with _ | ⟨a, rest⟩
    · simp [hinp] at hr4
    · rw [hinp] at hr4 hr5; simp at hr4 hr5; omega

lemma foldGates_agree_when_all_emit (gates : List Gate)
    (hfit : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (env : List SVal) (gs : List SG)
    (hall : (foldGates env gs gates).2.length = gs.length + gates.length)
    (w1 w2 : List Bool) (hw1 : w1.length = env.length) (hw2 : w2.length = env.length)
    (hagree : ∀ i, isConstSV (env.getD i (.c false)) = false → w1.getD i false = w2.getD i false) :
    ∀ i, isConstSV ((foldGates env gs gates).1.getD i (.c false)) = false →
      (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) w1).getD i false =
      (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) w2).getD i false := by
  induction gates generalizing env gs w1 w2 with
  | nil => exact hagree
  | cons g rest ih =>
    rw [foldGates_cons, List.length_cons] at hall
    rw [foldGates_cons, List.foldl_cons, List.foldl_cons]
    have hg := hfit g (List.mem_cons_self ..)
    have hrest := fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg')
    have h1le := (foldGates_len_le (foldGate env gs g).1 (foldGate env gs g).2 rest).1
    have hgle := (foldGate_len_gs_bounds env gs g).2
    have hemit : (foldGate env gs g).2.length = gs.length + 1 := by omega
    have hall' : (foldGates (foldGate env gs g).1 (foldGate env gs g).2 rest).2.length =
        (foldGate env gs g).2.length + rest.length := by omega
    have hnonc := foldGate_emit_inputs_nonconst env gs g hg hemit
    have heval := gate_eval_eq_of_reads g hg w1 w2 (fun idx hr => hagree idx (hnonc idx hr))
    apply ih hrest (foldGate env gs g).1 (foldGate env gs g).2 hall'
      (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)])
      (w2 ++ [g.op.eval (g.inputs.map fun i => w2.getD i false)])
      (by rw [List.length_append, List.length_singleton, hw1, foldGate_len_env])
      (by rw [List.length_append, List.length_singleton, hw2, foldGate_len_env])
    intro i hi
    rw [getD_append_singleton, getD_append_singleton, hw1, hw2]
    split_ifs with hlt heq
    · rw [foldGate_env_prefix env gs g i hlt] at hi; exact hagree i hi
    · exact heval
    · rfl

lemma foldGates_drop_le1_contra (gates : List Gate)
    (hfit : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (env : List SVal) (gs : List SG)
    (h4 : env.getD 4 (.c false) = .c false) (h5 : env.getD 5 (.c false) = .c false)
    (hlen_env : 6 ≤ env.length)
    (hdrop : gs.length + gates.length ≤ (foldGates env gs gates).2.length + 1)
    (w22 w24 w25 : List Bool)
    (hw22 : w22.length = env.length) (hw24 : w24.length = env.length) (hw25 : w25.length = env.length)
    (hag24 : ∀ i, isConstSV (env.getD i (.c false)) = false → w22.getD i false = w24.getD i false)
    (hag25 : ∀ i, isConstSV (env.getD i (.c false)) = false → w22.getD i false = w25.getD i false)
    (honly4 : ∀ i, i ≠ 4 → w22.getD i false = w24.getD i false)
    (honly5 : ∀ i, i ≠ 5 → w22.getD i false = w25.getD i false) :
    (∀ i, isConstSV ((foldGates env gs gates).1.getD i (.c false)) = false →
      (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) w22).getD i false =
      (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) w24).getD i false) ∨
    (∀ i, isConstSV ((foldGates env gs gates).1.getD i (.c false)) = false →
      (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) w22).getD i false =
      (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) w25).getD i false) := by
  induction gates generalizing env gs w22 w24 w25 with
  | nil => exact Or.inl hag24
  | cons g rest ih =>
    rw [foldGates_cons, List.length_cons] at hdrop
    rw [foldGates_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons]
    have hg := hfit g (List.mem_cons_self ..)
    have hrest := fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg')
    have hgb := foldGate_len_gs_bounds env gs g
    have h1le := (foldGates_len_le (foldGate env gs g).1 (foldGate env gs g).2 rest).1
    have hlen1 := foldGate_len_env env gs g
    have h4' : (foldGate env gs g).1.getD 4 (.c false) = .c false := by
      rw [foldGate_env_prefix env gs g 4 (by omega)]; exact h4
    have h5' : (foldGate env gs g).1.getD 5 (.c false) = .c false := by
      rw [foldGate_env_prefix env gs g 5 (by omega)]; exact h5
    by_cases hemit : (foldGate env gs g).2.length = gs.length + 1
    · have hnonc := foldGate_emit_inputs_nonconst env gs g hg hemit
      have he24 := gate_eval_eq_of_reads g hg w22 w24 (fun idx hr => hag24 idx (hnonc idx hr))
      have he25 := gate_eval_eq_of_reads g hg w22 w25 (fun idx hr => hag25 idx (hnonc idx hr))
      apply ih hrest (foldGate env gs g).1 (foldGate env gs g).2 h4' h5' (by omega) (by omega)
        (w22 ++ [g.op.eval (g.inputs.map fun i => w22.getD i false)])
        (w24 ++ [g.op.eval (g.inputs.map fun i => w24.getD i false)])
        (w25 ++ [g.op.eval (g.inputs.map fun i => w25.getD i false)])
        (by simp [hw22, hlen1]) (by simp [hw24, hlen1]) (by simp [hw25, hlen1])
      · intro i hi; rw [getD_append_singleton, getD_append_singleton, hw22, hw24]
        split_ifs with hlt heq
        · rw [foldGate_env_prefix env gs g i hlt] at hi; exact hag24 i hi
        · exact he24
        · rfl
      · intro i hi; rw [getD_append_singleton, getD_append_singleton, hw22, hw25]
        split_ifs with hlt heq
        · rw [foldGate_env_prefix env gs g i hlt] at hi; exact hag25 i hi
        · exact he25
        · rfl
      · intro i hne; rw [getD_append_singleton, getD_append_singleton, hw22, hw24]
        split_ifs
        · exact honly4 i hne
        · exact he24
        · rfl
      · intro i hne; rw [getD_append_singleton, getD_append_singleton, hw22, hw25]
        split_ifs
        · exact honly5 i hne
        · exact he25
        · rfl
    · have hcoll : (foldGate env gs g).2.length = gs.length := by omega
      have hall_rest : (foldGates (foldGate env gs g).1 (foldGate env gs g).2 rest).2.length =
          (foldGate env gs g).2.length + rest.length := by omega
      by_cases hr4 : readsGateRaw 4 g
      · by_cases hr5 : readsGateRaw 5 g
        · have hcnew := foldGate_both45_const env gs g hg h4 h5 hr4 hr5
          left
          apply foldGates_agree_when_all_emit rest hrest (foldGate env gs g).1 (foldGate env gs g).2 hall_rest
            (w22 ++ [g.op.eval (g.inputs.map fun i => w22.getD i false)])
            (w24 ++ [g.op.eval (g.inputs.map fun i => w24.getD i false)])
            (by simp [hw22, hlen1]) (by simp [hw24, hlen1])
          intro i hi; rw [getD_append_singleton, getD_append_singleton, hw22, hw24]
          split_ifs with hlt heq
          · rw [foldGate_env_prefix env gs g i hlt] at hi; exact hag24 i hi
          · subst heq; rw [hcnew] at hi; cases hi
          · rfl
        · have he25 := gate_eval_eq_of_reads g hg w22 w25 (fun idx hr => honly5 idx (fun h => hr5 (h ▸ hr)))
          right
          apply foldGates_agree_when_all_emit rest hrest (foldGate env gs g).1 (foldGate env gs g).2 hall_rest
            (w22 ++ [g.op.eval (g.inputs.map fun i => w22.getD i false)])
            (w25 ++ [g.op.eval (g.inputs.map fun i => w25.getD i false)])
            (by simp [hw22, hlen1]) (by simp [hw25, hlen1])
          intro i hi; rw [getD_append_singleton, getD_append_singleton, hw22, hw25]
          split_ifs with hlt heq
          · rw [foldGate_env_prefix env gs g i hlt] at hi; exact hag25 i hi
          · exact he25
          · rfl
      · have he24 := gate_eval_eq_of_reads g hg w22 w24 (fun idx hr => honly4 idx (fun h => hr4 (h ▸ hr)))
        left
        apply foldGates_agree_when_all_emit rest hrest (foldGate env gs g).1 (foldGate env gs g).2 hall_rest
          (w22 ++ [g.op.eval (g.inputs.map fun i => w22.getD i false)])
          (w24 ++ [g.op.eval (g.inputs.map fun i => w24.getD i false)])
          (by simp [hw22, hlen1]) (by simp [hw24, hlen1])
        intro i hi; rw [getD_append_singleton, getD_append_singleton, hw22, hw24]
        split_ifs with hlt heq
        · rw [foldGate_env_prefix env gs g i hlt] at hi; exact hag24 i hi
        · exact he24
        · rfl

lemma foldGates_inv (gates : List Gate)
    (hfit : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (env : List SVal) (gs : List SG) (hwf : WF gs) (henv : envValid (4 + gs.length) env) :
    WF (foldGates env gs gates).2 ∧ envValid (4 + (foldGates env gs gates).2.length) (foldGates env gs gates).1 ∧
    ∀ p : Fin 10, ∀ wsB : List Bool, wsB.length = env.length →
      (∀ i, wsB.getD i false = (evalSVal (evalSG gs) (env.getD i (.c false))).testBit p.val) →
      ∀ i, (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) wsB).getD i false =
        (evalSVal (evalSG (foldGates env gs gates).2) ((foldGates env gs gates).1.getD i (.c false))).testBit p.val := by
  induction gates generalizing env gs with
  | nil =>
    refine ⟨hwf, henv, fun p wsB _ hmatch i => hmatch i⟩
  | cons g rest ih =>
    rw [foldGates_cons]
    simp only [List.foldl_cons]
    have hg := hfit g (List.mem_cons_self ..)
    have hrest := fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg')
    obtain ⟨hwf1, henv1, _, hsem1⟩ := foldGate_step_inv env gs g hg hwf henv
    obtain ⟨hwf2, henv2, hsem2⟩ := ih hrest (foldGate env gs g).1 (foldGate env gs g).2 hwf1 henv1
    refine ⟨hwf2, henv2, fun p wsB hlen hmatch i => ?_⟩
    exact hsem2 p _ (by simp [hlen, foldGate_len_env]) (hsem1 p wsB hlen hmatch) i

lemma reduce_to_4input (C : Circuit)
    (hfit : PEqualNP.MetaComplexity.FanInTwo C)
    (hsz : C.size ≤ 8)
    (heval : ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (16910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :
    ∃ gs : List SG, gs.length ≤ 6 ∧ Computes gs := by
  have hwf0 : WF [] := fun k hk => by cases hk
  have henv0 : envValid (4 + ([] : List SG).length) envInit6 := by
    intro i; rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [envInit6]
  obtain ⟨hwf, henv, hsem⟩ := foldGates_inv C.gates hfit envInit6 [] hwf0 henv0
  set res := foldGates envInit6 [] C.gates with hres_def
  have hbit : ∀ p : Fin 10, (evalSVal (evalSG res.2) (res.1.getD C.output (.c false))).testBit p.val = T4.testBit p.val := by
    intro p
    have hp := hsem p (vec6p p) (by simp [vec6p, envInit6]) (fun i => by
      by_cases hi : i < 6
      · exact inp_match_10 p ⟨i, hi⟩
      · rw [List.getD_eq_default _ _ (by simp [vec6p]; omega),
          List.getD_eq_default _ _ (by simp [envInit6]; omega)]
        simp [evalSVal]) C.output
    rw [← hp]
    have hab : (pair10.getD p.val (0, 0)).1 < 6 ∧ (pair10.getD p.val (0, 0)).2 < 6 := by
      fin_cases p <;> decide
    let i0 : Fin 6 := ⟨(pair10.getD p.val (0, 0)).1, hab.1⟩
    let j0 : Fin 6 := ⟨(pair10.getD p.val (0, 0)).2, hab.2⟩
    have hvec : vec6p p = List.ofFn fun k : Fin 6 => decide (k = i0 ∨ k = j0) := by
      apply List.ext_getElem (by simp [vec6p])
      intro m hm1 hm2
      simp [vec6p, i0, j0, Fin.ext_iff]
    change C.eval (vec6p p) = T4.testBit p.val
    rw [hvec, heval i0 j0]
    exact target_match_10 p
  have heqT4 : evalSVal (evalSG res.2) (res.1.getD C.output (.c false)) = T4 :=
    eq_of_bits10 _ _ (evalSVal_lt1024 res.2 _) (by decide) hbit
  have hnotc : isConstSV (res.1.getD C.output (.c false)) = false := by
    cases hco : res.1.getD C.output (.c false) with
    | c b =>
      rw [hco] at heqT4
      cases b <;> simp [evalSVal, T4, FULL4] at heqT4
    | w u => rfl
  have hout : ∃ k < 4 + res.2.length, (evalSG res.2).getD k 0 = T4 := by
    have hv := henv C.output
    cases hco : res.1.getD C.output (.c false) with
    | c b => rw [hco] at hnotc; cases hnotc
    | w u =>
      rw [hco] at hv heqT4
      exact ⟨u, hv, heqT4⟩
  have hlen6 : res.2.length ≤ 6 := by
    by_contra hgt
    have hdrop : ([] : List SG).length + C.gates.length ≤ res.2.length + 1 := by
      change 0 + C.size ≤ res.2.length + 1; omega
    have hdisj := foldGates_drop_le1_contra C.gates hfit envInit6 [] rfl rfl (by decide) hdrop
      (vec6 2 2) (vec6 2 4) (vec6 2 5) (by simp [vec6, envInit6]) (by simp [vec6, envInit6]) (by simp [vec6, envInit6])
      (fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [envInit6, isConstSV, vec6] at hi ⊢)
      (fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [envInit6, isConstSV, vec6] at hi ⊢)
      (fun i hne => by rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [vec6] at hne ⊢)
      (fun i hne => by rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [vec6] at hne ⊢)
    rcases hdisj with h24 | h25
    · have hc := h24 C.output hnotc
      change C.eval (vec6 2 2) = C.eval (vec6 2 4) at hc
      simp only [vec6] at hc
      rw [heval 2 2, heval 2 4] at hc
      exact absurd hc (by decide)
    · have hc := h25 C.output hnotc
      change C.eval (vec6 2 2) = C.eval (vec6 2 5) at hc
      simp only [vec6] at hc
      rw [heval 2 2, heval 2 5] at hc
      exact absurd hc (by decide)
  exact ⟨res.2, hlen6, hwf, hout⟩

lemma evalSG_take (gs : List SG) (m : Nat) (hm : m ≤ gs.length) :
    ∀ i < 4 + m, (evalSG (gs.take m)).getD i 0 = (evalSG gs).getD i 0 := by
  induction gs using List.reverseRecOn generalizing m with
  | nil =>
    intro i hi
    have : m = 0 := by simpa using hm
    subst this; rfl
  | append_singleton gs g ih =>
    intro i hi
    by_cases hlt : m ≤ gs.length
    · rw [List.take_append_of_le_length hlt, evalSG_prefix gs g i (by omega)]
      exact ih m hlt i hi
    · have heq : m = gs.length + 1 := by rw [List.length_append, List.length_singleton] at hm; omega
      subst heq
      rw [List.take_of_length_le (by simp)]

lemma WF_take (gs : List SG) (hwf : WF gs) (m : Nat) : WF (gs.take m) := by
  intro k hk
  rw [List.length_take] at hk
  have hk1 : k < m := lt_of_lt_of_le hk (Nat.min_le_left ..)
  have hk2 : k < gs.length := lt_of_lt_of_le hk (Nat.min_le_right ..)
  rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
    ← List.getD_eq_getElem _ _ hk2]
  exact hwf k hk2

lemma sgToGate_fit (g : SG) :
    (sgToGate g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ (sgToGate g).inputs.length ≤ 2 := by
  cases g <;> simp [sgToGate]

lemma sgToGate_eval_bit (gs : List SG) (hwf : WF gs) (p : Fin 10) :
    ∀ k, ((gs.map sgToGate).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (INP4fwd.map fun x => x.testBit p.val)).getD k false = ((evalSG gs).getD k 0).testBit p.val := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro k
    rcases k with _ | _ | _ | _ | k <;> simp [evalSG, INP4fwd]
  | append_singleton gs g ih =>
    have hwf' : WF gs := by
      have := WF_take (gs ++ [g]) hwf gs.length
      simpa using this
    intro k
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set wsB := (gs.map sgToGate).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (INP4fwd.map fun x => x.testBit p.val)
    have hlenB : wsB.length = 4 + gs.length := by
      have aux : ∀ (l : List Gate) (init : List Bool),
          (l.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init).length =
          init.length + l.length := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ihx => intro init; rw [List.foldl_cons, ihx, List.length_append, List.length_singleton, List.length_cons]; omega
      rw [aux]; simp [INP4fwd]
    by_cases hk : k < 4 + gs.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlenB]; omega),
        List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega),
        evalSG_prefix gs g k hk]
      exact ih hwf' k
    · by_cases heq : k = 4 + gs.length
      · subst heq
        rw [List.getD_eq_getElem _ _ (by simp [hlenB]), List.getElem_append_right (by omega),
          evalSG_last]
        simp only [hlenB, Nat.sub_self, List.getElem_singleton, evalGateVal_testBit]
        cases g with
        | not a => simp only [sgToGate, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]; rw [ih hwf' a]
        | and a b => simp only [sgToGate, List.map_cons, List.map_nil, GateOp.eval]; rw [ih hwf' a, ih hwf' b]; simp
        | or a b => simp only [sgToGate, List.map_cons, List.map_nil, GateOp.eval]; rw [ih hwf' a, ih hwf' b]; simp
      · rw [List.getD_eq_default _ _ (by simp [hlenB]; omega),
          List.getD_eq_default _ _ (by rw [evalSG_len, List.length_append, List.length_singleton]; omega)]
        simp

lemma eliminate_redundant_gate (gs : List SG) (hwf : WF gs) (outK : Nat)
    (houtK : outK < 4 + gs.length) (hout : (evalSG gs).getD outK 0 = T4)
    (k : Nat) (hk : k < gs.length)
    (hred : ∃ sv : SVal, (match sv with | .c _ => True | .w u => u < 4 + k) ∧
      evalSVal (evalSG (gs.take k)) sv = (evalSG gs).getD (4 + k) 0) :
    ∃ gs' : List SG, gs'.length < gs.length ∧ Computes gs' := by
  obtain ⟨sv, hsv_lt, hsv_eq⟩ := hred
  let pref := gs.take k
  let suff := gs.drop (k + 1)
  have hpref_len : pref.length = k := by simp [pref, Nat.min_eq_left (le_of_lt hk)]
  have hsuff_len : suff.length = gs.length - (k + 1) := by simp [suff]
  let env0 : List SVal := (List.range (4 + k)).map SVal.w ++ [sv]
  have henv0_len : env0.length = 4 + k + 1 := by simp [env0]
  have henv0_val : envValid (4 + pref.length) env0 := by
    intro i
    simp only [env0, getD_append_singleton, List.length_map, List.length_range]
    split_ifs with hi heq
    · rw [List.getD_eq_getElem _ _ (by simp; exact hi)]
      simp only [List.getElem_map, List.getElem_range]
      omega
    · simpa [hpref_len] using hsv_lt
    · trivial
  have hwf_pref : WF pref := WF_take gs hwf k
  have hfit_suff : ∀ g ∈ suff.map sgToGate,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
    intro g hg; rcases List.mem_map.1 hg with ⟨sg, _, rfl⟩; exact sgToGate_fit sg
  obtain ⟨hwf', henv', hsem'⟩ := foldGates_inv (suff.map sgToGate) hfit_suff env0 pref hwf_pref henv0_val
  set res := foldGates env0 pref (suff.map sgToGate)
  have hres_len : res.2.length < gs.length := by
    have hle : res.2.length ≤ pref.length + (suff.map sgToGate).length :=
      (foldGates_len_le env0 pref (suff.map sgToGate)).1
    simp only [hpref_len, List.length_map, hsuff_len] at hle
    omega
  have hsplit : gs = gs.take (k + 1) ++ suff := (List.take_append_drop (k + 1) gs).symm
  have hbit : ∀ p : Fin 10, (evalSVal (evalSG res.2) (res.1.getD outK (.c false))).testBit p.val = T4.testBit p.val := by
    intro p
    let wsB0 := ((gs.take (k + 1)).map sgToGate).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (INP4fwd.map fun x => x.testBit p.val)
    have hlenB0 : wsB0.length = env0.length := by
      have aux : ∀ (l : List Gate) (init : List Bool),
          (l.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init).length =
          init.length + l.length := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ihx => intro init; rw [List.foldl_cons, ihx, List.length_append, List.length_singleton, List.length_cons]; omega
      dsimp only [wsB0]; rw [aux]; simp [INP4fwd, henv0_len, Nat.min_eq_left (Nat.succ_le_of_lt hk)]; omega
    have hmatch0 : ∀ i, wsB0.getD i false = (evalSVal (evalSG pref) (env0.getD i (.c false))).testBit p.val := by
      intro i
      rw [sgToGate_eval_bit (gs.take (k + 1)) (WF_take gs hwf (k + 1)) p i]
      simp only [env0, getD_append_singleton, List.length_map, List.length_range]
      split_ifs with hi heq
      · rw [List.getD_eq_getElem ((List.range (4 + k)).map SVal.w) _ (by rw [List.length_map, List.length_range]; exact hi)]
        simp only [List.getElem_map, List.getElem_range, evalSVal, pref]
        rw [evalSG_take gs (k + 1) (Nat.succ_le_of_lt hk) i (by omega),
          evalSG_take gs k (le_of_lt hk) i hi]
      · subst heq
        rw [evalSG_take gs (k + 1) (Nat.succ_le_of_lt hk) (4 + k) (by omega), ← hsv_eq]
      · rw [List.getD_eq_default _ _ (by rw [evalSG_len, List.length_take]; omega)]
        simp [evalSVal]
    have hrun := hsem' p wsB0 hlenB0 hmatch0 outK
    have hcat : (suff.map sgToGate).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)]) wsB0 =
        (gs.map sgToGate).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)])
        (INP4fwd.map fun x => x.testBit p.val) := by
      conv_rhs => rw [hsplit, List.map_append, List.foldl_append]
    rw [hcat, sgToGate_eval_bit gs hwf p outK, hout] at hrun
    exact hrun.symm
  have heqT4 : evalSVal (evalSG res.2) (res.1.getD outK (.c false)) = T4 :=
    eq_of_bits10 _ _ (evalSVal_lt1024 res.2 _) (by decide) hbit
  have hv := henv' outK
  cases hco : res.1.getD outK (.c false) with
  | c b =>
    rw [hco] at heqT4
    cases b <;> simp [evalSVal, T4, FULL4] at heqT4
  | w u =>
    rw [hco] at hv heqT4
    exact ⟨res.2, hres_len, hwf', ⟨u, hv, heqT4⟩⟩

lemma lexCode_append_one (vs : List Nat) (v : Nat) :
    (vs ++ [v]).foldl (fun acc x => acc * 1024 + x) 0 =
    vs.foldl (fun acc x => acc * 1024 + x) 0 * 1024 + v := by
  simp

lemma foldl_lex_mono (a b : Nat) (h : a < b) (xs ys : List Nat)
    (hlen : xs.length = ys.length) (hxs : ∀ x ∈ xs, x < 1024) (hys : ∀ y ∈ ys, y < 1024) :
    xs.foldl (fun acc x => acc * 1024 + x) a < ys.foldl (fun acc y => acc * 1024 + y) b := by
  induction xs generalizing a b ys with
  | nil =>
    cases ys with
    | nil => exact h
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.foldl_cons]
      have hx := hxs x (List.mem_cons_self ..)
      have hy := hys y (List.mem_cons_self ..)
      apply ih (a * 1024 + x) (b * 1024 + y) (by omega) ys (by simpa using hlen)
        (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
        (fun z hz => hys z (List.mem_cons_of_mem _ hz))

lemma foldl_lex_first_lt (xs ys : List Nat) (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < 1024) (hys : ∀ y ∈ ys, y < 1024)
    (k : Nat) (hk : k < xs.length)
    (hpre : ∀ i < k, xs.getD i 0 = ys.getD i 0)
    (hlt : xs.getD k 0 < ys.getD k 0) :
    xs.foldl (fun acc x => acc * 1024 + x) 0 < ys.foldl (fun acc y => acc * 1024 + y) 0 := by
  have hxs_split : xs = xs.take k ++ [xs.getD k 0] ++ xs.drop (k + 1) := by
    rw [List.getD_eq_getElem _ _ hk]
    have h1 := (List.take_append_drop k xs).symm
    have h2 : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  have hys_split : ys = ys.take k ++ [ys.getD k 0] ++ ys.drop (k + 1) := by
    have hky : k < ys.length := by omega
    rw [List.getD_eq_getElem _ _ hky]
    have h1 := (List.take_append_drop k ys).symm
    have h2 : ys.drop k = ys[k] :: ys.drop (k + 1) := List.drop_eq_getElem_cons hky
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  have htake : xs.take k = ys.take k := by
    apply List.ext_getElem (by simp [Nat.min_eq_left (le_of_lt hk), Nat.min_eq_left (by omega : k ≤ ys.length)])
    intro i hi1 hi2
    have hik : i < k := by rw [List.length_take] at hi1; omega
    have hpi := hpre i hik
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hpi
    simpa [List.getElem_take] using hpi
  rw [hxs_split, hys_split, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append, htake]
  simp only [List.foldl_cons, List.foldl_nil]
  apply foldl_lex_mono _ _ (by omega)
  · simp [hlen]
  · intro x hx; exact hxs x (List.mem_of_mem_drop hx)
  · intro y hy; exact hys y (List.mem_of_mem_drop hy)

lemma evalSG_swap13 (gs : List SG) (hwf : WF gs) :
    WF (gs.map swapSG13) ∧
    ∀ i < 4 + gs.length, (evalSG (gs.map swapSG13)).getD (mapIdx13 i) 0 = swap13 ((evalSG gs).getD i 0) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨(fun k hk => by cases hk), fun i hi => ?_⟩
    exact (swap13_inp ⟨i, by simpa using hi⟩).symm
  | append_singleton gs g ih =>
    have hwf' : WF gs := by
      have := WF_take (gs ++ [g]) hwf gs.length; simpa using this
    obtain ⟨hwf_m, heval_m⟩ := ih hwf'
    have hg : gateWF (4 + gs.length) g := by
      have h := hwf gs.length (by simp)
      simpa [List.getD_eq_getElem _ _ (by simp : gs.length < (gs ++ [g]).length)] using h
    have hmap_lt : ∀ x, x < 4 + gs.length → mapIdx13 x < 4 + gs.length := by
      intro x hx; unfold mapIdx13; simp only [beq_iff_eq]; split_ifs <;> omega
    have hmap_ne : ∀ a b, a < b → mapIdx13 a ≠ mapIdx13 b := by
      intro a b hab; unfold mapIdx13; simp only [beq_iff_eq]; split_ifs <;> omega
    have hsg_wf : gateWF (4 + (gs.map swapSG13).length) (swapSG13 g) := by
      rw [List.length_map]
      cases g with
      | not a => exact hmap_lt a hg
      | and a b =>
        rcases hg with ⟨hab, hbg⟩
        simp only [swapSG13]
        have hne := hmap_ne a b hab
        split_ifs with hlt
        · exact ⟨hlt, hmap_lt b hbg⟩
        · exact ⟨by omega, hmap_lt a (by omega)⟩
      | or a b =>
        rcases hg with ⟨hab, hbg⟩
        simp only [swapSG13]
        have hne := hmap_ne a b hab
        split_ifs with hlt
        · exact ⟨hlt, hmap_lt b hbg⟩
        · exact ⟨by omega, hmap_lt a (by omega)⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [List.map_append, List.map_singleton, List.length_append, List.length_singleton] at hk
      by_cases hlt : k < (gs.map swapSG13).length
      · rw [List.map_append, List.map_singleton,
          List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
        exact hwf_m k hlt
      · have heq : k = (gs.map swapSG13).length := by omega
        subst heq
        rw [List.map_append, List.map_singleton,
          List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
        simpa using hsg_wf
    · intro i hi
      rw [List.map_append, List.map_singleton]
      have hlen_m : (gs.map swapSG13).length = gs.length := List.length_map ..
      by_cases hlt : i < 4 + gs.length
      · rw [evalSG_prefix _ _ (mapIdx13 i) (by rw [hlen_m]; exact hmap_lt i hlt), evalSG_prefix gs g i hlt]
        exact heval_m i hlt
      · have heq : i = 4 + gs.length := by rw [List.length_append, List.length_singleton] at hi; omega
        subst heq
        have hfix : mapIdx13 (4 + gs.length) = 4 + gs.length := by
          unfold mapIdx13; simp only [beq_iff_eq]; split_ifs <;> omega
        rw [hfix]
        have hlast_m : (evalSG (gs.map swapSG13 ++ [swapSG13 g])).getD (4 + gs.length) 0 =
            evalGateVal (evalSG (gs.map swapSG13)) (swapSG13 g) := by
          simpa [hlen_m] using evalSG_last (gs.map swapSG13) (swapSG13 g)
        rw [hlast_m, evalSG_last]
        cases g with
        | not a =>
          simp only [swapSG13, evalGateVal]
          rw [heval_m a hg, ← swap13_not ⟨_, evalSG_lt1024 gs a⟩]
        | and a b =>
          rcases hg with ⟨hab, hbg⟩
          simp only [swapSG13]
          split_ifs
          · simp only [evalGateVal]
            rw [heval_m a (by omega), heval_m b hbg,
              ← swap13_and ⟨_, evalSG_lt1024 gs a⟩ ⟨_, evalSG_lt1024 gs b⟩]
          · simp only [evalGateVal]
            rw [heval_m a (by omega), heval_m b hbg, Nat.and_comm,
              ← swap13_and ⟨_, evalSG_lt1024 gs a⟩ ⟨_, evalSG_lt1024 gs b⟩]
        | or a b =>
          rcases hg with ⟨hab, hbg⟩
          simp only [swapSG13]
          split_ifs
          · simp only [evalGateVal]
            rw [heval_m a (by omega), heval_m b hbg,
              ← swap13_or ⟨_, evalSG_lt1024 gs a⟩ ⟨_, evalSG_lt1024 gs b⟩]
          · simp only [evalGateVal]
            rw [heval_m a (by omega), heval_m b hbg, Nat.or_comm,
              ← swap13_or ⟨_, evalSG_lt1024 gs a⟩ ⟨_, evalSG_lt1024 gs b⟩]

lemma swapAdj_spec (gs : List SG) (hwf : WF gs) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < gs.length)
    (hindep : ¬ readsSG (4 + k - 1) (gs.getD k (.not 0))) :
    (swapAdj gs k).length = gs.length ∧
    WF (swapAdj gs k) ∧
    ∀ i < 4 + gs.length,
      (evalSG (swapAdj gs k)).getD i 0 = (evalSG gs).getD (swapIdxPair (4 + k - 1) (4 + k) i) 0 := by
  set u := 4 + k - 1
  set v := 4 + k
  set pref := gs.take (k - 1)
  set g1 := gs.getD (k - 1) (.not 0)
  set g2 := gs.getD k (.not 0)
  set suff := gs.drop (k + 1)
  have hpref_len : pref.length = k - 1 := by simp [pref, Nat.min_eq_left (by omega : k - 1 ≤ gs.length)]
  have hsuff_len : suff.length = gs.length - (k + 1) := by simp [suff]
  have hgs_eq : gs = pref ++ [g1, g2] ++ suff := by
    have h1 : gs = gs.take (k - 1) ++ gs.drop (k - 1) := (List.take_append_drop (k - 1) gs).symm
    have h2 : gs.drop (k - 1) = gs[k - 1]'(by omega) :: gs.drop k := by
      simpa [Nat.sub_add_cancel hk1] using List.drop_eq_getElem_cons (l := gs) (i := k - 1) (by omega)
    have h3 : gs.drop k = gs[k]'hk2 :: gs.drop (k + 1) := List.drop_eq_getElem_cons hk2
    have hg1 : g1 = gs[k - 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hg2 : g2 = gs[k]'hk2 := List.getD_eq_getElem _ _ hk2
    rw [h3] at h2; rw [h2] at h1; rw [hg1, hg2]
    simpa [pref, suff, List.append_assoc] using h1
  have hlen_sw : (swapAdj gs k).length = gs.length := by
    simp only [swapAdj, List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_take, List.length_drop]
    omega
  have hg1_wf : gateWF (4 + (k - 1)) g1 := hwf (k - 1) (by omega)
  have hg2_wf : gateWF (4 + k) g2 := hwf k hk2
  have hg2_wf_pre : gateWF (4 + (k - 1)) g2 := by
    cases h : g2 with
    | not a =>
      rw [h] at hg2_wf hindep; simp [gateWF, readsSG] at hg2_wf hindep ⊢; omega
    | and a b =>
      rw [h] at hg2_wf hindep; simp [gateWF, readsSG] at hg2_wf hindep ⊢; omega
    | or a b =>
      rw [h] at hg2_wf hindep; simp [gateWF, readsSG] at hg2_wf hindep ⊢; omega
  have hbase_wf : WF (pref ++ [g2, g1]) := by
    intro j hj
    rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, hpref_len] at hj
    by_cases hj1 : j < k - 1
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hpref_len]; omega),
        List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
      exact WF_take gs hwf (k - 1) j (by rw [List.length_take]; omega)
    · by_cases hj2 : j = k - 1
      · subst hj2
        rw [List.getD_eq_getElem _ _ (by simp [hpref_len]), List.getElem_append_right (by omega)]
        simpa [hpref_len] using hg2_wf_pre
      · have hj3 : j = k := by omega
        subst j
        have hidx : (pref ++ [g2, g1]).getD k (.not 0) = g1 := by
          rw [show pref ++ [g2, g1] = (pref ++ [g2]) ++ [g1] by simp, getD_append_singleton]
          have hl : (pref ++ [g2]).length = k := by simp [hpref_len]; omega
          rw [hl]; simp
        rw [hidx]
        cases h : g1 with
        | not a => rw [h] at hg1_wf; simp [gateWF] at hg1_wf ⊢; omega
        | and a b => rw [h] at hg1_wf; simp [gateWF] at hg1_wf ⊢; omega
        | or a b => rw [h] at hg1_wf; simp [gateWF] at hg1_wf ⊢; omega
  have hev_base : ∀ i < 4 + k + 1,
      (evalSG (pref ++ [g2, g1])).getD i 0 =
      (evalSG (pref ++ [g1, g2])).getD (swapIdxPair u v i) 0 := by
    have hsplit1 : pref ++ [g2, g1] = (pref ++ [g2]) ++ [g1] := by simp
    have hsplit2 : pref ++ [g1, g2] = (pref ++ [g1]) ++ [g2] := by simp
    have hu_eq : 4 + pref.length = u := by omega
    have hv_eq : 4 + (pref ++ [g2]).length = v := by simp [hpref_len]; omega
    have hv_eq2 : 4 + (pref ++ [g1]).length = v := by simp [hpref_len]; omega
    have hgv2 : evalGateVal (evalSG (pref ++ [g1])) g2 = evalGateVal (evalSG pref) g2 := by
      cases h : g2 with
      | not a =>
        rw [h] at hg2_wf_pre; simp only [evalGateVal]
        rw [evalSG_prefix pref g1 a (by simp [gateWF] at hg2_wf_pre; omega)]
      | and a b =>
        rw [h] at hg2_wf_pre; simp only [evalGateVal]
        rw [evalSG_prefix pref g1 a (by simp [gateWF] at hg2_wf_pre; omega),
          evalSG_prefix pref g1 b (by simp [gateWF] at hg2_wf_pre; omega)]
      | or a b =>
        rw [h] at hg2_wf_pre; simp only [evalGateVal]
        rw [evalSG_prefix pref g1 a (by simp [gateWF] at hg2_wf_pre; omega),
          evalSG_prefix pref g1 b (by simp [gateWF] at hg2_wf_pre; omega)]
    have hgv1 : evalGateVal (evalSG (pref ++ [g2])) g1 = evalGateVal (evalSG pref) g1 := by
      cases h : g1 with
      | not a =>
        rw [h] at hg1_wf; simp only [evalGateVal]
        rw [evalSG_prefix pref g2 a (by simp [gateWF] at hg1_wf; omega)]
      | and a b =>
        rw [h] at hg1_wf; simp only [evalGateVal]
        rw [evalSG_prefix pref g2 a (by simp [gateWF] at hg1_wf; omega),
          evalSG_prefix pref g2 b (by simp [gateWF] at hg1_wf; omega)]
      | or a b =>
        rw [h] at hg1_wf; simp only [evalGateVal]
        rw [evalSG_prefix pref g2 a (by simp [gateWF] at hg1_wf; omega),
          evalSG_prefix pref g2 b (by simp [gateWF] at hg1_wf; omega)]
    intro i hi
    by_cases hiu : i < u
    · have hsw : swapIdxPair u v i = i := by unfold swapIdxPair; simp only [beq_iff_eq]; split_ifs <;> omega
      rw [hsw, hsplit1, hsplit2,
        evalSG_prefix _ g1 i (by omega), evalSG_prefix pref g2 i (by omega),
        evalSG_prefix _ g2 i (by omega), evalSG_prefix pref g1 i (by omega)]
    · by_cases hequ : i = u
      · subst hequ
        have hsw : swapIdxPair u v u = v := by unfold swapIdxPair; simp
        rw [hsw, hsplit1, hsplit2, evalSG_prefix _ g1 u (by omega)]
        rw [← hu_eq, evalSG_last pref g2, ← hv_eq2, evalSG_last (pref ++ [g1]) g2, hgv2]
      · have heqv : i = v := by omega
        subst heqv
        have hsw : swapIdxPair u v v = u := by unfold swapIdxPair; simp only [beq_iff_eq]; split_ifs <;> omega
        rw [hsw, hsplit1, hsplit2, ← hv_eq, evalSG_last (pref ++ [g2]) g1, hgv1,
          evalSG_prefix _ g2 u (by omega), ← hu_eq, evalSG_last pref g1]

  have hext : ∀ (t : List SG),
      WF (pref ++ [g1, g2] ++ t) →
      WF (pref ++ [g2, g1] ++ t.map (swapSGPair u v)) ∧
      ∀ i < 4 + (pref ++ [g1, g2] ++ t).length,
        (evalSG (pref ++ [g2, g1] ++ t.map (swapSGPair u v))).getD i 0 =
        (evalSG (pref ++ [g1, g2] ++ t)).getD (swapIdxPair u v i) 0 := by
    intro t
    induction t using List.reverseRecOn with
    | nil =>
      intro _
      simp only [List.map_nil, List.append_nil]
      refine ⟨hbase_wf, fun i hi => hev_base i (by simp [hpref_len] at hi; omega)⟩
    | append_singleton t g iht =>
      intro hwf_t
      have hwf_pre : WF (pref ++ [g1, g2] ++ t) := by
        have htk : ((pref ++ [g1, g2] ++ t) ++ [g]).take (pref ++ [g1, g2] ++ t).length = pref ++ [g1, g2] ++ t :=
          List.take_left
        rw [← htk]
        exact WF_take _ (by simpa [List.append_assoc] using hwf_t) _
      obtain ⟨hwf_m, hev_m⟩ := iht hwf_pre
      set L1 := pref ++ [g1, g2] ++ t
      set L2 := pref ++ [g2, g1] ++ t.map (swapSGPair u v)
      have hlen_eq : L2.length = L1.length := by simp [L1, L2]
      have hg_wf : gateWF (4 + L1.length) g := by
        have h := hwf_t L1.length (by simp [L1, List.append_assoc])
        have hidx : (pref ++ [g1, g2] ++ (t ++ [g])).getD L1.length (.not 0) = g := by
          have : pref ++ [g1, g2] ++ (t ++ [g]) = L1 ++ [g] := by simp [L1, List.append_assoc]
          rw [this, getD_append_singleton]; simp
        rwa [hidx] at h
      have hsw_lt : ∀ x, x < 4 + L1.length → swapIdxPair u v x < 4 + L1.length := by
        intro x hx; unfold swapIdxPair; simp only [beq_iff_eq]
        have hL1 : 4 + k + 1 ≤ 4 + L1.length := by simp [L1, hpref_len]; omega
        split_ifs <;> omega
      have hsw_ne : ∀ a b, a < b → swapIdxPair u v a ≠ swapIdxPair u v b := by
        intro a b hab; unfold swapIdxPair; simp only [beq_iff_eq]; split_ifs <;> omega
      have hsw_inv : ∀ x, swapIdxPair u v (swapIdxPair u v x) = x := by
        intro x; unfold swapIdxPair; simp only [beq_iff_eq]; split_ifs <;> omega
      have hsg_wf : gateWF (4 + L2.length) (swapSGPair u v g) := by
        rw [hlen_eq]
        cases g with
        | not a => exact hsw_lt a hg_wf
        | and a b =>
          rcases hg_wf with ⟨hab, hbg⟩
          simp only [swapSGPair]
          have hne := hsw_ne a b hab
          split_ifs with hlt
          · exact ⟨hlt, hsw_lt b hbg⟩
          · exact ⟨by omega, hsw_lt a (by omega)⟩
        | or a b =>
          rcases hg_wf with ⟨hab, hbg⟩
          simp only [swapSGPair]
          have hne := hsw_ne a b hab
          split_ifs with hlt
          · exact ⟨hlt, hsw_lt b hbg⟩
          · exact ⟨by omega, hsw_lt a (by omega)⟩
      have hcat1 : pref ++ [g1, g2] ++ (t ++ [g]) = L1 ++ [g] := by simp [L1, List.append_assoc]
      have hcat2 : pref ++ [g2, g1] ++ (t ++ [g]).map (swapSGPair u v) = L2 ++ [swapSGPair u v g] := by
        simp [L2, List.append_assoc]
      rw [hcat1, hcat2]
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < L2.length
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
          exact hwf_m j hlt
        · have heq : j = L2.length := by omega
          subst heq
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
          simpa using hsg_wf
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < 4 + L1.length
        · rw [evalSG_prefix L2 _ i (by omega), evalSG_prefix L1 g (swapIdxPair u v i) (hsw_lt i hlt)]
          exact hev_m i hlt
        · have heq : i = 4 + L1.length := by omega
          subst heq
          have hL1ge : 4 + k + 1 ≤ 4 + L1.length := by simp [L1, hpref_len]; omega
          have hfix : swapIdxPair u v (4 + L1.length) = 4 + L1.length := by
            unfold swapIdxPair; simp only [beq_iff_eq]; split_ifs <;> omega
          rw [hfix, evalSG_last L1 g, ← hlen_eq, evalSG_last L2 (swapSGPair u v g)]
          have hget : ∀ x, x < 4 + L1.length →
              (evalSG L2).getD (swapIdxPair u v x) 0 = (evalSG L1).getD x 0 := by
            intro x hx
            rw [hev_m (swapIdxPair u v x) (hsw_lt x hx), hsw_inv x]
          cases g with
          | not a => simp only [swapSGPair, evalGateVal]; rw [hget a hg_wf]
          | and a b =>
            rcases hg_wf with ⟨hab, hbg⟩
            simp only [swapSGPair]
            split_ifs
            · simp only [evalGateVal]; rw [hget a (by omega), hget b hbg]
            · simp only [evalGateVal]; rw [hget a (by omega), hget b hbg, Nat.and_comm]
          | or a b =>
            rcases hg_wf with ⟨hab, hbg⟩
            simp only [swapSGPair]
            split_ifs
            · simp only [evalGateVal]; rw [hget a (by omega), hget b hbg]
            · simp only [evalGateVal]; rw [hget a (by omega), hget b hbg, Nat.or_comm]
  have hres := hext suff (by rwa [← hgs_eq])
  refine ⟨hlen_sw, ?_, ?_⟩
  · simpa [swapAdj, pref, g1, g2, suff, u, v, List.append_assoc] using hres.1
  · intro i hi
    have := hres.2 i (by rwa [← hgs_eq])
    rw [← hgs_eq] at this
    exact this

lemma input_essential_pairs :
    ∃ f : Fin 4 → Fin 10 × Fin 10,
      ∀ i : Fin 4,
        T4.testBit (f i).1.val ≠ T4.testBit (f i).2.val ∧
        ∀ j : Fin 4, j ≠ i →
          (INP4fwd.getD j.val 0).testBit (f i).1.val = (INP4fwd.getD j.val 0).testBit (f i).2.val := by
  refine ⟨fun i => match i with | 0 => (4, 1) | 1 => (7, 5) | 2 => (0, 2) | 3 => (7, 8), ?_⟩
  intro i
  fin_cases i <;> decide

lemma evalSG_indep_of_unused_input (gs : List SG) (hwf : WF gs) (i0 : Fin 4)
    (hunused : ∀ k < gs.length, ¬ readsSG i0.val (gs.getD k (.not 0)))
    (p1 p2 : Fin 10)
    (hagree : ∀ j : Fin 4, j ≠ i0 →
      (INP4fwd.getD j.val 0).testBit p1.val = (INP4fwd.getD j.val 0).testBit p2.val) :
    ∀ w < 4 + gs.length, w ≠ i0.val →
      ((evalSG gs).getD w 0).testBit p1.val = ((evalSG gs).getD w 0).testBit p2.val := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro w hw hne
    exact hagree ⟨w, hw⟩ (fun h => hne (congrArg Fin.val h))
  | append_singleton gs g ih =>
    have hwf' : WF gs := by
      have := WF_take (gs ++ [g]) hwf gs.length; simpa using this
    have hunused' : ∀ k < gs.length, ¬ readsSG i0.val (gs.getD k (.not 0)) := by
      intro k hk
      have h := hunused k (by simp; omega)
      rwa [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hk, ← List.getD_eq_getElem _ _ hk] at h
    have hg_un : ¬ readsSG i0.val g := by
      have h := hunused gs.length (by simp)
      simpa [List.getD_eq_getElem _ _ (by simp : gs.length < (gs ++ [g]).length)] using h
    have hg_wf : gateWF (4 + gs.length) g := by
      have h := hwf gs.length (by simp)
      simpa [List.getD_eq_getElem _ _ (by simp : gs.length < (gs ++ [g]).length)] using h
    intro w hw hne
    by_cases hlt : w < 4 + gs.length
    · rw [evalSG_prefix gs g w hlt]
      exact ih hwf' hunused' w hlt hne
    · have heq : w = 4 + gs.length := by rw [List.length_append, List.length_singleton] at hw; omega
      subst heq
      rw [evalSG_last, evalGateVal_testBit, evalGateVal_testBit]
      cases g with
      | not a =>
        simp only [readsSG] at hg_un
        dsimp only []
        rw [ih hwf' hunused' a hg_wf hg_un]
      | and a b =>
        rcases hg_wf with ⟨hab, hbg⟩
        simp only [readsSG, not_or] at hg_un
        dsimp only []
        rw [ih hwf' hunused' a (by omega) hg_un.1, ih hwf' hunused' b hbg hg_un.2]
      | or a b =>
        rcases hg_wf with ⟨hab, hbg⟩
        simp only [readsSG, not_or] at hg_un
        dsimp only []
        rw [ih hwf' hunused' a (by omega) hg_un.1, ih hwf' hunused' b hbg hg_un.2]

lemma remove_unused_gate (gs : List SG) (hwf : WF gs)
    (hout : (evalSG gs).getD (4 + gs.length - 1) 0 = T4)
    (k : Nat) (hk : k + 1 < gs.length)
    (hunused : ∀ m, k < m → m < gs.length → ¬ readsSG (4 + k) (gs.getD m (.not 0))) :
    ∃ gs' : List SG, gs'.length < gs.length ∧ Computes gs' := by
  let shift (i : Nat) : Nat := if 4 + k < i then i - 1 else i
  let shiftSG : SG → SG
    | .not a => .not (shift a)
    | .and a b => .and (shift a) (shift b)
    | .or a b => .or (shift a) (shift b)
  let pref := gs.take k
  let suff := gs.drop (k + 1)
  have hpref_len : pref.length = k := by simp [pref, Nat.min_eq_left (by omega : k ≤ gs.length)]
  have hgs_eq : gs = pref ++ [gs.getD k (.not 0)] ++ suff := by
    have h1 := (List.take_append_drop k gs).symm
    have h2 : gs.drop k = gs[k]'(by omega) :: gs.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
    have hgk : gs.getD k (.not 0) = gs[k]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [h2] at h1; rw [hgk]
    simpa [pref, suff, List.append_assoc] using h1
  have hext : ∀ (t : List SG),
      WF (pref ++ [gs.getD k (.not 0)] ++ t) →
      (∀ m < t.length, ¬ readsSG (4 + k) (t.getD m (.not 0))) →
      WF (pref ++ t.map shiftSG) ∧
      ∀ i < 4 + (pref ++ [gs.getD k (.not 0)] ++ t).length, i ≠ 4 + k →
        (evalSG (pref ++ t.map shiftSG)).getD (shift i) 0 =
        (evalSG (pref ++ [gs.getD k (.not 0)] ++ t)).getD i 0 := by
    intro t
    induction t using List.reverseRecOn with
    | nil =>
      intro _ _
      simp only [List.map_nil, List.append_nil]
      refine ⟨WF_take gs hwf k, fun i hi hne => ?_⟩
      simp only [List.length_append, List.length_singleton, hpref_len] at hi
      have hlt : i < 4 + k := by omega
      have hsh : shift i = i := by simp [shift]; omega
      rw [hsh, evalSG_prefix pref _ i (by omega)]
    | append_singleton t g iht =>
      intro hwf_t hun_t
      set L1 := pref ++ [gs.getD k (.not 0)] ++ t
      set L2 := pref ++ t.map shiftSG
      have hwf_pre : WF L1 := by
        have := WF_take (L1 ++ [g]) (by simpa [L1, List.append_assoc] using hwf_t) L1.length
        simpa using this
      have hun_pre : ∀ m < t.length, ¬ readsSG (4 + k) (t.getD m (.not 0)) := by
        intro m hm
        have h := hun_t m (by simp; omega)
        rwa [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hm, ← List.getD_eq_getElem _ _ hm] at h
      have hgun : ¬ readsSG (4 + k) g := by
        have h := hun_t t.length (by simp)
        simpa [List.getD_eq_getElem _ _ (by simp : t.length < (t ++ [g]).length)] using h
      obtain ⟨hwf2, hev2⟩ := iht hwf_pre hun_pre
      have hlen12 : L1.length = L2.length + 1 := by simp [L1, L2]; omega
      have hg_wf : gateWF (4 + L1.length) g := by
        have h := hwf_t L1.length (by simp [L1, List.append_assoc])
        have hidx : (pref ++ [gs.getD k (.not 0)] ++ (t ++ [g])).getD L1.length (.not 0) = g := by
          have : pref ++ [gs.getD k (.not 0)] ++ (t ++ [g]) = L1 ++ [g] := by simp [L1, List.append_assoc]
          rw [this, getD_append_singleton]; simp
        rwa [hidx] at h
      have hsh_lt : ∀ x, x < 4 + L1.length → x ≠ 4 + k → shift x < 4 + L2.length := by
        intro x hx hne
        have hL2k : k ≤ L2.length := by simp [L2, hpref_len]
        simp only [shift]; split_ifs <;> omega
      have hsh_mono : ∀ a b, a < b → a ≠ 4 + k → b ≠ 4 + k → shift a < shift b := by
        intro a b hab ha hb; simp only [shift]; split_ifs <;> omega
      have hsg_wf : gateWF (4 + L2.length) (shiftSG g) := by
        cases g with
        | not a =>
          simp only [readsSG] at hgun
          exact hsh_lt a hg_wf hgun
        | and a b =>
          rcases hg_wf with ⟨hab, hbg⟩
          simp only [readsSG, not_or] at hgun
          exact ⟨hsh_mono a b hab hgun.1 hgun.2, hsh_lt b hbg hgun.2⟩
        | or a b =>
          rcases hg_wf with ⟨hab, hbg⟩
          simp only [readsSG, not_or] at hgun
          exact ⟨hsh_mono a b hab hgun.1 hgun.2, hsh_lt b hbg hgun.2⟩
      have hcat1 : pref ++ [gs.getD k (.not 0)] ++ (t ++ [g]) = L1 ++ [g] := by simp [L1, List.append_assoc]
      have hcat2 : pref ++ (t ++ [g]).map shiftSG = L2 ++ [shiftSG g] := by simp [L2, List.append_assoc]
      rw [hcat1, hcat2]
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < L2.length
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
          exact hwf2 j hlt
        · have heq : j = L2.length := by omega
          subst heq
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
          simpa using hsg_wf
      · intro i hi hne
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < 4 + L1.length
        · rw [evalSG_prefix L2 _ (shift i) (hsh_lt i hlt hne), evalSG_prefix L1 g i hlt]
          exact hev2 i hlt hne
        · have heq : i = 4 + L1.length := by omega
          subst heq
          have hL1gt : 4 + k < 4 + L1.length := by simp [L1, hpref_len]
          have hsh_last : shift (4 + L1.length) = 4 + L2.length := by simp only [shift, hL1gt, ↓reduceIte]; omega
          rw [hsh_last, evalSG_last L2 (shiftSG g), evalSG_last L1 g]
          cases g with
          | not a =>
            simp only [readsSG] at hgun; simp only [shiftSG, evalGateVal]
            rw [hev2 a hg_wf hgun]
          | and a b =>
            rcases hg_wf with ⟨hab, hbg⟩
            simp only [readsSG, not_or] at hgun; simp only [shiftSG, evalGateVal]
            rw [hev2 a (by omega) hgun.1, hev2 b hbg hgun.2]
          | or a b =>
            rcases hg_wf with ⟨hab, hbg⟩
            simp only [readsSG, not_or] at hgun; simp only [shiftSG, evalGateVal]
            rw [hev2 a (by omega) hgun.1, hev2 b hbg hgun.2]
  have hsuff_un : ∀ m < suff.length, ¬ readsSG (4 + k) (suff.getD m (.not 0)) := by
    intro m hm
    have h := hunused (k + 1 + m) (by omega) (by simp [suff] at hm; omega)
    have hget : suff.getD m (.not 0) = gs.getD (k + 1 + m) (.not 0) := by
      rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ (by simp [suff] at hm; omega)]
      simp [suff]
    rwa [hget]
  obtain ⟨hwf', hev'⟩ := hext suff (by rwa [← hgs_eq]) hsuff_un
  let gs' := pref ++ suff.map shiftSG
  have hlen' : gs'.length = gs.length - 1 := by simp [gs', pref, suff, hpref_len]; omega
  have hlast_gt : 4 + k < 4 + gs.length - 1 := by omega
  have hsh_out : shift (4 + gs.length - 1) = 4 + gs'.length - 1 := by simp only [shift, hlast_gt, ↓reduceIte]; omega
  refine ⟨gs', by omega, hwf', ⟨4 + gs'.length - 1, by omega, ?_⟩⟩
  rw [← hsh_out]
  have hlen_gs : (pref ++ [gs.getD k (.not 0)] ++ suff).length = gs.length := congrArg List.length hgs_eq.symm
  have := hev' (4 + gs.length - 1) (by omega) (by omega)
  rw [← hgs_eq, hout] at this
  exact this

lemma list_getD_rev (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    ws.reverse.getD (ws.length - 1 - i) 0 = ws.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
    List.getElem_reverse (by rw [List.length_reverse]; omega),
    List.getD_eq_getElem _ _ hi]
  congr 1; omega

lemma containsVal_iff (ws : List Nat) (v : Nat) :
    containsVal ws v = true ↔ v ∈ ws := by
  induction ws with
  | nil => simp [containsVal]
  | cons x xs ih =>
    unfold containsVal
    cases h : Nat.beq x v
    · simp only [ih, List.mem_cons]
      have hne : x ≠ v := ne_of_nat_beq_false h
      constructor
      · exact Or.inr
      · rintro (rfl | hm)
        · exact False.elim (hne rfl)
        · exact hm
    · have heq : x = v := Nat.eq_of_beq_eq_true h
      subst heq
      simp

lemma checkPairWithT_sound (t va : Nat) (ws : List Nat) (vb : Nat) (hvb : vb ∈ ws)
    (h : (va &&& vb) = t ∨ (va ||| vb) = t) : checkPairWithT t va ws = true := by
  induction ws with
  | nil => cases hvb
  | cons x xs ih =>
    unfold checkPairWithT
    rcases List.mem_cons.1 hvb with rfl | hmem
    · rcases h with h1 | h2
      · rw [h1, Nat.beq_refl]
      · cases h1 : Nat.beq (va &&& vb) t
        · rw [h2, Nat.beq_refl]
        · rfl
    · cases Nat.beq (va &&& x) t
      · cases Nat.beq (va ||| x) t
        · exact ih hmem
        · rfl
      · rfl

lemma checkAnyPairT_sound_not (t va : Nat) (ws : List Nat) (hva : va ∈ ws)
    (h : (va ^^^ FULL4) = t) : checkAnyPairT t ws = true := by
  induction ws with
  | nil => cases hva
  | cons x xs ih =>
    unfold checkAnyPairT
    rcases List.mem_cons.1 hva with rfl | hmem
    · rw [h, Nat.beq_refl]
    · cases Nat.beq (x ^^^ FULL4) t
      · cases checkPairWithT t x xs
        · exact ih hmem
        · rfl
      · rfl

lemma checkAnyPairT_sound_pair (t : Nat) (ws : List Nat) (i j : Nat)
    (hi : i < j) (hj : j < ws.length)
    (h : (ws.getD i 0 &&& ws.getD j 0) = t ∨ (ws.getD i 0 ||| ws.getD j 0) = t) :
    checkAnyPairT t ws = true := by
  induction ws generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    unfold checkAnyPairT
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := by simpa using hj
        have hmem : xs.getD j' 0 ∈ xs := by
          rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        have hpw := checkPairWithT_sound t x xs (xs.getD j' 0) hmem (by simpa using h)
        cases Nat.beq (x ^^^ FULL4) t
        · rw [hpw]
        · rfl
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hrec := ih i' j' (by omega) (by simpa using hj) (by simpa using h)
        cases Nat.beq (x ^^^ FULL4) t
        · cases checkPairWithT t x xs
          · exact hrec
          · rfl
        · rfl

lemma bitTest_shift_eq_zero_iff (need k : Nat) :
    Nat.beq (need &&& (1 <<< k)) 0 = !(need.testBit k) := by
  cases ht : need.testBit k
  · have hz : need &&& (1 <<< k) = 0 := by
      apply Nat.eq_of_testBit_eq; intro m
      by_cases hm : m = k
      · subst hm; simp [Nat.testBit_land, ht]
      · simp only [Nat.testBit_land, Nat.testBit_shiftLeft, Nat.zero_testBit, Bool.and_eq_false_iff]
        by_cases hge : k ≤ m
        · right
          simp only [hge, decide_true, Bool.true_and]
          cases h1 : (1 : Nat).testBit (m - k)
          · simp [h1]
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1; omega
        · right; simp [hge]
    rw [hz]; rfl
  · have hnz : need &&& (1 <<< k) ≠ 0 := by
      intro hz; have := congrArg (fun n => n.testBit k) hz
      simp [Nat.testBit_land, Nat.testBit_shiftLeft, ht] at this
    rw [nat_beq_false_of_ne hnz]; rfl

lemma findNeeded1_spec (need : Nat) (ws : List Nat) (k : Nat) (hk : k + 1 = ws.length)
    (idx : Nat) (hidx : idx ≤ k) (hset : need.testBit idx = true)
    (honly : ∀ j ≤ k, need.testBit j = true → j = idx) :
    findNeeded1 need ws k = ws.getD (k - idx) 0 := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    unfold findNeeded1
    rw [bitTest_shift_eq_zero_iff]
    by_cases heq : k = idx
    · subst heq; rw [hset]; simp
    · have hkf : need.testBit k = false := by
        cases htk : need.testBit k
        · rfl
        · exact False.elim (heq (honly k (le_refl _) htk))
      rw [hkf]
      have hkpos : 1 ≤ k := by omega
      have hsub : k - idx = (k - 1 - idx) + 1 := by omega
      rw [hsub]
      simp only [List.getD_cons_succ]
      exact ih (k - 1) (by simp at hk; omega) (by omega) (fun j hj => honly j (by omega))

lemma findNeeded2T_spec (t need : Nat) (ws : List Nat) (k : Nat) (hk : k + 1 = ws.length)
    (a b : Nat) (hab : a < b) (hb : b ≤ k)
    (hsa : need.testBit a = true) (hsb : need.testBit b = true)
    (honly : ∀ j ≤ k, need.testBit j = true → j = a ∨ j = b)
    (hblt : ws.getD (k - b) 0 < 1024)
    (hres : (ws.getD (k - b) 0 &&& ws.getD (k - a) 0) = t ∨
            (ws.getD (k - b) 0 ||| ws.getD (k - a) 0) = t) :
    findNeeded2T t need ws k 1024 = true := by
  have hfound : ∀ (ws' : List Nat) (k' : Nat), k' + 1 = ws'.length →
      ∀ (a' : Nat), a' ≤ k' → need.testBit a' = true →
      (∀ j ≤ k', need.testBit j = true → j = a') →
      ∀ (fv : Nat), fv < 1024 →
      ((fv &&& ws'.getD (k' - a') 0) = t ∨ (fv ||| ws'.getD (k' - a') 0) = t) →
      findNeeded2T t need ws' k' fv = true := by
    intro ws'
    induction ws' with
    | nil => intro k' hk'; simp at hk'
    | cons x xs ih =>
      intro k' hk' a' ha' hsa' honly' fv hfv hmatch
      unfold findNeeded2T
      rw [bitTest_shift_eq_zero_iff]
      by_cases heq : k' = a'
      · subst heq
        rw [hsa']
        have hne : Nat.beq fv 1024 = false := nat_beq_false_of_ne (by omega)
        rw [hne]
        simp only [Nat.sub_self, List.getD_cons_zero] at hmatch
        rcases hmatch with h1 | h2
        · rw [h1, Nat.beq_refl]; rfl
        · cases Nat.beq (fv &&& x) t
          · rw [h2, Nat.beq_refl]; rfl
          · rfl
      · have hkf : need.testBit k' = false := by
          cases htk : need.testBit k'
          · rfl
          · exact False.elim (heq (honly' k' (le_refl _) htk))
        rw [hkf]
        have hsub : k' - a' = (k' - 1 - a') + 1 := by omega
        rw [hsub, List.getD_cons_succ] at hmatch
        exact ih (k' - 1) (by simp at hk'; omega) a' (by omega) hsa'
          (fun j hj => honly' j (by omega)) fv hfv hmatch
  induction ws generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    unfold findNeeded2T
    rw [bitTest_shift_eq_zero_iff]
    by_cases heq : k = b
    · subst k
      rw [hsb]
      simp only [Nat.beq_refl, Nat.sub_self, List.getD_cons_zero] at hblt hres ⊢
      have hsub : b - a = (b - 1 - a) + 1 := by omega
      rw [hsub, List.getD_cons_succ] at hres
      exact hfound xs (b - 1) (by simp at hk; omega) a (by omega) hsa
        (fun j hj ht => by rcases honly j (by omega) ht with rfl | rfl <;> [rfl; omega])
        x hblt hres
    · have hkf : need.testBit k = false := by
        cases htk : need.testBit k
        · rfl
        · rcases honly k (le_refl _) htk with h1 | h2 <;> omega
      rw [hkf]
      have hsb1 : k - b = (k - 1 - b) + 1 := by omega
      have hsa1 : k - a = (k - 1 - a) + 1 := by omega
      rw [hsb1, List.getD_cons_succ] at hblt hres
      rw [hsa1, List.getD_cons_succ] at hres
      exact ih (k - 1) (by simp at hk; omega) (by omega)
        (fun j hj => honly j (by omega)) hblt hres

lemma inBand_eq (lo hiComp val : Nat) :
    inBand lo hiComp val = (Nat.beq (val &&& lo) lo && Nat.beq (val &&& hiComp) 0) := by
  unfold inBand
  rw [st_eq]
  cases Nat.beq (val &&& lo) lo <;> rfl

lemma checkPairWithBand_sound (lo hiComp va : Nat) (ws : List Nat) (vb : Nat) (hvb : vb ∈ ws)
    (h : inBand lo hiComp (va &&& vb) = true ∨ inBand lo hiComp (va ||| vb) = true) :
    checkPairWithBand lo hiComp va ws = true := by
  induction ws with
  | nil => cases hvb
  | cons x xs ih =>
    unfold checkPairWithBand
    rcases List.mem_cons.1 hvb with rfl | hmem
    · rcases h with h1 | h2
      · rw [h1]
      · cases inBand lo hiComp (va &&& vb)
        · rw [h2]
        · rfl
    · cases inBand lo hiComp (va &&& x)
      · cases inBand lo hiComp (va ||| x)
        · exact ih hmem
        · rfl
      · rfl

lemma checkAnyPairBand_sound_not (lo hiComp va : Nat) (ws : List Nat) (hva : va ∈ ws)
    (h : inBand lo hiComp (va ^^^ FULL4) = true) : checkAnyPairBand lo hiComp ws = true := by
  induction ws with
  | nil => cases hva
  | cons x xs ih =>
    unfold checkAnyPairBand
    rcases List.mem_cons.1 hva with rfl | hmem
    · rw [h]
    · cases inBand lo hiComp (x ^^^ FULL4)
      · cases checkPairWithBand lo hiComp x xs
        · exact ih hmem
        · rfl
      · rfl

lemma checkAnyPairBand_sound_pair (lo hiComp : Nat) (ws : List Nat) (i j : Nat)
    (hi : i < j) (hj : j < ws.length)
    (h : inBand lo hiComp (ws.getD i 0 &&& ws.getD j 0) = true ∨
         inBand lo hiComp (ws.getD i 0 ||| ws.getD j 0) = true) :
    checkAnyPairBand lo hiComp ws = true := by
  induction ws generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    unfold checkAnyPairBand
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := by simpa using hj
        have hmem : xs.getD j' 0 ∈ xs := by
          rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        have hpw := checkPairWithBand_sound lo hiComp x xs (xs.getD j' 0) hmem (by simpa using h)
        cases inBand lo hiComp (x ^^^ FULL4)
        · rw [hpw]
        · rfl
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hrec := ih i' j' (by omega) (by simpa using hj) (by simpa using h)
        cases inBand lo hiComp (x ^^^ FULL4)
        · cases checkPairWithBand lo hiComp x xs
          · exact hrec
          · rfl
        · rfl

lemma findNeeded2Band_spec (lo hiComp need : Nat) (ws : List Nat) (k : Nat) (hk : k + 1 = ws.length)
    (a b : Nat) (hab : a < b) (hb : b ≤ k)
    (hsa : need.testBit a = true) (hsb : need.testBit b = true)
    (honly : ∀ j ≤ k, need.testBit j = true → j = a ∨ j = b)
    (hblt : ws.getD (k - b) 0 < 1024)
    (hres : inBand lo hiComp (ws.getD (k - b) 0 &&& ws.getD (k - a) 0) = true ∨
            inBand lo hiComp (ws.getD (k - b) 0 ||| ws.getD (k - a) 0) = true) :
    findNeeded2Band lo hiComp need ws k 1024 = true := by
  have hfound : ∀ (ws' : List Nat) (k' : Nat), k' + 1 = ws'.length →
      ∀ (a' : Nat), a' ≤ k' → need.testBit a' = true →
      (∀ j ≤ k', need.testBit j = true → j = a') →
      ∀ (fv : Nat), fv < 1024 →
      (inBand lo hiComp (fv &&& ws'.getD (k' - a') 0) = true ∨
       inBand lo hiComp (fv ||| ws'.getD (k' - a') 0) = true) →
      findNeeded2Band lo hiComp need ws' k' fv = true := by
    intro ws'
    induction ws' with
    | nil => intro k' hk'; simp at hk'
    | cons x xs ih =>
      intro k' hk' a' ha' hsa' honly' fv hfv hmatch
      unfold findNeeded2Band
      rw [bitTest_shift_eq_zero_iff]
      by_cases heq : k' = a'
      · subst heq
        rw [hsa']
        have hne : Nat.beq fv 1024 = false := nat_beq_false_of_ne (by omega)
        rw [hne]
        simp only [Nat.sub_self, List.getD_cons_zero] at hmatch
        rcases hmatch with h1 | h2
        · rw [h1]; rfl
        · cases inBand lo hiComp (fv &&& x)
          · rw [h2]; rfl
          · rfl
      · have hkf : need.testBit k' = false := by
          cases htk : need.testBit k'
          · rfl
          · exact False.elim (heq (honly' k' (le_refl _) htk))
        rw [hkf]
        have hsub : k' - a' = (k' - 1 - a') + 1 := by omega
        rw [hsub, List.getD_cons_succ] at hmatch
        exact ih (k' - 1) (by simp at hk'; omega) a' (by omega) hsa'
          (fun j hj => honly' j (by omega)) fv hfv hmatch
  induction ws generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    unfold findNeeded2Band
    rw [bitTest_shift_eq_zero_iff]
    by_cases heq : k = b
    · subst k
      rw [hsb]
      simp only [Nat.beq_refl, Nat.sub_self, List.getD_cons_zero] at hblt hres ⊢
      have hsub : b - a = (b - 1 - a) + 1 := by omega
      rw [hsub, List.getD_cons_succ] at hres
      exact hfound xs (b - 1) (by simp at hk; omega) a (by omega) hsa
        (fun j hj ht => by rcases honly j (by omega) ht with rfl | rfl <;> [rfl; omega])
        x hblt hres
    · have hkf : need.testBit k = false := by
        cases htk : need.testBit k
        · rfl
        · rcases honly k (le_refl _) htk with h1 | h2 <;> omega
      rw [hkf]
      have hsb1 : k - b = (k - 1 - b) + 1 := by omega
      have hsa1 : k - a = (k - 1 - a) + 1 := by omega
      rw [hsb1, List.getD_cons_succ] at hblt hres
      rw [hsa1, List.getD_cons_succ] at hres
      exact ih (k - 1) (by simp at hk; omega) (by omega)
        (fun j hj => honly j (by omega)) hblt hres

lemma pop9_one_subset (n : Nat) (hn : n < 512) (a : Nat) (ha : a < 9)
    (hsub : ∀ j < 9, n.testBit j = true → j = a) :
    pop9 n ≤ 1 ∧ (pop9 n = 1 → n.testBit a = true) := by
  have hsum := pop9_sum ⟨n, hn⟩
  dsimp only [] at hsum
  have hf : ∀ c < 9, c ≠ a → n.testBit c = false := fun c hc hne => by
    cases ht : n.testBit c
    · rfl
    · exact absurd (hsub c hc ht) hne
  have hterm : ∀ c < 9, (if n.testBit c = true then 1 else 0) =
      if c = a then (if n.testBit a = true then 1 else 0) else 0 := fun c hc => by
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, hf c hc hca]
  rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega),
    hterm 8 (by omega), sum9_ite a _ ha] at hsum
  cases hta : n.testBit a <;> simp [hta] at hsum ⊢ <;> omega

lemma pop9_two_subset (n : Nat) (hn : n < 512) (a b : Nat) (hab : a < b) (hb : b < 9)
    (hsub : ∀ j < 9, n.testBit j = true → j = a ∨ j = b) :
    pop9 n ≤ 2 ∧
    (pop9 n = 2 → n.testBit a = true ∧ n.testBit b = true) ∧
    (pop9 n = 1 → (n.testBit a = true ∧ n.testBit b = false) ∨ (n.testBit b = true ∧ n.testBit a = false)) := by
  have hsum := pop9_sum ⟨n, hn⟩
  dsimp only [] at hsum
  have hf : ∀ c < 9, c ≠ a → c ≠ b → n.testBit c = false := by
    intro c hc hca hcb
    cases ht : n.testBit c
    · rfl
    · rcases hsub c hc ht with rfl | rfl <;> contradiction
  have hterm : ∀ c < 9, (if n.testBit c = true then 1 else 0) =
      (if c = a then (if n.testBit a = true then 1 else 0) else 0) +
      (if c = b then (if n.testBit b = true then 1 else 0) else 0) := by
    intro c hc
    by_cases hca : c = a
    · subst hca; have : c ≠ b := by omega
      simp [this]
    · by_cases hcb : c = b
      · subst hcb; simp [hca]
      · simp [hca, hcb, hf c hc hca hcb]
  rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega),
    hterm 8 (by omega)] at hsum
  have hsa := sum9_ite a (if n.testBit a = true then 1 else 0) (by omega)
  have hsb := sum9_ite b (if n.testBit b = true then 1 else 0) hb
  have hcount : pop9 n = (if n.testBit a = true then 1 else 0) + (if n.testBit b = true then 1 else 0) := by omega
  cases hta : n.testBit a <;> cases htb : n.testBit b <;> simp [hta, htb] at hcount ⊢ <;> omega

lemma canReach1T_sound (t nw : Nat) (hnw1 : 1 ≤ nw) (hnw9 : nw ≤ 9)
    (wsFwd : List Nat) (hws_len : wsFwd.length = nw) (hws_lt : ∀ i, wsFwd.getD i 0 < 1024)
    (need : Nat) (hneed_lt : need < 512)
    (g : SG) (hg_wf : gateWF nw g)
    (hcov : ∀ j < 9, need.testBit j = true → readsSG j g)
    (ht : evalGateVal wsFwd g = t) :
    canReach1T t nw wsFwd.reverse need = true := by
  unfold canReach1T
  rw [st_eq]
  have hrev_len : wsFwd.reverse.length = nw := by rw [List.length_reverse, hws_len]
  have hrev_get : ∀ i < nw, wsFwd.reverse.getD (nw - 1 - i) 0 = wsFwd.getD i 0 := by
    intro i hi; simpa [hws_len] using list_getD_rev wsFwd i (by omega)
  have hrev_mem : ∀ i < nw, wsFwd.getD i 0 ∈ wsFwd.reverse := by
    intro i hi
    rw [List.mem_reverse, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega)
  cases g with
  | not a =>
    have ha : a < nw := hg_wf
    obtain ⟨hle1, h1t⟩ := pop9_one_subset need hneed_lt a (by omega) (fun j hj ht => (hcov j hj ht).symm)
    by_cases h0 : pop9 need = 0
    · rw [h0]; simp only [Nat.beq]
      exact checkAnyPairT_sound_not t (wsFwd.getD a 0) wsFwd.reverse (hrev_mem a ha) ht
    · have h1 : pop9 need = 1 := by omega
      rw [h1]; simp only [Nat.beq, st_eq]
      have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) a (by omega) (h1t h1)
        (fun j hj ht => (hcov j (by omega) ht).symm)
      rw [hfn, hrev_get a ha]
      simp only [evalGateVal] at ht
      rw [ht, Nat.beq_refl]
  | and a b =>
    rcases hg_wf with ⟨hab, hbnw⟩
    obtain ⟨hle2, h2t, h1t⟩ := pop9_two_subset need hneed_lt a b hab (by omega)
      (fun j hj ht => by rcases hcov j hj ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
    by_cases h2 : pop9 need = 2
    · rw [h2]; simp only [Nat.beq]
      obtain ⟨hta, htb⟩ := h2t h2
      apply findNeeded2T_spec t need wsFwd.reverse (nw - 1) (by omega) a b hab (by omega) hta htb
        (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
      · rw [hrev_get b hbnw]; exact hws_lt b
      · rw [hrev_get b hbnw, hrev_get a (by omega), Nat.and_comm]
        exact Or.inl ht
    · by_cases h1 : pop9 need = 1
      · rw [h1]; simp only [Nat.beq, st_eq]
        rcases h1t h1 with ⟨hta, htb⟩ | ⟨htb, hta⟩
        · have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) a (by omega) hta
            (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl; rfl; rw [htb] at ht; cases ht)
          rw [hfn, hrev_get a (by omega)]
          cases Nat.beq (wsFwd.getD a 0 ^^^ FULL4) t
          · exact checkPairWithT_sound t (wsFwd.getD a 0) wsFwd.reverse (wsFwd.getD b 0) (hrev_mem b hbnw) (Or.inl ht)
          · rfl
        · have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) b (by omega) htb
            (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl; rw [hta] at ht; cases ht; rfl)
          rw [hfn, hrev_get b hbnw]
          cases Nat.beq (wsFwd.getD b 0 ^^^ FULL4) t
          · exact checkPairWithT_sound t (wsFwd.getD b 0) wsFwd.reverse (wsFwd.getD a 0) (hrev_mem a (by omega))
              (Or.inl (by rw [Nat.and_comm]; exact ht))
          · rfl
      · have h0 : pop9 need = 0 := by omega
        rw [h0]; simp only [Nat.beq]
        apply checkAnyPairT_sound_pair t wsFwd.reverse (nw - 1 - b) (nw - 1 - a) (by omega) (by omega)
        rw [hrev_get b hbnw, hrev_get a (by omega), Nat.and_comm]
        exact Or.inl ht
  | or a b =>
    rcases hg_wf with ⟨hab, hbnw⟩
    obtain ⟨hle2, h2t, h1t⟩ := pop9_two_subset need hneed_lt a b hab (by omega)
      (fun j hj ht => by rcases hcov j hj ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
    by_cases h2 : pop9 need = 2
    · rw [h2]; simp only [Nat.beq]
      obtain ⟨hta, htb⟩ := h2t h2
      apply findNeeded2T_spec t need wsFwd.reverse (nw - 1) (by omega) a b hab (by omega) hta htb
        (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
      · rw [hrev_get b hbnw]; exact hws_lt b
      · rw [hrev_get b hbnw, hrev_get a (by omega), Nat.or_comm]
        exact Or.inr ht
    · by_cases h1 : pop9 need = 1
      · rw [h1]; simp only [Nat.beq, st_eq]
        rcases h1t h1 with ⟨hta, htb⟩ | ⟨htb, hta⟩
        · have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) a (by omega) hta
            (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl; rfl; rw [htb] at ht; cases ht)
          rw [hfn, hrev_get a (by omega)]
          cases Nat.beq (wsFwd.getD a 0 ^^^ FULL4) t
          · exact checkPairWithT_sound t (wsFwd.getD a 0) wsFwd.reverse (wsFwd.getD b 0) (hrev_mem b hbnw) (Or.inr ht)
          · rfl
        · have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) b (by omega) htb
            (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl; rw [hta] at ht; cases ht; rfl)
          rw [hfn, hrev_get b hbnw]
          cases Nat.beq (wsFwd.getD b 0 ^^^ FULL4) t
          · exact checkPairWithT_sound t (wsFwd.getD b 0) wsFwd.reverse (wsFwd.getD a 0) (hrev_mem a (by omega))
              (Or.inr (by rw [Nat.or_comm]; exact ht))
          · rfl
      · have h0 : pop9 need = 0 := by omega
        rw [h0]; simp only [Nat.beq]
        apply checkAnyPairT_sound_pair t wsFwd.reverse (nw - 1 - b) (nw - 1 - a) (by omega) (by omega)
        rw [hrev_get b hbnw, hrev_get a (by omega), Nat.or_comm]
        exact Or.inr ht

lemma canReach1Band_sound (lo hiComp nw : Nat) (hnw1 : 1 ≤ nw) (hnw9 : nw ≤ 9)
    (wsFwd : List Nat) (hws_len : wsFwd.length = nw) (hws_lt : ∀ i, wsFwd.getD i 0 < 1024)
    (need : Nat) (hneed_lt : need < 512)
    (g : SG) (hg_wf : gateWF nw g)
    (hcov : ∀ j < 9, need.testBit j = true → readsSG j g)
    (hb : inBand lo hiComp (evalGateVal wsFwd g) = true) :
    canReach1Band lo hiComp nw wsFwd.reverse need = true := by
  unfold canReach1Band
  rw [st_eq]
  have hrev_len : wsFwd.reverse.length = nw := by rw [List.length_reverse, hws_len]
  have hrev_get : ∀ i < nw, wsFwd.reverse.getD (nw - 1 - i) 0 = wsFwd.getD i 0 := by
    intro i hi; simpa [hws_len] using list_getD_rev wsFwd i (by omega)
  have hrev_mem : ∀ i < nw, wsFwd.getD i 0 ∈ wsFwd.reverse := by
    intro i hi
    rw [List.mem_reverse, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega)
  cases g with
  | not a =>
    have ha : a < nw := hg_wf
    obtain ⟨hle1, h1t⟩ := pop9_one_subset need hneed_lt a (by omega) (fun j hj ht => (hcov j hj ht).symm)
    by_cases h0 : pop9 need = 0
    · rw [h0]; simp only [Nat.beq]
      exact checkAnyPairBand_sound_not lo hiComp (wsFwd.getD a 0) wsFwd.reverse (hrev_mem a ha) hb
    · have h1 : pop9 need = 1 := by omega
      rw [h1]; simp only [Nat.beq, st_eq]
      have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) a (by omega) (h1t h1)
        (fun j hj ht => (hcov j (by omega) ht).symm)
      rw [hfn, hrev_get a ha]
      simp only [evalGateVal] at hb
      rw [hb]
  | and a b =>
    rcases hg_wf with ⟨hab, hbnw⟩
    obtain ⟨hle2, h2t, h1t⟩ := pop9_two_subset need hneed_lt a b hab (by omega)
      (fun j hj ht => by rcases hcov j hj ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
    by_cases h2 : pop9 need = 2
    · rw [h2]; simp only [Nat.beq]
      obtain ⟨hta, htb⟩ := h2t h2
      apply findNeeded2Band_spec lo hiComp need wsFwd.reverse (nw - 1) (by omega) a b hab (by omega) hta htb
        (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
      · rw [hrev_get b hbnw]; exact hws_lt b
      · rw [hrev_get b hbnw, hrev_get a (by omega), Nat.and_comm]
        exact Or.inl hb
    · by_cases h1 : pop9 need = 1
      · rw [h1]; simp only [Nat.beq, st_eq]
        rcases h1t h1 with ⟨hta, htb⟩ | ⟨htb, hta⟩
        · have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) a (by omega) hta
            (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl; rfl; rw [htb] at ht; cases ht)
          rw [hfn, hrev_get a (by omega)]
          cases inBand lo hiComp (wsFwd.getD a 0 ^^^ FULL4)
          · exact checkPairWithBand_sound lo hiComp (wsFwd.getD a 0) wsFwd.reverse (wsFwd.getD b 0) (hrev_mem b hbnw) (Or.inl hb)
          · rfl
        · have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) b (by omega) htb
            (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl; rw [hta] at ht; cases ht; rfl)
          rw [hfn, hrev_get b hbnw]
          cases inBand lo hiComp (wsFwd.getD b 0 ^^^ FULL4)
          · exact checkPairWithBand_sound lo hiComp (wsFwd.getD b 0) wsFwd.reverse (wsFwd.getD a 0) (hrev_mem a (by omega))
              (Or.inl (by rw [Nat.and_comm]; exact hb))
          · rfl
      · have h0 : pop9 need = 0 := by omega
        rw [h0]; simp only [Nat.beq]
        apply checkAnyPairBand_sound_pair lo hiComp wsFwd.reverse (nw - 1 - b) (nw - 1 - a) (by omega) (by omega)
        rw [hrev_get b hbnw, hrev_get a (by omega), Nat.and_comm]
        exact Or.inl hb
  | or a b =>
    rcases hg_wf with ⟨hab, hbnw⟩
    obtain ⟨hle2, h2t, h1t⟩ := pop9_two_subset need hneed_lt a b hab (by omega)
      (fun j hj ht => by rcases hcov j hj ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
    by_cases h2 : pop9 need = 2
    · rw [h2]; simp only [Nat.beq]
      obtain ⟨hta, htb⟩ := h2t h2
      apply findNeeded2Band_spec lo hiComp need wsFwd.reverse (nw - 1) (by omega) a b hab (by omega) hta htb
        (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
      · rw [hrev_get b hbnw]; exact hws_lt b
      · rw [hrev_get b hbnw, hrev_get a (by omega), Nat.or_comm]
        exact Or.inr hb
    · by_cases h1 : pop9 need = 1
      · rw [h1]; simp only [Nat.beq, st_eq]
        rcases h1t h1 with ⟨hta, htb⟩ | ⟨htb, hta⟩
        · have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) a (by omega) hta
            (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl; rfl; rw [htb] at ht; cases ht)
          rw [hfn, hrev_get a (by omega)]
          cases inBand lo hiComp (wsFwd.getD a 0 ^^^ FULL4)
          · exact checkPairWithBand_sound lo hiComp (wsFwd.getD a 0) wsFwd.reverse (wsFwd.getD b 0) (hrev_mem b hbnw) (Or.inr hb)
          · rfl
        · have hfn := findNeeded1_spec need wsFwd.reverse (nw - 1) (by omega) b (by omega) htb
            (fun j hj ht => by rcases hcov j (by omega) ht with rfl | rfl; rw [hta] at ht; cases ht; rfl)
          rw [hfn, hrev_get b hbnw]
          cases inBand lo hiComp (wsFwd.getD b 0 ^^^ FULL4)
          · exact checkPairWithBand_sound lo hiComp (wsFwd.getD b 0) wsFwd.reverse (wsFwd.getD a 0) (hrev_mem a (by omega))
              (Or.inr (by rw [Nat.or_comm]; exact hb))
          · rfl
      · have h0 : pop9 need = 0 := by omega
        rw [h0]; simp only [Nat.beq]
        apply checkAnyPairBand_sound_pair lo hiComp wsFwd.reverse (nw - 1 - b) (nw - 1 - a) (by omega) (by omega)
        rw [hrev_get b hbnw, hrev_get a (by omega), Nat.or_comm]
        exact Or.inr hb

lemma checkRem2WithK_sound (nw : Nat) (ws : List Nat) (need : Nat)
    (l : List Nat) (k : Nat) (hk : k + 1 = l.length) (a : Nat) (ha : a ≤ k)
    (hor : (l.getD (k - a) 0 &&& NT4 = 0 ∧ canReach1Band (T4 ^^^ l.getD (k - a) 0) NT4 nw ws (clearBit need a) = true) ∨
           (l.getD (k - a) 0 &&& T4 = T4 ∧ canReach1Band T4 (l.getD (k - a) 0 ^^^ T4) nw ws (clearBit need a) = true)) :
    checkRem2WithK nw ws need l k = true := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    dsimp [checkRem2WithK]
    by_cases heq : k = a
    · subst k
      simp only [Nat.sub_self, List.getD_cons_zero] at hor
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · cases hnt : Nat.beq (x &&& NT4) 0
        · simp [h1, h2]
        · cases hcr : canReach1Band (T4 ^^^ x) NT4 nw ws (clearBit need a)
          · simp only [h1, Nat.beq_refl, h2]
          · rfl
    · have hsub : k - a = (k - 1 - a) + 1 := by omega
      rw [hsub, List.getD_cons_succ] at hor
      have hrec := ih (k - 1) (by simp at hk; omega) (by omega) hor
      cases h1 : (match Nat.beq (x &&& NT4) 0 with | true => canReach1Band (T4 ^^^ x) NT4 nw ws (clearBit need k) | false => false)
      · cases h2 : (match Nat.beq (x &&& T4) T4 with | true => canReach1Band T4 (x ^^^ T4) nw ws (clearBit need k) | false => false)
        · exact hrec
        · rfl
      · rfl

lemma or_eq_T4_band (wk v : Nat) (hwk : wk < 1024) (hv : v < 1024) (h : wk ||| v = T4) :
    wk &&& NT4 = 0 ∧ inBand (T4 ^^^ wk) NT4 v = true := by
  have hNT4 : ∀ p : Fin 10, NT4.testBit p.val = !(T4.testBit p.val) := by intro p; fin_cases p <;> decide
  have h1 : wk &&& NT4 = 0 := by
    apply eq_of_bits10 _ _ (and_lt1024 _ _ hwk) (by decide)
    intro p
    have hp := congrArg (fun n => n.testBit p.val) h
    simp only [Nat.testBit_lor] at hp
    simp only [Nat.testBit_land, hNT4 p, Nat.zero_testBit]
    cases hw : wk.testBit p.val <;> simp [hw] at hp ⊢
    exact hp
  have h2 : v &&& (T4 ^^^ wk) = T4 ^^^ wk := by
    apply eq_of_bits10 _ _ (and_lt1024 _ _ hv) (Nat.xor_lt_two_pow (by decide : T4 < 2 ^ 10) (show wk < 2 ^ 10 by omega))
    intro p
    have hp := congrArg (fun n => n.testBit p.val) h
    simp only [Nat.testBit_lor] at hp
    simp only [Nat.testBit_land, Nat.testBit_xor]
    cases hw : wk.testBit p.val <;> cases hv' : v.testBit p.val <;> simp [hw, hv'] at hp ⊢ <;> rw [← hp] <;> rfl
  have h3 : v &&& NT4 = 0 := by
    apply eq_of_bits10 _ _ (and_lt1024 _ _ hv) (by decide)
    intro p
    have hp := congrArg (fun n => n.testBit p.val) h
    simp only [Nat.testBit_lor] at hp
    simp only [Nat.testBit_land, hNT4 p, Nat.zero_testBit]
    cases hv' : v.testBit p.val <;> simp [hv'] at hp ⊢
    exact hp
  exact ⟨h1, by rw [inBand_eq, h2, h3, Nat.beq_refl, Nat.beq_refl]; rfl⟩

lemma and_eq_T4_band (wk v : Nat) (hwk : wk < 1024) (hv : v < 1024) (h : wk &&& v = T4) :
    wk &&& T4 = T4 ∧ inBand T4 (wk ^^^ T4) v = true := by
  have h1 : wk &&& T4 = T4 := by
    apply eq_of_bits10 _ _ (and_lt1024 _ _ hwk) (by decide)
    intro p
    have hp := congrArg (fun n => n.testBit p.val) h
    simp only [Nat.testBit_land] at hp ⊢
    cases hw : wk.testBit p.val <;> simp [hw] at hp ⊢
    rw [← hp]
  have h2 : v &&& T4 = T4 := by
    apply eq_of_bits10 _ _ (and_lt1024 _ _ hv) (by decide)
    intro p
    have hp := congrArg (fun n => n.testBit p.val) h
    simp only [Nat.testBit_land] at hp ⊢
    cases hv' : v.testBit p.val <;> simp [hv'] at hp ⊢
    rw [← hp]
  have h3 : v &&& (wk ^^^ T4) = 0 := by
    apply eq_of_bits10 _ _ (and_lt1024 _ _ hv) (by decide)
    intro p
    have hp := congrArg (fun n => n.testBit p.val) h
    simp only [Nat.testBit_land] at hp
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit]
    cases hw : wk.testBit p.val <;> cases hv' : v.testBit p.val <;> simp [hw, hv'] at hp ⊢ <;> rw [← hp] <;> rfl
  exact ⟨h1, by rw [inBand_eq, h2, h3, Nat.beq_refl, Nat.beq_refl]; rfl⟩

lemma xor_full4_eq_T4 (v : Nat) (hv : v < 1024) (h : v ^^^ FULL4 = T4) : v = NT4 := by
  apply eq_of_bits10 _ _ hv (by decide)
  intro p
  have hp := congrArg (fun n => n.testBit p.val) h
  have hNT4 : ∀ q : Fin 10, NT4.testBit q.val = !(T4.testBit q.val) := by intro q; fin_cases q <;> decide
  rw [hNT4 p, ← hp, Nat.testBit_xor, full4_testBit p]
  cases v.testBit p.val <;> rfl

lemma tryVal_sound (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (nw : Nat) (ws : List Nat) (nn prevVal : Nat) (symB rp : Bool) (val : Nat)
    (h0 : val ≠ 0) (hf : val ≠ FULL4)
    (hrp : rp = false → prevVal ≤ val)
    (hfresh : val ∉ ws)
    (hsym : symB = false → val ≤ swap13 val)
    (hcont : cont (nw + 1) (val :: ws) nn val (symB || !Nat.beq (swap13 val) val) = true) :
    tryVal cont nw ws nn prevVal symB rp val = true := by
  unfold tryVal
  rw [st_eq, nat_beq_false_of_ne h0, nat_beq_false_of_ne hf]
  have hcf : containsVal ws val = false := by
    cases hc : containsVal ws val
    · rfl
    · exact False.elim (hfresh ((containsVal_iff ws val).1 hc))
  have hblt_f : ∀ x y, y ≤ x → Nat.blt x y = false := fun x y hxy => by
    cases h : Nat.blt x y
    · rfl
    · have : x < y := by simpa [Nat.blt_eq] using h
      omega
  cases rp
  · rw [hblt_f val prevVal (hrp rfl), hcf]
    cases symB
    · rw [st_eq, hblt_f (swap13 val) val (hsym rfl)]
      cases hsb : Nat.beq (swap13 val) val <;> simpa [hsb] using hcont
    · simpa using hcont
  · rw [hcf]
    cases symB
    · rw [st_eq, hblt_f (swap13 val) val (hsym rfl)]
      cases hsb : Nat.beq (swap13 val) val <;> simpa [hsb] using hcont
    · simpa using hcont

lemma tryNots_sound (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (rem nw : Nat) (ws : List Nat) (need prevVal : Nat) (symB : Bool)
    (l : List Nat) (k : Nat) (hk : k + 1 = l.length) (a : Nat) (ha : a ≤ k)
    (hpop : pop9 (clearBit need a ||| (1 <<< nw)) ≤ rem)
    (htry : tryVal cont nw ws (clearBit need a ||| (1 <<< nw)) prevVal symB (Nat.beq (a + 1) nw)
      (l.getD (k - a) 0 ^^^ FULL4) = true) :
    tryNots cont rem nw ws need prevVal symB l k = true := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    unfold tryNots
    rw [st_eq]
    by_cases heq : k = a
    · subst k
      simp only [Nat.sub_self, List.getD_cons_zero] at htry
      have hble : Nat.ble (pop9 (clearBit need a ||| (1 <<< nw))) rem = true := by
        simpa [Nat.ble_eq] using hpop
      rw [hble, htry]
    · have hsub : k - a = (k - 1 - a) + 1 := by omega
      rw [hsub, List.getD_cons_succ] at htry
      have hrec := ih (k - 1) (by simp at hk; omega) (by omega) htry
      cases Nat.ble (pop9 (clearBit need k ||| (1 <<< nw))) rem
      · exact hrec
      · cases tryVal cont nw ws (clearBit need k ||| (1 <<< nw)) prevVal symB (Nat.beq (k + 1) nw) (x ^^^ FULL4)
        · exact hrec
        · rfl

lemma tryPairsJ_sound (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (rem nw : Nat) (ws : List Nat) (prevVal : Nat) (symB : Bool) (vi ni : Nat) (iPrev : Bool)
    (l : List Nat) (k : Nat) (hk : k + 1 = l.length) (a : Nat) (ha : a ≤ k)
    (hpop : pop9 (clearBit ni a ||| (1 <<< nw)) ≤ rem)
    (htry : tryVal cont nw ws (clearBit ni a ||| (1 <<< nw)) prevVal symB iPrev (vi &&& l.getD (k - a) 0) = true ∨
            tryVal cont nw ws (clearBit ni a ||| (1 <<< nw)) prevVal symB iPrev (vi ||| l.getD (k - a) 0) = true) :
    tryPairsJ cont rem nw ws prevVal symB vi ni iPrev l k = true := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    unfold tryPairsJ
    rw [st_eq]
    by_cases heq : k = a
    · subst k
      simp only [Nat.sub_self, List.getD_cons_zero] at htry
      have hble : Nat.ble (pop9 (clearBit ni a ||| (1 <<< nw))) rem = true := by
        simpa [Nat.ble_eq] using hpop
      rw [hble]
      rcases htry with h1 | h2
      · rw [h1]
      · cases tryVal cont nw ws (clearBit ni a ||| (1 <<< nw)) prevVal symB iPrev (vi &&& x)
        · rw [h2]
        · rfl
    · have hsub : k - a = (k - 1 - a) + 1 := by omega
      rw [hsub, List.getD_cons_succ] at htry
      have hrec := ih (k - 1) (by simp at hk; omega) (by omega) htry
      cases Nat.ble (pop9 (clearBit ni k ||| (1 <<< nw))) rem
      · exact hrec
      · cases tryVal cont nw ws (clearBit ni k ||| (1 <<< nw)) prevVal symB iPrev (vi &&& x)
        · cases tryVal cont nw ws (clearBit ni k ||| (1 <<< nw)) prevVal symB iPrev (vi ||| x)
          · exact hrec
          · rfl
        · rfl

lemma tryPairsI_sound (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (rem nw : Nat) (ws : List Nat) (need prevVal : Nat) (symB : Bool)
    (l : List Nat) (k : Nat) (hk : k + 1 = l.length) (a b : Nat) (hab : a < b) (hb : b ≤ k)
    (hpop : pop9 (clearBit (clearBit need b) a ||| (1 <<< nw)) ≤ rem)
    (htry : tryVal cont nw ws (clearBit (clearBit need b) a ||| (1 <<< nw)) prevVal symB (Nat.beq (b + 1) nw)
              (l.getD (k - b) 0 &&& l.getD (k - a) 0) = true ∨
            tryVal cont nw ws (clearBit (clearBit need b) a ||| (1 <<< nw)) prevVal symB (Nat.beq (b + 1) nw)
              (l.getD (k - b) 0 ||| l.getD (k - a) 0) = true) :
    tryPairsI cont rem nw ws need prevVal symB l k = true := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    unfold tryPairsI
    rw [st_eq]
    by_cases heq : k = b
    · subst k
      simp only [Nat.sub_self, List.getD_cons_zero] at htry
      have hsub : b - a = (b - 1 - a) + 1 := by omega
      rw [hsub, List.getD_cons_succ] at htry
      have hj := tryPairsJ_sound cont rem nw ws prevVal symB x (clearBit need b) (Nat.beq (b + 1) nw)
        xs (b - 1) (by simp at hk; omega) a (by omega) hpop htry
      rw [hj]
    · have hsubb : k - b = (k - 1 - b) + 1 := by omega
      have hsuba : k - a = (k - 1 - a) + 1 := by omega
      rw [hsubb, hsuba, List.getD_cons_succ, List.getD_cons_succ] at htry
      have hrec := ih (k - 1) (by simp at hk; omega) (by omega) htry
      cases tryPairsJ cont rem nw ws prevVal symB x (clearBit need k) (Nat.beq (k + 1) nw) xs (k - 1)
      · exact hrec
      · rfl

lemma needStep_lt512 (nw need : Nat) (hnw : nw < 9) (hneed : need < 512) (g : SG) :
    needStep nw need g < 512 := by
  have h1 : (1 <<< nw) < 2 ^ 9 := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hnw
  cases g with
  | not a => exact Nat.or_lt_two_pow (show clearBit need a < 2 ^ 9 by have := clearBit_lt512 need a hneed; omega) h1
  | and a b => exact Nat.or_lt_two_pow (show clearBit (clearBit need b) a < 2 ^ 9 by have := clearBit_lt512 _ a (clearBit_lt512 need b hneed); omega) h1
  | or a b => exact Nat.or_lt_two_pow (show clearBit (clearBit need b) a < 2 ^ 9 by have := clearBit_lt512 _ a (clearBit_lt512 need b hneed); omega) h1

lemma needStep_testBit (nw need : Nat) (hnw : nw < 9) (hneed : need < 512)
    (g : SG) (hg : gateWF nw g) (j : Nat) (hj : j < 9) :
    (needStep nw need g).testBit j = true ↔ (j = nw ∨ (¬ readsSG j g ∧ need.testBit j = true)) := by
  have hsh : (1 <<< nw).testBit j = decide (j = nw) := by
    rw [Nat.testBit_shiftLeft]
    by_cases hje : j = nw
    · subst hje; simp
    · simp only [hje, decide_false]
      by_cases hge : nw ≤ j
      · simp only [hge, decide_true, Bool.true_and]
        cases h1 : (1 : Nat).testBit (j - nw)
        · rfl
        · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1; omega
      · simp [hge]
  cases g with
  | not a =>
    simp only [gateWF] at hg
    simp only [needStep, Nat.testBit_lor, hsh, readsSG, Bool.or_eq_true, decide_eq_true_eq]
    rw [clearBit_testBit ⟨need, hneed⟩ ⟨a, by omega⟩ ⟨j, hj⟩]
    by_cases hja : j = a
    · subst hja; simp
    · have hne : a ≠ j := Ne.symm hja; simp [hja, hne]; exact or_comm
  | and a b =>
    rcases hg with ⟨hab, hbnw⟩
    simp only [needStep, Nat.testBit_lor, hsh, readsSG, Bool.or_eq_true, decide_eq_true_eq]
    rw [clearBit_testBit ⟨clearBit need b, clearBit_lt512 need b hneed⟩ ⟨a, by omega⟩ ⟨j, hj⟩,
      clearBit_testBit ⟨need, hneed⟩ ⟨b, by omega⟩ ⟨j, hj⟩]
    by_cases hja : j = a
    · subst hja; simp
    · by_cases hjb : j = b
      · subst hjb; simp [hja]
      · have h1 : a ≠ j := Ne.symm hja; have h2 : b ≠ j := Ne.symm hjb
        simp [hja, hjb, h1, h2]; exact or_comm
  | or a b =>
    rcases hg with ⟨hab, hbnw⟩
    simp only [needStep, Nat.testBit_lor, hsh, readsSG, Bool.or_eq_true, decide_eq_true_eq]
    rw [clearBit_testBit ⟨clearBit need b, clearBit_lt512 need b hneed⟩ ⟨a, by omega⟩ ⟨j, hj⟩,
      clearBit_testBit ⟨need, hneed⟩ ⟨b, by omega⟩ ⟨j, hj⟩]
    by_cases hja : j = a
    · subst hja; simp
    · by_cases hjb : j = b
      · subst hjb; simp [hja]
      · have h1 : a ≠ j := Ne.symm hja; have h2 : b ≠ j := Ne.symm hjb
        simp [hja, hjb, h1, h2]; exact or_comm

lemma pop9_bound_of_allUsed (gs : List SG) (hwf : WF gs) (hs6 : gs.length ≤ 6)
    (hused_gates : ∀ k, k + 1 < gs.length → ∃ m, k < m ∧ m < gs.length ∧ readsSG (4 + k) (gs.getD m (.not 0))) :
    ∀ (rem : Nat) (d : Nat), d + rem = gs.length → 1 ≤ rem →
      ∀ (m : Nat), m < 512 →
      (∀ j < 9, m.testBit j = true → j < 4 + d) →
      (∀ j < 9, m.testBit j = true → ∃ k, d ≤ k ∧ k < gs.length ∧ readsSG j (gs.getD k (.not 0))) →
      pop9 m ≤ rem + 1 := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ r ih =>
    intro d hdr _ m hm hlt hcov
    cases r with
    | zero =>

      have hg_wf := hwf d (by omega)
      have h1cov : ∀ j < 9, m.testBit j = true → readsSG j (gs.getD d (.not 0)) := by
        intro j hj ht
        obtain ⟨k, hdk, hks, hr⟩ := hcov j hj ht
        have : k = d := by omega
        subst this; exact hr
      cases hgd : gs.getD d (.not 0) with
      | not a =>
        rw [hgd] at hg_wf h1cov; simp only [gateWF] at hg_wf
        have := (pop9_one_subset m hm a (by omega) (fun j hj ht => (h1cov j hj ht).symm)).1
        omega
      | and a b =>
        rw [hgd] at hg_wf h1cov; rcases hg_wf with ⟨hab, hbd⟩
        have := (pop9_two_subset m hm a b hab (by omega)
          (fun j hj ht => by rcases h1cov j hj ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])).1
        omega
      | or a b =>
        rw [hgd] at hg_wf h1cov; rcases hg_wf with ⟨hab, hbd⟩
        have := (pop9_two_subset m hm a b hab (by omega)
          (fun j hj ht => by rcases h1cov j hj ht with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])).1
        omega
    | succ r' =>

      set g := gs.getD d (.not 0)
      have hg_wf : gateWF (4 + d) g := hwf d (by omega)
      set m' := needStep (4 + d) m g
      have hnw9 : 4 + d < 9 := by omega
      have hm' : m' < 512 := needStep_lt512 (4 + d) m hnw9 hm g
      have hlt' : ∀ j < 9, m'.testBit j = true → j < 4 + (d + 1) := by
        intro j hj ht
        rw [needStep_testBit (4 + d) m hnw9 hm g hg_wf j hj] at ht
        rcases ht with rfl | ⟨_, hmt⟩
        · omega
        · have := hlt j hj hmt; omega
      have hcov' : ∀ j < 9, m'.testBit j = true → ∃ k, d + 1 ≤ k ∧ k < gs.length ∧ readsSG j (gs.getD k (.not 0)) := by
        intro j hj ht
        rw [needStep_testBit (4 + d) m hnw9 hm g hg_wf j hj] at ht
        rcases ht with rfl | ⟨hrg, hmt⟩
        · obtain ⟨k, hdk, hks, hr⟩ := hused_gates d (by omega)
          exact ⟨k, by omega, hks, hr⟩
        · obtain ⟨k, hdk, hks, hr⟩ := hcov j hj hmt
          have hne : k ≠ d := fun heq => by subst heq; exact hrg hr
          exact ⟨k, by omega, hks, hr⟩
      have hih := ih (d + 1) (by omega) (by omega) m' hm' hlt' hcov'
      have hclear_bit : ∀ x, x < 512 → (∀ j < 9, x.testBit j = true → j < 4 + d) →
          pop9 (x ||| (1 <<< (4 + d))) = pop9 x + 1 := by
        intro x hx hxlt
        apply or_bit_pop9 ⟨x, hx⟩ ⟨4 + d, hnw9⟩
        cases ht : x.testBit (4 + d)
        · rfl
        · have := hxlt (4 + d) hnw9 ht; omega
      cases hgd : g with
      | not a =>
        rw [hgd] at hg_wf; simp only [gateWF] at hg_wf
        have hcle := clearBit_pop9_ge ⟨m, hm⟩ ⟨a, by omega⟩
        dsimp only [] at hcle
        have hcl_lt : ∀ j < 9, (clearBit m a).testBit j = true → j < 4 + d := by
          intro j hj ht
          rw [clearBit_testBit ⟨m, hm⟩ ⟨a, by omega⟩ ⟨j, hj⟩] at ht
          split_ifs at ht; exact hlt j hj ht
        have hor := hclear_bit (clearBit m a) (clearBit_lt512 m a hm) hcl_lt
        have hm'eq : m' = clearBit m a ||| (1 <<< (4 + d)) := by simp [m', hgd, needStep]
        rw [hm'eq, hor] at hih
        omega
      | and a b =>
        rw [hgd] at hg_wf; rcases hg_wf with ⟨hab, hbd⟩
        have hcle1 := clearBit_pop9_ge ⟨m, hm⟩ ⟨b, by omega⟩
        have hcle2 := clearBit_pop9_ge ⟨clearBit m b, clearBit_lt512 m b hm⟩ ⟨a, by omega⟩
        dsimp only [] at hcle1 hcle2
        have hcl_lt : ∀ j < 9, (clearBit (clearBit m b) a).testBit j = true → j < 4 + d := by
          intro j hj ht
          rw [clearBit_testBit ⟨clearBit m b, clearBit_lt512 m b hm⟩ ⟨a, by omega⟩ ⟨j, hj⟩] at ht
          split_ifs at ht
          rw [clearBit_testBit ⟨m, hm⟩ ⟨b, by omega⟩ ⟨j, hj⟩] at ht
          split_ifs at ht
          exact hlt j hj ht
        have hor := hclear_bit (clearBit (clearBit m b) a)
          (clearBit_lt512 _ a (clearBit_lt512 m b hm)) hcl_lt
        have hm'eq : m' = clearBit (clearBit m b) a ||| (1 <<< (4 + d)) := by simp [m', hgd, needStep]
        rw [hm'eq, hor] at hih
        omega
      | or a b =>
        rw [hgd] at hg_wf; rcases hg_wf with ⟨hab, hbd⟩
        have hcle1 := clearBit_pop9_ge ⟨m, hm⟩ ⟨b, by omega⟩
        have hcle2 := clearBit_pop9_ge ⟨clearBit m b, clearBit_lt512 m b hm⟩ ⟨a, by omega⟩
        dsimp only [] at hcle1 hcle2
        have hcl_lt : ∀ j < 9, (clearBit (clearBit m b) a).testBit j = true → j < 4 + d := by
          intro j hj ht
          rw [clearBit_testBit ⟨clearBit m b, clearBit_lt512 m b hm⟩ ⟨a, by omega⟩ ⟨j, hj⟩] at ht
          split_ifs at ht
          rw [clearBit_testBit ⟨m, hm⟩ ⟨b, by omega⟩ ⟨j, hj⟩] at ht
          split_ifs at ht
          exact hlt j hj ht
        have hor := hclear_bit (clearBit (clearBit m b) a)
          (clearBit_lt512 _ a (clearBit_lt512 m b hm)) hcl_lt
        have hm'eq : m' = clearBit (clearBit m b) a ||| (1 <<< (4 + d)) := by simp [m', hgd, needStep]
        rw [hm'eq, hor] at hih
        omega

lemma dfs_sound (gs : List SG) (hwf : WF gs) (hs1 : 1 ≤ gs.length) (hs6 : gs.length ≤ 6)
    (hout : (evalSG gs).getD (4 + gs.length - 1) 0 = T4)
    (hnovel : ∀ k < gs.length,
      (evalSG gs).getD (4 + k) 0 ≠ 0 ∧
      (evalSG gs).getD (4 + k) 0 ≠ FULL4 ∧
      ∀ j < 4 + k, (evalSG gs).getD (4 + k) 0 ≠ (evalSG gs).getD j 0)
    (hused_all : ∀ j < 4 + gs.length - 1, ∃ k < gs.length, readsSG j (gs.getD k (.not 0)))
    (hused_gates : ∀ k, k + 1 < gs.length → ∃ m, k < m ∧ m < gs.length ∧ readsSG (4 + k) (gs.getD m (.not 0)))
    (htopo : ∀ k, 1 ≤ k → k + 1 < gs.length →
      ¬ readsSG (4 + k - 1) (gs.getD k (.not 0)) →
      (evalSG gs).getD (4 + k - 1) 0 ≤ (evalSG gs).getD (4 + k) 0)
    (hsym : ∀ k < gs.length,
      (∀ i < k, swap13 ((evalSG gs).getD (4 + i) 0) = (evalSG gs).getD (4 + i) 0) →
      (evalSG gs).getD (4 + k) 0 ≤ swap13 ((evalSG gs).getD (4 + k) 0)) :
    ∀ (rem : Nat) (d : Nat), d + rem = gs.length → 1 ≤ rem →
      ∀ (need : Nat), need < 512 →
      (∀ j < 9, need.testBit j = true → j < 4 + d) →
      (∀ j < 9, need.testBit j = true → ∃ k, d ≤ k ∧ k < gs.length ∧ readsSG j (gs.getD k (.not 0))) →
      ∀ (prevVal : Nat), (d > 0 → prevVal = (evalSG gs).getD (4 + d - 1) 0) → (d = 0 → prevVal = 0) →
      ∀ (symB : Bool), (symB = false → ∀ i < d, swap13 ((evalSG gs).getD (4 + i) 0) = (evalSG gs).getD (4 + i) 0) →
      dfs rem (4 + d) (evalSG (gs.take d)).reverse need prevVal symB = true := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ r ih =>
    intro d hdr _ need hneed_lt hneed_dom hneed_cov prevVal hprev_pos hprev_zero symB hsymB
    have htake_len : (gs.take d).length = d := by simp [Nat.min_eq_left (by omega : d ≤ gs.length)]
    have hws_len : (evalSG (gs.take d)).length = 4 + d := by rw [evalSG_len, htake_len]
    have hws_eq : ∀ j < 4 + d, (evalSG (gs.take d)).getD j 0 = (evalSG gs).getD j 0 :=
      evalSG_take gs d (by omega)
    have hstep_val : ∀ k < gs.length,
        evalGateVal (evalSG (gs.take k)) (gs.getD k (.not 0)) = (evalSG gs).getD (4 + k) 0 := by
      intro k hk
      have hcat : gs.take (k + 1) = gs.take k ++ [gs.getD k (.not 0)] := by
        rw [List.getD_eq_getElem _ _ hk, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
      have hlenk : (gs.take k).length = k := by simp [Nat.min_eq_left (le_of_lt hk)]
      have h1 := evalSG_take gs (k + 1) (Nat.succ_le_of_lt hk) (4 + k) (by omega)
      have hlast := evalSG_last (gs.take k) (gs.getD k (.not 0))
      rw [hlenk] at hlast
      rw [hcat, hlast] at h1
      exact h1
    cases r with
    | zero =>

      change canReach1T T4 (4 + d) (evalSG (gs.take d)).reverse need = true
      apply canReach1T_sound T4 (4 + d) (by omega) (by omega) (evalSG (gs.take d)) hws_len
        (evalSG_lt1024 _) need hneed_lt (gs.getD d (.not 0)) (hwf d (by omega))
      · intro j hj ht
        obtain ⟨k, hdk, hks, hr⟩ := hneed_cov j hj ht
        have : k = d := by omega
        subst this; exact hr
      · rw [hstep_val d (by omega)]
        have : 4 + d = 4 + gs.length - 1 := by omega
        rw [this, hout]
    | succ r1 =>
      cases r1 with
      | zero =>

        change canReach2 (4 + d) (evalSG (gs.take d)).reverse need = true
        unfold canReach2
        set g1 := gs.getD d (.not 0)
        set g2 := gs.getD (d + 1) (.not 0)
        have hg1_wf : gateWF (4 + d) g1 := hwf d (by omega)
        have hg2_wf : gateWF (4 + (d + 1)) g2 := hwf (d + 1) (by omega)
        have hg2_reads : readsSG (4 + d) g2 := by
          obtain ⟨m, hdm, hms, hr⟩ := hused_gates d (by omega)
          have : m = d + 1 := by omega
          subst this; exact hr
        have hv1 : evalGateVal (evalSG (gs.take d)) g1 = (evalSG gs).getD (4 + d) 0 := hstep_val d (by omega)
        have hv2 : evalGateVal (evalSG (gs.take (d + 1))) g2 = T4 := by
          rw [hstep_val (d + 1) (by omega)]
          have : 4 + (d + 1) = 4 + gs.length - 1 := by omega
          rw [this, hout]
        have hget1 : ∀ x < 4 + d, (evalSG (gs.take (d + 1))).getD x 0 = (evalSG (gs.take d)).getD x 0 := by
          intro x hx
          rw [evalSG_take gs (d + 1) (by omega) x (by omega), hws_eq x hx]
        have hget_last : (evalSG (gs.take (d + 1))).getD (4 + d) 0 = (evalSG gs).getD (4 + d) 0 :=
          evalSG_take gs (d + 1) (by omega) (4 + d) (by omega)
        cases hg2 : g2 with
        | not a =>
          rw [hg2] at hg2_reads hv2
          simp only [readsSG] at hg2_reads
          subst hg2_reads
          simp only [evalGateVal, hget_last] at hv2
          have hv1_eq : (evalSG gs).getD (4 + d) 0 = NT4 := xor_full4_eq_T4 _ (evalSG_lt1024 gs _) hv2
          have h1cov : ∀ j < 9, need.testBit j = true → readsSG j g1 := by
            intro j hj ht
            obtain ⟨k, hdk, hks, hr⟩ := hneed_cov j hj ht
            by_cases hkd : k = d
            · subst hkd; exact hr
            · have hk1 : k = d + 1 := by omega
              subst hk1
              change readsSG j g2 at hr
              rw [hg2] at hr; simp only [readsSG] at hr
              have := hneed_dom j hj ht; omega
          have hcr := canReach1T_sound NT4 (4 + d) (by omega) (by omega) (evalSG (gs.take d)) hws_len
            (evalSG_lt1024 _) need hneed_lt g1 hg1_wf h1cov (hv1.trans hv1_eq)
          rw [hcr]
        | and a b =>
          rw [hg2] at hg2_wf hg2_reads hv2
          rcases hg2_wf with ⟨hab, hbnw⟩
          simp only [readsSG] at hg2_reads
          have hb_eq : b = 4 + d := by omega
          subst hb_eq
          simp only [evalGateVal, hget1 a hab, hget_last] at hv2
          obtain ⟨hwkT, hband⟩ := and_eq_T4_band _ _ (evalSG_lt1024 _ a) (evalSG_lt1024 gs (4 + d)) hv2
          have h1cov : ∀ j < 9, (clearBit need a).testBit j = true → readsSG j g1 := by
            intro j hj ht
            rw [clearBit_testBit ⟨need, hneed_lt⟩ ⟨a, by omega⟩ ⟨j, hj⟩] at ht
            by_cases hja : j = a
            · simp [hja] at ht
            · simp only [hja, ↓reduceIte] at ht
              obtain ⟨k, hdk, hks, hr⟩ := hneed_cov j hj ht
              by_cases hkd : k = d
              · subst hkd; exact hr
              · have hk1 : k = d + 1 := by omega
                subst hk1
                change readsSG j g2 at hr
                rw [hg2] at hr; simp only [readsSG] at hr
                have := hneed_dom j hj ht; omega
          have hcr := canReach1Band_sound T4 ((evalSG (gs.take d)).getD a 0 ^^^ T4) (4 + d) (by omega) (by omega)
            (evalSG (gs.take d)) hws_len (evalSG_lt1024 _) (clearBit need a) (clearBit_lt512 need a hneed_lt)
            g1 hg1_wf h1cov (by rwa [hv1])
          have hrev_a : (evalSG (gs.take d)).reverse.getD (4 + d - 1 - a) 0 = (evalSG (gs.take d)).getD a 0 := by
            simpa [hws_len] using list_getD_rev (evalSG (gs.take d)) a (by omega)
          have hchk := checkRem2WithK_sound (4 + d) (evalSG (gs.take d)).reverse need
            (evalSG (gs.take d)).reverse (4 + d - 1) (by rw [List.length_reverse, hws_len]; omega)
            a (by omega) (Or.inr ⟨by rw [hrev_a]; exact hwkT, by rw [hrev_a]; exact hcr⟩)
          cases canReach1T NT4 (4 + d) (evalSG (gs.take d)).reverse need
          · exact hchk
          · rfl
        | or a b =>
          rw [hg2] at hg2_wf hg2_reads hv2
          rcases hg2_wf with ⟨hab, hbnw⟩
          simp only [readsSG] at hg2_reads
          have hb_eq : b = 4 + d := by omega
          subst hb_eq
          simp only [evalGateVal, hget1 a hab, hget_last] at hv2
          obtain ⟨hwkN, hband⟩ := or_eq_T4_band _ _ (evalSG_lt1024 _ a) (evalSG_lt1024 gs (4 + d)) hv2
          have h1cov : ∀ j < 9, (clearBit need a).testBit j = true → readsSG j g1 := by
            intro j hj ht
            rw [clearBit_testBit ⟨need, hneed_lt⟩ ⟨a, by omega⟩ ⟨j, hj⟩] at ht
            by_cases hja : j = a
            · simp [hja] at ht
            · simp only [hja, ↓reduceIte] at ht
              obtain ⟨k, hdk, hks, hr⟩ := hneed_cov j hj ht
              by_cases hkd : k = d
              · subst hkd; exact hr
              · have hk1 : k = d + 1 := by omega
                subst hk1
                change readsSG j g2 at hr
                rw [hg2] at hr; simp only [readsSG] at hr
                have := hneed_dom j hj ht; omega
          have hcr := canReach1Band_sound (T4 ^^^ (evalSG (gs.take d)).getD a 0) NT4 (4 + d) (by omega) (by omega)
            (evalSG (gs.take d)) hws_len (evalSG_lt1024 _) (clearBit need a) (clearBit_lt512 need a hneed_lt)
            g1 hg1_wf h1cov (by rwa [hv1])
          have hrev_a : (evalSG (gs.take d)).reverse.getD (4 + d - 1 - a) 0 = (evalSG (gs.take d)).getD a 0 := by
            simpa [hws_len] using list_getD_rev (evalSG (gs.take d)) a (by omega)
          have hchk := checkRem2WithK_sound (4 + d) (evalSG (gs.take d)).reverse need
            (evalSG (gs.take d)).reverse (4 + d - 1) (by rw [List.length_reverse, hws_len]; omega)
            a (by omega) (Or.inl ⟨by rw [hrev_a]; exact hwkN, by rw [hrev_a]; exact hcr⟩)
          cases canReach1T NT4 (4 + d) (evalSG (gs.take d)).reverse need
          · exact hchk
          · rfl
      | succ r2 =>

        change dfsStep (dfs (r2 + 2)) (r2 + 3) (4 + d) (evalSG (gs.take d)).reverse need prevVal symB = true
        unfold dfsStep
        rw [st_eq]
        have hpop_nc := pop9_bound_of_allUsed gs hwf hs6 hused_gates (r2 + 3) d hdr (by omega)
          need hneed_lt hneed_dom hneed_cov
        have hble_nc : Nat.ble (pop9 need) (r2 + 3 + 1) = true := by simpa [Nat.ble_eq] using hpop_nc
        rw [hble_nc]
        set g := gs.getD d (.not 0)
        have hg_wf : gateWF (4 + d) g := hwf d (by omega)
        set vd := (evalSG gs).getD (4 + d) 0
        have hvd_eq : evalGateVal (evalSG (gs.take d)) g = vd := hstep_val d (by omega)
        have hnov := hnovel d (by omega)
        have hfresh : vd ∉ (evalSG (gs.take d)).reverse := by
          rw [List.mem_reverse]
          intro hmem
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
          rw [hws_len] at hj
          have h1 : (evalSG (gs.take d)).getD j 0 = vd := by rw [List.getD_eq_getElem _ _ (by omega)]; exact hjeq
          rw [hws_eq j hj] at h1
          exact hnov.2.2 j hj h1.symm
        have hcat_rev : vd :: (evalSG (gs.take d)).reverse = (evalSG (gs.take (d + 1))).reverse := by
          have hcat : gs.take (d + 1) = gs.take d ++ [g] := by
            change gs.take (d + 1) = gs.take d ++ [gs.getD d (.not 0)]
            rw [List.getD_eq_getElem _ _ (by omega), List.take_add_one,
              List.getElem?_eq_getElem (by omega), Option.toList_some]
          rw [hcat, evalSG_append_one, hvd_eq, List.reverse_append, List.reverse_singleton, List.singleton_append]
        set nn := needStep (4 + d) need g
        have hnw9 : 4 + d < 9 := by omega
        have hnn_lt : nn < 512 := needStep_lt512 (4 + d) need hnw9 hneed_lt g
        have hnn_dom : ∀ j < 9, nn.testBit j = true → j < 4 + (d + 1) := by
          intro j hj ht
          rw [needStep_testBit (4 + d) need hnw9 hneed_lt g hg_wf j hj] at ht
          rcases ht with rfl | ⟨_, hmt⟩
          · omega
          · have := hneed_dom j hj hmt; omega
        have hnn_cov : ∀ j < 9, nn.testBit j = true → ∃ k, d + 1 ≤ k ∧ k < gs.length ∧ readsSG j (gs.getD k (.not 0)) := by
          intro j hj ht
          rw [needStep_testBit (4 + d) need hnw9 hneed_lt g hg_wf j hj] at ht
          rcases ht with rfl | ⟨hrg, hmt⟩
          · obtain ⟨m, hdm, hms, hr⟩ := hused_gates d (by omega)
            exact ⟨m, by omega, hms, hr⟩
          · obtain ⟨k, hdk, hks, hr⟩ := hneed_cov j hj hmt
            have hne : k ≠ d := fun heq => by subst heq; exact hrg hr
            exact ⟨k, by omega, hks, hr⟩
        have hpop_nn := pop9_bound_of_allUsed gs hwf hs6 hused_gates (r2 + 2) (d + 1) (by omega) (by omega)
          nn hnn_lt hnn_dom hnn_cov
        have hrec_ih : dfs (r2 + 2) (4 + d + 1) (vd :: (evalSG (gs.take d)).reverse) nn vd
            (symB || !Nat.beq (swap13 vd) vd) = true := by
          rw [hcat_rev]
          exact ih (d + 1) (by omega) (by omega) nn hnn_lt hnn_dom hnn_cov vd (fun _ => rfl) (by omega)
            (symB || !Nat.beq (swap13 vd) vd) (fun hsf i hi => by
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hsf
              by_cases hid : i < d
              · exact hsymB hsf.1 i hid
              · have heq : i = d := by omega
                subst heq; exact Nat.eq_of_beq_eq_true hsf.2)
        have hsym_ok : symB = false → vd ≤ swap13 vd := fun hsf => hsym d (by omega) (hsymB hsf)
        have hrev_get : ∀ i < 4 + d, (evalSG (gs.take d)).reverse.getD (4 + d - 1 - i) 0 = (evalSG (gs.take d)).getD i 0 := by
          intro i hi; simpa [hws_len] using list_getD_rev (evalSG (gs.take d)) i (by omega)
        cases hg : g with
        | not a =>
          rw [hg] at hg_wf hvd_eq
          simp only [gateWF] at hg_wf
          have hnn_eq : nn = clearBit need a ||| (1 <<< (4 + d)) := by simp [nn, hg, needStep]
          have hpop_not : pop9 need ≤ r2 + 3 := by
            have hcle := clearBit_pop9_ge ⟨need, hneed_lt⟩ ⟨a, by omega⟩
            dsimp only [] at hcle
            have hcl_lt : ∀ j < 9, (clearBit need a).testBit j = true → j < 4 + d := by
              intro j hj ht
              rw [clearBit_testBit ⟨need, hneed_lt⟩ ⟨a, by omega⟩ ⟨j, hj⟩] at ht
              split_ifs at ht; exact hneed_dom j hj ht
            have hor := or_bit_pop9 ⟨clearBit need a, clearBit_lt512 need a hneed_lt⟩ ⟨4 + d, hnw9⟩ (by
              cases ht : (clearBit need a).testBit (4 + d)
              · rfl
              · have := hcl_lt (4 + d) hnw9 ht; omega)
            dsimp only [] at hor
            rw [hnn_eq, hor] at hpop_nn
            omega
          have hble_not : Nat.ble (pop9 need) (r2 + 3) = true := by simpa [Nat.ble_eq] using hpop_not
          have htry_not : tryVal (dfs (r2 + 2)) (4 + d) (evalSG (gs.take d)).reverse
              (clearBit need a ||| (1 <<< (4 + d))) prevVal symB (Nat.beq (a + 1) (4 + d))
              ((evalSG (gs.take d)).reverse.getD (4 + d - 1 - a) 0 ^^^ FULL4) = true := by
            rw [hrev_get a hg_wf]
            change tryVal (dfs (r2 + 2)) (4 + d) (evalSG (gs.take d)).reverse
              (clearBit need a ||| (1 <<< (4 + d))) prevVal symB (Nat.beq (a + 1) (4 + d))
              (evalGateVal (evalSG (gs.take d)) (.not a)) = true
            rw [hvd_eq, ← hnn_eq]
            apply tryVal_sound _ _ _ _ _ _ _ _ hnov.1 hnov.2.1 _ hfresh hsym_ok hrec_ih
            intro hrp
            by_cases hd0 : d = 0
            · rw [hprev_zero hd0]; exact Nat.zero_le _
            · rw [hprev_pos (by omega)]
              apply htopo d (by omega) (by omega)
              change ¬ readsSG (4 + d - 1) g
              rw [hg]; simp only [readsSG]
              intro heq
              have : a + 1 = 4 + d := by omega
              rw [this, Nat.beq_refl] at hrp; cases hrp
          have htn := tryNots_sound (dfs (r2 + 2)) (r2 + 3) (4 + d) (evalSG (gs.take d)).reverse
            need prevVal symB (evalSG (gs.take d)).reverse (4 + d - 1) (by rw [List.length_reverse, hws_len]; omega)
            a (by omega) (by rw [← hnn_eq]; exact hpop_nn) htry_not
          simp only [hble_not, htn]
        | and a b =>
          rw [hg] at hg_wf hvd_eq
          rcases hg_wf with ⟨hab, hbd⟩
          have hnn_eq : nn = clearBit (clearBit need b) a ||| (1 <<< (4 + d)) := by simp [nn, hg, needStep]
          have htry_and : tryVal (dfs (r2 + 2)) (4 + d) (evalSG (gs.take d)).reverse
              (clearBit (clearBit need b) a ||| (1 <<< (4 + d))) prevVal symB (Nat.beq (b + 1) (4 + d))
              ((evalSG (gs.take d)).reverse.getD (4 + d - 1 - b) 0 &&&
               (evalSG (gs.take d)).reverse.getD (4 + d - 1 - a) 0) = true := by
            rw [hrev_get b hbd, hrev_get a (by omega), Nat.and_comm]
            change tryVal (dfs (r2 + 2)) (4 + d) (evalSG (gs.take d)).reverse
              (clearBit (clearBit need b) a ||| (1 <<< (4 + d))) prevVal symB (Nat.beq (b + 1) (4 + d))
              (evalGateVal (evalSG (gs.take d)) (.and a b)) = true
            rw [hvd_eq, ← hnn_eq]
            apply tryVal_sound _ _ _ _ _ _ _ _ hnov.1 hnov.2.1 _ hfresh hsym_ok hrec_ih
            intro hrp
            by_cases hd0 : d = 0
            · rw [hprev_zero hd0]; exact Nat.zero_le _
            · rw [hprev_pos (by omega)]
              apply htopo d (by omega) (by omega)
              change ¬ readsSG (4 + d - 1) g
              rw [hg]; simp only [readsSG, not_or]
              constructor
              · omega
              · intro heq
                have : b + 1 = 4 + d := by omega
                rw [this, Nat.beq_refl] at hrp; cases hrp
          have htpi := tryPairsI_sound (dfs (r2 + 2)) (r2 + 3) (4 + d) (evalSG (gs.take d)).reverse
            need prevVal symB (evalSG (gs.take d)).reverse (4 + d - 1) (by rw [List.length_reverse, hws_len]; omega)
            a b hab (by omega) (by rw [← hnn_eq]; exact hpop_nn) (Or.inl htry_and)
          cases (match Nat.ble (pop9 need) (r2 + 3) with
            | true => tryNots (dfs (r2 + 2)) (r2 + 3) (4 + d) (evalSG (gs.take d)).reverse need prevVal symB (evalSG (gs.take d)).reverse (4 + d - 1)
            | false => false)
          · exact htpi
          · rfl
        | or a b =>
          rw [hg] at hg_wf hvd_eq
          rcases hg_wf with ⟨hab, hbd⟩
          have hnn_eq : nn = clearBit (clearBit need b) a ||| (1 <<< (4 + d)) := by simp [nn, hg, needStep]
          have htry_or : tryVal (dfs (r2 + 2)) (4 + d) (evalSG (gs.take d)).reverse
              (clearBit (clearBit need b) a ||| (1 <<< (4 + d))) prevVal symB (Nat.beq (b + 1) (4 + d))
              ((evalSG (gs.take d)).reverse.getD (4 + d - 1 - b) 0 |||
               (evalSG (gs.take d)).reverse.getD (4 + d - 1 - a) 0) = true := by
            rw [hrev_get b hbd, hrev_get a (by omega)]
            have hor_c : (evalSG (gs.take d)).getD b 0 ||| (evalSG (gs.take d)).getD a 0 =
                (evalSG (gs.take d)).getD a 0 ||| (evalSG (gs.take d)).getD b 0 := Nat.or_comm _ _
            rw [hor_c]
            change tryVal (dfs (r2 + 2)) (4 + d) (evalSG (gs.take d)).reverse
              (clearBit (clearBit need b) a ||| (1 <<< (4 + d))) prevVal symB (Nat.beq (b + 1) (4 + d))
              (evalGateVal (evalSG (gs.take d)) (.or a b)) = true
            rw [hvd_eq, ← hnn_eq]
            apply tryVal_sound _ _ _ _ _ _ _ _ hnov.1 hnov.2.1 _ hfresh hsym_ok hrec_ih
            intro hrp
            by_cases hd0 : d = 0
            · rw [hprev_zero hd0]; exact Nat.zero_le _
            · rw [hprev_pos (by omega)]
              apply htopo d (by omega) (by omega)
              change ¬ readsSG (4 + d - 1) g
              rw [hg]; simp only [readsSG, not_or]
              constructor
              · omega
              · intro heq
                have : b + 1 = 4 + d := by omega
                rw [this, Nat.beq_refl] at hrp; cases hrp
          have htpi := tryPairsI_sound (dfs (r2 + 2)) (r2 + 3) (4 + d) (evalSG (gs.take d)).reverse
            need prevVal symB (evalSG (gs.take d)).reverse (4 + d - 1) (by rw [List.length_reverse, hws_len]; omega)
            a b hab (by omega) (by rw [← hnn_eq]; exact hpop_nn) (Or.inr htry_or)
          cases (match Nat.ble (pop9 need) (r2 + 3) with
            | true => tryNots (dfs (r2 + 2)) (r2 + 3) (4 + d) (evalSG (gs.take d)).reverse need prevVal symB (evalSG (gs.take d)).reverse (4 + d - 1)
            | false => false)
          · exact htpi
          · rfl

lemma small_1_5 :
    dfs 1 4 INP4rev 0x0f 0 false = false ∧
    dfs 2 4 INP4rev 0x0f 0 false = false ∧
    dfs 3 4 INP4rev 0x0f 0 false = false ∧
    dfs 4 4 INP4rev 0x0f 0 false = false ∧
    dfs 5 4 INP4rev 0x0f 0 false = false := by decide +kernel

lemma b0  : dfs 5 5 (1008 :: INP4rev) 0x1e 1008 false = false := by decide +kernel
lemma b1  : dfs 5 5 (603  :: INP4rev) 0x1b 603  false = false := by decide +kernel
lemma b2  : dfs 5 5 (183  :: INP4rev) 0x17 183  true  = false := by decide +kernel
lemma b3  : dfs 5 5 (2    :: INP4rev) 0x1c 2    true  = false := by decide +kernel
lemma b4  : dfs 5 5 (127  :: INP4rev) 0x1c 127  true  = false := by decide +kernel
lemma b5  : dfs 5 5 (4    :: INP4rev) 0x1a 4    false = false := by decide +kernel
lemma b6  : dfs 5 5 (431  :: INP4rev) 0x1a 431  false = false := by decide +kernel
lemma b7  : dfs 5 5 (32   :: INP4rev) 0x19 32   true  = false := by decide +kernel
lemma b8  : dfs 5 5 (502  :: INP4rev) 0x19 502  true  = false := by decide +kernel
lemma b9  : dfs 5 5 (64   :: INP4rev) 0x15 64   false = false := by decide +kernel
lemma b10 : dfs 5 5 (890  :: INP4rev) 0x15 890  false = false := by decide +kernel

lemma step6_glue (cont : Nat → List Nat → Nat → Nat → Bool → Bool)
    (h0  : cont 5 (1008 :: INP4rev) 0x1e 1008 false = false)
    (h1  : cont 5 (603  :: INP4rev) 0x1b 603  false = false)
    (h2  : cont 5 (183  :: INP4rev) 0x17 183  true  = false)
    (h3  : cont 5 (2    :: INP4rev) 0x1c 2    true  = false)
    (h4  : cont 5 (127  :: INP4rev) 0x1c 127  true  = false)
    (h5  : cont 5 (4    :: INP4rev) 0x1a 4    false = false)
    (h6  : cont 5 (431  :: INP4rev) 0x1a 431  false = false)
    (h7  : cont 5 (32   :: INP4rev) 0x19 32   true  = false)
    (h8  : cont 5 (502  :: INP4rev) 0x19 502  true  = false)
    (h9  : cont 5 (64   :: INP4rev) 0x15 64   false = false)
    (h10 : cont 5 (890  :: INP4rev) 0x15 890  false = false) :
    dfsStep cont 6 4 INP4rev 0x0f 0 false = false := by
  simp only [INP4rev] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hblt : ∀ a b, Nat.blt a b = decide (a < b) := fun a b => by
    by_cases hab : a < b
    · simp [hab, Nat.blt_eq]
    · simp only [hab, decide_false]
      cases h : Nat.blt a b
      · rfl
      · exact absurd (by simpa [Nat.blt_eq] using h) hab
  simp only [dfsStep, INP4rev, pop9, st_eq, tryNots, tryPairsI, tryPairsJ, tryVal,
    clearBit, containsVal, swap13, FULL4]
  simp [hblt, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

lemma dfs_le6_false (s : Nat) (hs1 : 1 ≤ s) (hs6 : s ≤ 6) :
    dfs s 4 INP4rev 0x0f 0 false = false := by
  have h15 := small_1_5
  have h6 : dfs 6 4 INP4rev 0x0f 0 false = false :=
    step6_glue (dfs 5) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  interval_cases s
  · exact h15.1
  · exact h15.2.1
  · exact h15.2.2.1
  · exact h15.2.2.2.1
  · exact h15.2.2.2.2
  · exact h6

lemma no_4input_le6 (hex : ∃ gs : List SG, gs.length ≤ 6 ∧ Computes gs) : False := by
  classical
  have hExS : ∃ s : Nat, ∃ gs : List SG, gs.length = s ∧ Computes gs := by
    obtain ⟨gs, _, hc⟩ := hex; exact ⟨gs.length, gs, rfl, hc⟩
  let s := Nat.find hExS
  have hs_spec : ∃ gs : List SG, gs.length = s ∧ Computes gs := Nat.find_spec hExS
  have hs_min : ∀ gs' : List SG, Computes gs' → s ≤ gs'.length := fun gs' hc =>
    Nat.find_min' hExS ⟨gs', rfl, hc⟩
  have hs6 : s ≤ 6 := by
    obtain ⟨gs0, hle, hc0⟩ := hex
    exact le_trans (hs_min gs0 hc0) hle
  have hExL : ∃ code : Nat, ∃ gs : List SG, gs.length = s ∧ Computes gs ∧ lexCode gs = code := by
    obtain ⟨gs, hlen, hc⟩ := hs_spec; exact ⟨lexCode gs, gs, hlen, hc, rfl⟩
  let bestCode := Nat.find hExL
  obtain ⟨gs, hlen, ⟨hwf, ⟨outK, houtK, hout⟩⟩, hcode⟩ := Nat.find_spec hExL
  have hlex_min : ∀ gs' : List SG, gs'.length = s → Computes gs' → lexCode gs ≤ lexCode gs' := by
    intro gs' hlen' hc'
    rw [hcode]
    exact Nat.find_min' hExL ⟨gs', hlen', hc', rfl⟩
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hse : s = 0 := by omega
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [List.length_nil] at houtK
    have : ∀ k : Fin 4, INP4fwd.getD k.val 0 ≠ T4 := by decide
    exact this ⟨outK, houtK⟩ (by simpa [evalSG] using hout)
  have hout_last : outK = 4 + gs.length - 1 := by
    by_contra hne
    have hlt : outK < 4 + gs.length - 1 := by omega
    by_cases hlt4 : outK < 4
    · have h1 := evalSG_take gs 0 (Nat.zero_le _) outK hlt4
      have : ∀ k : Fin 4, INP4fwd.getD k.val 0 ≠ T4 := by decide
      rw [hout] at h1
      exact this ⟨outK, hlt4⟩ (by simpa [evalSG] using h1)
    · let m := outK - 3
      have hm_lt : m < gs.length := by omega
      have h1 := evalSG_take gs m (le_of_lt hm_lt) outK (by omega)
      have hcm : Computes (gs.take m) := ⟨WF_take gs hwf m, ⟨outK, by simp [Nat.min_eq_left (le_of_lt hm_lt)]; omega, by rwa [h1]⟩⟩
      have := hs_min (gs.take m) hcm
      simp [Nat.min_eq_left (le_of_lt hm_lt)] at this
      omega
  subst hout_last
  have hnovel : ∀ k < gs.length,
      (evalSG gs).getD (4 + k) 0 ≠ 0 ∧
      (evalSG gs).getD (4 + k) 0 ≠ FULL4 ∧
      ∀ j < 4 + k, (evalSG gs).getD (4 + k) 0 ≠ (evalSG gs).getD j 0 := by
    intro k hk
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      obtain ⟨gs', hlt, hc'⟩ := eliminate_redundant_gate gs hwf (4 + gs.length - 1) (by omega) hout k hk
        ⟨.c false, trivial, by simp only [evalSVal]; exact h0.symm⟩
      have := hs_min gs' hc'; omega
    · intro hf
      obtain ⟨gs', hlt, hc'⟩ := eliminate_redundant_gate gs hwf (4 + gs.length - 1) (by omega) hout k hk
        ⟨.c true, trivial, by simp only [evalSVal]; exact hf.symm⟩
      have := hs_min gs' hc'; omega
    · intro j hj heq
      obtain ⟨gs', hlt, hc'⟩ := eliminate_redundant_gate gs hwf (4 + gs.length - 1) (by omega) hout k hk
        ⟨.w j, hj, by simp only [evalSVal]; rw [evalSG_take gs k (le_of_lt hk) j hj]; exact heq.symm⟩
      have := hs_min gs' hc'; omega
  have hused_gates : ∀ k, k + 1 < gs.length → ∃ m, k < m ∧ m < gs.length ∧ readsSG (4 + k) (gs.getD m (.not 0)) := by
    intro k hk
    by_contra hno
    push_neg at hno
    obtain ⟨gs', hlt, hc'⟩ := remove_unused_gate gs hwf hout k hk hno
    have := hs_min gs' hc'; omega
  have hused_all : ∀ j < 4 + gs.length - 1, ∃ k < gs.length, readsSG j (gs.getD k (.not 0)) := by
    intro j hj
    by_cases hj4 : j < 4
    · by_contra hno
      push_neg at hno
      obtain ⟨f, hf⟩ := input_essential_pairs
      obtain ⟨hneq, hagr⟩ := hf ⟨j, hj4⟩
      have hsame := evalSG_indep_of_unused_input gs hwf ⟨j, hj4⟩ hno (f ⟨j, hj4⟩).1 (f ⟨j, hj4⟩).2 hagr
        (4 + gs.length - 1) (by omega) (by omega)
      rw [hout] at hsame
      exact hneq hsame
    · obtain ⟨m, _, hms, hr⟩ := hused_gates (j - 4) (by omega)
      have hsub : 4 + (j - 4) = j := by omega
      exact ⟨m, hms, hsub ▸ hr⟩
  have hdrop_get : ∀ (L : List SG) (i : Nat), i < L.length →
      ((evalSG L).drop 4).getD i 0 = (evalSG L).getD (4 + i) 0 := by
    intro L i hi
    have hlenL : (evalSG L).length = 4 + L.length := evalSG_len L
    rw [List.getD_eq_getElem _ _ (by simp [hlenL]; omega), List.getElem_drop,
      List.getD_eq_getElem _ _ (by omega)]
  have hdrop_lt : ∀ (L : List SG), ∀ x ∈ (evalSG L).drop 4, x < 1024 := by
    intro L x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop, ← List.getD_eq_getElem _ _ (by rw [List.length_drop] at hi; omega)]
    exact evalSG_lt1024 L (4 + i)
  have htopo : ∀ k, 1 ≤ k → k + 1 < gs.length →
      ¬ readsSG (4 + k - 1) (gs.getD k (.not 0)) →
      (evalSG gs).getD (4 + k - 1) 0 ≤ (evalSG gs).getD (4 + k) 0 := by
    intro k hk1 hk2 hindep
    by_contra hgt
    obtain ⟨hlen_sw, hwf_sw, hev_sw⟩ := swapAdj_spec gs hwf k hk1 (by omega) hindep
    have hout_sw : (evalSG (swapAdj gs k)).getD (4 + (swapAdj gs k).length - 1) 0 = T4 := by
      rw [hlen_sw, hev_sw (4 + gs.length - 1) (by omega)]
      have hfix : swapIdxPair (4 + k - 1) (4 + k) (4 + gs.length - 1) = 4 + gs.length - 1 := by
        unfold swapIdxPair; simp only [beq_iff_eq]; split_ifs <;> omega
      rw [hfix, hout]
    have hcomp_sw : Computes (swapAdj gs k) := ⟨hwf_sw, ⟨4 + (swapAdj gs k).length - 1, by omega, hout_sw⟩⟩
    have hlex_lt : lexCode (swapAdj gs k) < lexCode gs := by
      unfold lexCode
      apply foldl_lex_first_lt _ _ (by simp [evalSG_len, hlen_sw]) (hdrop_lt _) (hdrop_lt _)
        (k - 1) (by simp [evalSG_len, hlen_sw]; omega)
      · intro i hi
        rw [hdrop_get _ i (by omega), hdrop_get _ i (by omega), hev_sw (4 + i) (by omega)]
        have hfix : swapIdxPair (4 + k - 1) (4 + k) (4 + i) = 4 + i := by
          unfold swapIdxPair; simp only [beq_iff_eq]; split_ifs <;> omega
        rw [hfix]
      · rw [hdrop_get _ (k - 1) (by omega), hdrop_get _ (k - 1) (by omega), hev_sw (4 + (k - 1)) (by omega)]
        have hsw : swapIdxPair (4 + k - 1) (4 + k) (4 + (k - 1)) = 4 + k := by
          unfold swapIdxPair; simp only [beq_iff_eq]; split_ifs <;> omega
        rw [hsw]
        have : 4 + (k - 1) = 4 + k - 1 := by omega
        rw [this]; omega
    have hle := hlex_min (swapAdj gs k) (by omega) hcomp_sw
    omega
  have hsym : ∀ k < gs.length,
      (∀ i < k, swap13 ((evalSG gs).getD (4 + i) 0) = (evalSG gs).getD (4 + i) 0) →
      (evalSG gs).getD (4 + k) 0 ≤ swap13 ((evalSG gs).getD (4 + k) 0) := by
    intro k hk hpre
    by_contra hgt
    obtain ⟨hwf_m, hev_m⟩ := evalSG_swap13 gs hwf
    have hout_m : (evalSG (gs.map swapSG13)).getD (4 + (gs.map swapSG13).length - 1) 0 = T4 := by
      have hfix : mapIdx13 (4 + gs.length - 1) = 4 + gs.length - 1 := by
        unfold mapIdx13; simp only [beq_iff_eq]; split_ifs <;> omega
      rw [List.length_map, ← hfix, hev_m (4 + gs.length - 1) (by omega), hout, swap13_T4]
    have hcomp_m : Computes (gs.map swapSG13) := ⟨hwf_m, ⟨4 + (gs.map swapSG13).length - 1, by simp, hout_m⟩⟩
    have hlex_lt : lexCode (gs.map swapSG13) < lexCode gs := by
      unfold lexCode
      apply foldl_lex_first_lt _ _ (by simp [evalSG_len]) (hdrop_lt _) (hdrop_lt _)
        k (by simp [evalSG_len]; exact hk)
      · intro i hi
        have hfix : mapIdx13 (4 + i) = 4 + i := by
          unfold mapIdx13; simp only [beq_iff_eq]; split_ifs <;> omega
        have hm := hev_m (4 + i) (by omega)
        rw [hfix] at hm
        rw [hdrop_get _ i (by simp; omega), hdrop_get _ i (by omega), hm]
        exact hpre i hi
      · have hfix : mapIdx13 (4 + k) = 4 + k := by
          unfold mapIdx13; simp only [beq_iff_eq]; split_ifs <;> omega
        have hm := hev_m (4 + k) (by omega)
        rw [hfix] at hm
        rw [hdrop_get _ k (by simp; exact hk), hdrop_get _ k hk, hm]
        omega
    have hle := hlex_min (gs.map swapSG13) (by simp [hlen]) hcomp_m
    omega
  have h0f_lt4 : ∀ j : Fin 9, (0x0f : Nat).testBit j.val = true → j.val < 4 := by decide
  have htrue := dfs_sound gs hwf (by omega) (by omega) hout hnovel hused_all hused_gates htopo hsym
    s 0 (by omega) hs1 0x0f (by decide)
    (fun j hj ht => h0f_lt4 ⟨j, hj⟩ ht)
    (fun j hj ht => by
      have hj4 : j < 4 := h0f_lt4 ⟨j, hj⟩ ht
      obtain ⟨k, hks, hr⟩ := hused_all j (by omega)
      exact ⟨k, Nat.zero_le _, hks, hr⟩)
    0 (by omega) (fun _ => rfl) false (fun _ i hi => by cases hi)
  have hrev0 : (evalSG (gs.take 0)).reverse = INP4rev := by simp [evalSG, INP4fwd, INP4rev]
  rw [hrev0] at htrue
  have hfalse := dfs_le6_false s hs1 hs6
  rw [hfalse] at htrue
  cases htrue

end PEqualNP.Outside.L_meta_23497_aux

theorem PEqualNP.Outside.L_meta_23497 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (16910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, hfit, hsz, heval⟩
  exact PEqualNP.Outside.L_meta_23497_aux.no_4input_le6
    (PEqualNP.Outside.L_meta_23497_aux.reduce_to_4input C hfit hsz heval)

