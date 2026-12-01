import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents


namespace PEqualNP.Outside.V_meta_123734__k11_aux


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def nP : ℕ := 150
def fullM : ℕ := 2 ^ nP - 1
def allM : ℕ := 2 ^ (nP + nP) - 1

def sp0 (x : ℕ) : ℕ := Nat.land (Nat.land x fullM) (Nat.xor (Nat.shiftRight x nP) fullM)
def sp1 (x : ℕ) : ℕ := Nat.xor (Nat.land x fullM) (Nat.shiftRight x nP)
def sp (d : Bool) (x : ℕ) : ℕ := Bool.rec (sp0 x) (sp1 x) d

def negN (x : ℕ) : ℕ := Nat.xor x allM
def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b]

def memN (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Bool.rec (memN x ys) true (Nat.beq x y)

def cutN (d : Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => Nat.lor (sp d w) (cutN d ws)

def cutFull (d : Bool) (ws : List ℕ) : Bool := Nat.beq (cutN d ws) fullM

def isGoal : List ℕ → Bool
  | [x] => Nat.beq x fullM
  | _ => false

def isProper (z : ℕ) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq z allM)) false (Nat.beq z 0)

def revK {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: l, acc => revK l (a :: acc)

def forceN {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

def candPair (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (z : ℕ) (t0 : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  forceN z fun z =>
    Bool.rec t0
      (Bool.rec
        (Bool.rec t0
          (Bool.rec
            (let sz := sp d z
             let c0 := Nat.lor sz base
             let t1 := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq c0 fullM)
             Bool.rec
               (let e1 := Nat.pred e
                let sa := sp d a
                let sb := sp d b
                let t2 := Bool.rec t1 ((e1, z :: a :: rest) :: t1) (Nat.beq (Nat.lor c0 sa) fullM)
                let t3 := Bool.rec t2 ((e1, z :: b :: rest) :: t2) (Nat.beq (Nat.lor c0 sb) fullM)
                Bool.rec
                  (Bool.rec t3 ((Nat.pred e1, z :: a :: b :: rest) :: t3)
                    (Nat.beq (Nat.lor (Nat.lor c0 sa) sb) fullM))
                  t3 (Nat.beq e1 0))
               t1 (Nat.beq e 0))
            t0 (memN z ws))
          (isProper z))
        t0 (Nat.beq z 0))
      (Nat.ble thr z)

def emitPair (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a b : ℕ) (base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  candPair d e thr ws a b base rest (Nat.land a b) (candPair d e thr ws a b base rest (Nat.lor a b) tail)

def innerK (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a : ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | b :: post, acc, pre, tail =>
    let rest := revK pre post
    let base := Nat.lor acc (cutN d post)
    emitPair d e thr ws a b base rest
      (innerK d e thr ws a post (Nat.lor acc (sp d b)) (b :: pre) tail)

def outerK (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | a :: post, acc, pre, tail =>
    innerK d e thr ws a post acc pre
      (outerK d e thr ws post (Nat.lor acc (sp d a)) (a :: pre) tail)

def emitUn (d' : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a : ℕ) (base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  forceN (negN a) fun z =>
    Bool.rec tail
      (Bool.rec
        (Bool.rec tail
          (Bool.rec
            (let sz := sp d' z
             let c0 := Nat.lor sz base
             let t1 := Bool.rec tail ((e, z :: rest) :: tail) (Nat.beq c0 fullM)
             Bool.rec
               (let e1 := Nat.pred e
                Bool.rec t1 ((e1, z :: a :: rest) :: t1) (Nat.beq (Nat.lor c0 (sp d' a)) fullM))
               t1 (Nat.beq e 0))
            tail (memN z ws))
          (isProper z))
        tail (Nat.beq z 0))
      (Nat.ble thr z)

def unaryK (d' : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | a :: post, acc, pre, tail =>
    let rest := revK pre post
    let base := Nat.lor acc (cutN d' post)
    emitUn d' e thr ws a base rest
      (unaryK d' e thr ws post (Nat.lor acc (sp d' a)) (a :: pre) tail)

def kidsBin (d : Bool) (e : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | h :: tl =>
    innerK d e 0 (h :: tl) h tl 0 [] (outerK d e h (h :: tl) tl (sp d h) [h] [])

def kidsBinRoot (d : Bool) (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  outerK d e 0 ws ws 0 [] []

def kidsUn (d' : Bool) (e : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | h :: tl =>
    emitUn d' e 0 (h :: tl) h (cutN d' tl) tl
      (unaryK d' e h (h :: tl) tl (sp d' h) [h] [])

def kidsUnRoot (d' : Bool) (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  unaryK d' e 0 ws ws 0 [] []

def anyK (f : ℕ → List ℕ → Bool) : List (ℕ × List ℕ) → Bool
  | [] => false
  | d :: ds => Bool.rec (anyK f ds) true (f d.1 d.2)

theorem bounded_fullM : Nat.land fullM allM = fullM := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((2 ^ nP - 1) &&& (2 ^ (nP + nP) - 1)).testBit i = (2 ^ nP - 1).testBit i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h : i < nP
  · have h2 : i < nP + nP := by omega
    simp [h, h2]
  · simp [h]

def Bounded (x : ℕ) : Prop := Nat.land x allM = x

theorem bounded_testBit_ge {x i : ℕ} (hb : Bounded x) (hi : nP + nP ≤ i) : x.testBit i = false := by
  have h := congrArg (fun n => n.testBit i) hb
  change (x &&& (2 ^ (nP + nP) - 1)).testBit i = x.testBit i at h
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h
  have hlt : ¬ (i < nP + nP) := by omega
  simp [hlt] at h
  exact h

theorem bounded_zero : Bounded 0 := by simp [Bounded]
theorem bounded_allM : Bounded allM := by simp [Bounded]

theorem bounded_and {a b : ℕ} (ha : Bounded a) : Bounded (Nat.land a b) := by
  unfold Bounded at ha ⊢
  change a &&& allM = a at ha
  change (a &&& b) &&& allM = a &&& b
  rw [Nat.and_comm a b, Nat.and_assoc, ha, Nat.and_comm]

theorem bounded_or {a b : ℕ} (ha : Bounded a) (hb : Bounded b) : Bounded (Nat.lor a b) := by
  unfold Bounded at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) ha
  have h2 := congrArg (fun n => n.testBit i) hb
  change ((a ||| b) &&& allM).testBit i = (a ||| b).testBit i
  change (a &&& allM).testBit i = a.testBit i at h1
  change (b &&& allM).testBit i = b.testBit i at h2
  rw [Nat.testBit_and, Nat.testBit_or]
  rw [Nat.testBit_and] at h1 h2
  cases hA : allM.testBit i <;> rw [hA] at h1 h2 <;> simp_all

theorem bounded_negN {a : ℕ} (ha : Bounded a) : Bounded (negN a) := by
  unfold Bounded at ha ⊢
  unfold negN
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) ha
  change ((a ^^^ allM) &&& allM).testBit i = (a ^^^ allM).testBit i
  change (a &&& allM).testBit i = a.testBit i at h1
  rw [Nat.testBit_and, Nat.testBit_xor]
  rw [Nat.testBit_and] at h1
  cases hA : allM.testBit i <;> rw [hA] at h1 <;> simp_all

theorem allM_and_of {x : ℕ} (hx : Bounded x) : Nat.land allM x = x := by
  change allM &&& x = x; rw [Nat.and_comm]; exact hx

theorem and_allM_of {x : ℕ} (hx : Bounded x) : Nat.land x allM = x := hx

theorem allM_or_of {x : ℕ} (hx : Bounded x) : Nat.lor allM x = allM := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun n => n.testBit i) hx
  change (allM ||| x).testBit i = allM.testBit i
  change (x &&& allM).testBit i = x.testBit i at h
  rw [Nat.testBit_or]; rw [Nat.testBit_and] at h
  cases hA : allM.testBit i <;> rw [hA] at h <;> simp_all

theorem or_allM_of {x : ℕ} (hx : Bounded x) : Nat.lor x allM = allM := by
  change x ||| allM = allM; rw [Nat.or_comm]; exact allM_or_of hx

theorem negN_zero : negN 0 = allM := by simp [negN]
theorem negN_allM : negN allM = 0 := by simp [negN]

theorem isProper_of {z : ℕ} (h0 : z ≠ 0) (h1 : z ≠ allM) : isProper z = true := by
  unfold isProper
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h0
  have b1 : Nat.beq z allM = false := by
    cases h : Nat.beq z allM
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h1
  rw [b0, b1]

theorem bRec_eq {α : Type} (f t : α) (c : Bool) : Bool.rec f t c = if c = true then t else f := by
  cases c <;> rfl

theorem sp0_bit (x i : ℕ) : (sp0 x).testBit i = (decide (i < nP) && x.testBit i && !x.testBit (nP + i)) := by
  change ((x &&& (2 ^ nP - 1)) &&& ((x >>> nP) ^^^ (2 ^ nP - 1))).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  cases decide (i < nP) <;> cases x.testBit i <;> cases x.testBit (nP + i) <;> rfl

theorem sp1_bit {x : ℕ} (hx : Bounded x) (i : ℕ) :
    (sp1 x).testBit i = (decide (i < nP) && (x.testBit i != x.testBit (nP + i))) := by
  change ((x &&& (2 ^ nP - 1)) ^^^ (x >>> nP)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hi : i < nP
  · simp [hi]
  · have hge : x.testBit (nP + i) = false := bounded_testBit_ge hx (by omega)
    simp [hi, hge]

theorem sp_bit {x : ℕ} (hx : Bounded x) (d : Bool) (i : ℕ) (hi : i < nP) :
    (sp d x).testBit i = (if d = true then (x.testBit i != x.testBit (nP + i)) else (x.testBit i && !x.testBit (nP + i))) := by
  cases d
  · simp [sp, sp0_bit, hi]
  · simp [sp, sp1_bit hx, hi]

theorem sp_bit_ge {x : ℕ} (hx : Bounded x) (d : Bool) (i : ℕ) (hi : ¬ (i < nP)) :
    (sp d x).testBit i = false := by
  cases d
  · simp [sp, sp0_bit, hi]
  · simp [sp, sp1_bit hx, hi]

theorem ops_sep (d : Bool) (i : ℕ) (hi : i < nP) (a b z : ℕ) (ha : Bounded a) (hb : Bounded b)
    (hz : z ∈ opsN a b) (h : (sp d z).testBit i = true) :
    (sp d a).testBit i = true ∨ (sp d b).testBit i = true := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · have hzB : Bounded (Nat.land a b) := bounded_and ha
    rw [sp_bit hzB d i hi] at h
    rw [sp_bit ha d i hi, sp_bit hb d i hi]
    change (if d = true then (a &&& b).testBit i != (a &&& b).testBit (nP + i)
      else (a &&& b).testBit i && !(a &&& b).testBit (nP + i)) = true at h
    cases d
    · simp only [Nat.testBit_and, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
    · simp only [Nat.testBit_and, ite_true] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
  · have hzB : Bounded (Nat.lor a b) := bounded_or ha hb
    rw [sp_bit hzB d i hi] at h
    rw [sp_bit ha d i hi, sp_bit hb d i hi]
    change (if d = true then (a ||| b).testBit i != (a ||| b).testBit (nP + i)
      else (a ||| b).testBit i && !(a ||| b).testBit (nP + i)) = true at h
    cases d
    · simp only [Nat.testBit_or, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
    · simp only [Nat.testBit_or, ite_true] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all

theorem un_sep (d' : Bool) (i : ℕ) (hi : i < nP) (a : ℕ) (ha : Bounded a)
    (h : (sp d' (negN a)).testBit i = true) : (sp true a).testBit i = true := by
  have hzB : Bounded (negN a) := bounded_negN ha
  rw [sp_bit hzB d' i hi] at h
  rw [sp_bit ha true i hi]
  have hn1 : (negN a).testBit i = !a.testBit i := by
    change (a ^^^ (2 ^ (nP + nP) - 1)).testBit i = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : i < nP + nP := by omega
    simp [this]
  have hn2 : (negN a).testBit (nP + i) = !a.testBit (nP + i) := by
    change (a ^^^ (2 ^ (nP + nP) - 1)).testBit (nP + i) = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : nP + i < nP + nP := by omega
    simp [this]
  rw [hn1, hn2] at h
  cases d' <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;> simp_all

theorem sp_weaken (d' : Bool) (i : ℕ) (hi : i < nP) (a : ℕ) (ha : Bounded a)
    (h : (sp d' a).testBit i = true) : (sp true a).testBit i = true := by
  rw [sp_bit ha d' i hi] at h
  rw [sp_bit ha true i hi]
  cases d' <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;> simp_all

theorem cutN_bit (d : Bool) (l : List ℕ) (i : ℕ) :
    (cutN d l).testBit i = true ↔ ∃ w ∈ l, (sp d w).testBit i = true := by
  induction l with
  | nil => simp [show cutN d [] = 0 from rfl]
  | cons w ws ih =>
    change (sp d w ||| cutN d ws).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem cutN_ge (d : Bool) (l : List ℕ) (hl : ∀ w ∈ l, Bounded w) (i : ℕ) (hi : ¬ (i < nP)) :
    (cutN d l).testBit i = false := by
  induction l with
  | nil => simp [cutN]
  | cons w ws ih =>
    change (sp d w ||| cutN d ws).testBit i = false
    rw [Nat.testBit_or, sp_bit_ge (hl w (by simp)) d i hi, ih (fun x hx => hl x (by simp [hx]))]; rfl

theorem cutFull_of (d : Bool) (l : List ℕ) (hl : ∀ w ∈ l, Bounded w)
    (h : ∀ i < nP, ∃ w ∈ l, (sp d w).testBit i = true) : cutFull d l = true := by
  unfold cutFull; rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  change (cutN d l).testBit i = (2 ^ nP - 1).testBit i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < nP
  · simp [hi, (cutN_bit d l i).mpr (h i hi)]
  · simp [hi, cutN_ge d l hl i hi]

theorem memN_false (x : ℕ) : ∀ l : List ℕ, x ∉ l → memN x l = false
  | [], _ => rfl
  | y :: ys, h => by
    change Bool.rec (memN x ys) true (Nat.beq x y) = false
    have hne : Nat.beq x y = false := by
      cases hb : Nat.beq x y
      · rfl
      · exact absurd (List.mem_cons.mpr (Or.inl (Nat.eq_of_beq_eq_true hb))) h
    rw [hne]; exact memN_false x ys (fun hm => h (List.mem_cons_of_mem _ hm))

theorem revK_eq {α : Type} : ∀ l acc : List α, revK l acc = l.reverse ++ acc
  | [], acc => rfl
  | a :: l, acc => by change revK l (a :: acc) = _; rw [revK_eq l (a :: acc)]; simp

theorem opsN_comm (a b z : ℕ) (h : z ∈ opsN a b) : z ∈ opsN b a := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl
  · exact Or.inl (Nat.and_comm a b)
  · exact Or.inr (Nat.or_comm a b)

theorem forceN_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceN x f = f x := by
  cases x <;> rfl


def accOK (d : Bool) (acc : ℕ) (pre : List ℕ) : Prop := acc = cutN d pre

theorem accOK_nil (d : Bool) : accOK d 0 [] := rfl

theorem accOK_cons {d : Bool} {acc : ℕ} {pre : List ℕ} (h : accOK d acc pre) (x : ℕ) :
    accOK d (Nat.lor acc (sp d x)) (x :: pre) := by
  unfold accOK at h ⊢; rw [h]; change cutN d pre ||| sp d x = sp d x ||| cutN d pre
  exact Nat.or_comm _ _

def goodKidBin (e z x y : ℕ) (ws : List ℕ) (kx ky : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ,
    c = (e - kx.toNat - ky.toNat, z :: kept) ∧
    kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) ∧
    kept.length + 2 = ws.length + kx.toNat + ky.toNat

def goodKidUn (e z x : ℕ) (ws : List ℕ) (kx : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ,
    c = (e - kx.toNat, z :: kept) ∧
    kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) ∧
    kept.length + 1 = ws.length + kx.toNat

theorem goodKidBin_swap {e z x y : ℕ} {ws : List ℕ} {kx ky : Bool} {c : ℕ × List ℕ}
    (h : goodKidBin e z y x ws ky kx c) : goodKidBin e z x y ws kx ky c := by
  obtain ⟨kept, hc, hnd, hmem, hlen⟩ := h
  refine ⟨kept, ?_, hnd, fun v => ?_, by omega⟩
  · rw [hc]; congr 1; omega
  · rw [hmem]; tauto

theorem candPair_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (z : ℕ) (t0 : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (ht : c ∈ t0) :
    c ∈ candPair d e thr ws a b base rest z t0 := by
  unfold candPair; rw [forceN_eq]
  cases Nat.ble thr z; · exact ht
  cases Nat.beq z 0; swap; · exact ht
  cases isProper z; · exact ht
  cases memN z ws; swap; · exact ht
  dsimp only
  set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
  have m1 : c ∈ t1 := by
    dsimp only [t1]
    cases Nat.beq (Nat.lor (sp d z) base) fullM; exact ht; exact List.mem_cons_of_mem _ ht
  cases Nat.beq e 0; swap; · exact m1
  dsimp only
  set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
  have m2 : c ∈ t2 := by
    dsimp only [t2]
    cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM; exact m1; exact List.mem_cons_of_mem _ m1
  set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
  have m3 : c ∈ t3 := by
    dsimp only [t3]
    cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact m2; exact List.mem_cons_of_mem _ m2
  cases Nat.beq (Nat.pred e) 0; swap; · exact m3
  cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact m3; exact List.mem_cons_of_mem _ m3

theorem emitPair_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (hc : c ∈ tail) :
    c ∈ emitPair d e thr ws a b base rest tail :=
  candPair_mono _ _ _ _ _ _ _ _ _ _ (candPair_mono _ _ _ _ _ _ _ _ _ _ hc)

theorem emitPair_hit (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b z : ℕ) (rest : List ℕ)
    (ka kb : Bool) (tail : List (ℕ × List ℕ))
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN a b) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hperm : (a :: b :: rest).Perm ws)
    (hbase : base = cutN d rest) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ i < nP, (sp d z).testBit i = true ∨ (cutN d rest).testBit i = true ∨
      (ka = true ∧ (sp d a).testBit i = true) ∨ (kb = true ∧ (sp d b).testBit i = true)) :
    ∃ c, goodKidBin e z a b ws ka kb c ∧ c ∈ emitPair d e thr ws a b base rest tail := by
  have habr : (a :: b :: rest).Nodup := hperm.nodup_iff.mpr hnd
  have hab : a ≠ b := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
  have haR : a ∉ rest := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
  have hbR : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
  have hrnd : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
  have hlen : rest.length + 2 = ws.length := by simpa using hperm.length_eq
  have hmemR : ∀ v, v ∈ rest ↔ v ∈ ws ∧ v ≠ a ∧ v ≠ b := by
    intro v; constructor
    · intro hv; exact ⟨hperm.subset (by simp [hv]), fun e => haR (e ▸ hv), fun e => hbR (e ▸ hv)⟩
    · rintro ⟨hv, h1, h2⟩
      have := hperm.mem_iff.mpr hv; simp [h1, h2] at this; exact this
  have hrB : ∀ u ∈ rest, Bounded u := fun u hu => hwB u (hperm.subset (by simp [hu]))
  have haB : Bounded a := hwB a (hperm.subset (by simp))
  have hbB : Bounded b := hwB b (hperm.subset (by simp))
  have hble : Nat.ble thr z = true := Nat.ble_eq_true_of_le hthr
  have hz0 : Nat.beq z 0 = false := by
    cases hb : Nat.beq z 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hprop.1
  have hpr : isProper z = true := isProper_of hprop.1 hprop.2
  have hmemf : memN z ws = false := memN_false z ws hfresh
  have hitCand : ∀ t0 : List (ℕ × List ℕ),
      ∃ c, goodKidBin e z a b ws ka kb c ∧ c ∈ candPair d e thr ws a b base rest z t0 := by
    intro t0
    unfold candPair
    rw [forceN_eq, hble, hz0, hpr, hmemf]
    dsimp only
    have mkEq : ∀ (x : ℕ), (∀ i < nP, x.testBit i = true) → (∀ i, ¬ (i < nP) → x.testBit i = false) →
        Nat.beq x fullM = true := by
      intro x ht hf; rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
      change x.testBit i = (2 ^ nP - 1).testBit i; rw [Nat.testBit_two_pow_sub_one]
      by_cases hi : i < nP
      · simp [hi, ht i hi]
      · simp [hi, hf i hi]
    have hspz_ge : ∀ i, ¬ (i < nP) → (sp d z).testBit i = false := fun i hi => sp_bit_ge hzB d i hi
    have hbase_ge : ∀ i, ¬ (i < nP) → base.testBit i = false := fun i hi => hbase ▸ cutN_ge d rest hrB i hi
    have hspa_ge : ∀ i, ¬ (i < nP) → (sp d a).testBit i = false := fun i hi => sp_bit_ge haB d i hi
    have hspb_ge : ∀ i, ¬ (i < nP) → (sp d b).testBit i = false := fun i hi => sp_bit_ge hbB d i hi
    cases ka <;> cases kb
    · have hfull : Nat.beq (Nat.lor (sp d z) base) fullM = true := mkEq _ (fun i hi => by
        change (sp d z ||| base).testBit i = true; rw [Nat.testBit_or, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · cases h
        · cases h) (fun i hi => by
        change (sp d z ||| base).testBit i = false; rw [Nat.testBit_or, hspz_ge i hi, hbase_ge i hi]; rfl)
      refine ⟨(e, z :: rest), ⟨rest, by simp, hrnd, fun v => by simp [hmemR], by simp; omega⟩, ?_⟩
      set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
      have hm1 : (e, z :: rest) ∈ t1 := by dsimp only [t1]; rw [hfull]; exact List.mem_cons_self
      cases Nat.beq e 0; swap; · exact hm1
      dsimp only
      set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
      have hm2 : (e, z :: rest) ∈ t2 := by
        dsimp only [t2]
        cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM; exact hm1; exact List.mem_cons_of_mem _ hm1
      set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
      have hm3 : (e, z :: rest) ∈ t3 := by
        dsimp only [t3]
        cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact hm2; exact List.mem_cons_of_mem _ hm2
      cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
      cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM = true := mkEq _ (fun i hi => by
        change ((sp d z ||| base) ||| sp d b).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · cases h
        · exact Or.inr h) (fun i hi => by
        change ((sp d z ||| base) ||| sp d b).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspb_ge i hi]; rfl)
      rw [he0]; dsimp only
      refine ⟨(Nat.pred e, z :: b :: rest), ⟨b :: rest, by simp, List.nodup_cons.mpr ⟨hbR, hrnd⟩, fun v => ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, hmemR]; tauto
      · set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
        set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
        set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
        have hm3 : (Nat.pred e, z :: b :: rest) ∈ t3 := by dsimp only [t3]; rw [hfull]; exact List.mem_cons_self
        cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
        cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM = true := mkEq _ (fun i hi => by
        change ((sp d z ||| base) ||| sp d a).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨_, h⟩ | ⟨h, _⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · cases h) (fun i hi => by
        change ((sp d z ||| base) ||| sp d a).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi]; rfl)
      rw [he0]; dsimp only
      refine ⟨(Nat.pred e, z :: a :: rest), ⟨a :: rest, by simp, List.nodup_cons.mpr ⟨haR, hrnd⟩, fun v => ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, hmemR]; tauto
      · set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
        set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
        have hm2 : (Nat.pred e, z :: a :: rest) ∈ t2 := by dsimp only [t2]; rw [hfull]; exact List.mem_cons_self
        set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
        have hm3 : (Nat.pred e, z :: a :: rest) ∈ t3 := by
          dsimp only [t3]
          cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact hm2; exact List.mem_cons_of_mem _ hm2
        cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
        cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have he1 : Nat.beq (Nat.pred e) 0 = false := by
        cases hb : Nat.beq (Nat.pred e) 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp [Nat.pred_eq_sub_one] at this slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM = true := mkEq _ (fun i hi => by
        change (((sp d z ||| base) ||| sp d a) ||| sp d b).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h) (fun i hi => by
        change (((sp d z ||| base) ||| sp d a) ||| sp d b).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi, hspb_ge i hi]; rfl)
      rw [he0]; dsimp only; rw [he1, hfull]
      refine ⟨(Nat.pred (Nat.pred e), z :: a :: b :: rest), ⟨a :: b :: rest, by simp, habr, fun v => ?_, by simp; omega⟩, List.mem_cons_self⟩
      simp only [List.mem_cons, hmemR]; tauto
  unfold emitPair
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hitCand _
  · obtain ⟨c, hgood, hmem⟩ := hitCand tail
    exact ⟨c, hgood, candPair_mono _ _ _ _ _ _ _ _ _ _ hmem⟩

theorem innerK_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) :
    ∀ (post : List ℕ) (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ},
      c ∈ tail → c ∈ innerK d e thr ws a post acc pre tail
  | [], _, _, _, _, hc => hc
  | b :: post, acc, pre, tail, _, hc =>
    emitPair_mono d e thr ws a b _ _ _ (innerK_mono d e thr ws a post _ _ tail hc)

theorem cutN_revK (d : Bool) (pre post : List ℕ) :
    Nat.lor (cutN d pre) (cutN d post) = cutN d (revK pre post) := by
  rw [revK_eq]; apply Nat.eq_of_testBit_eq; intro i
  change (cutN d pre ||| cutN d post).testBit i = (cutN d (pre.reverse ++ post)).testBit i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Bool.or_eq_true, cutN_bit, cutN_bit, cutN_bit]
  simp only [List.mem_append, List.mem_reverse]; constructor
  · rintro (⟨w, hw, hb⟩ | ⟨w, hw, hb⟩)
    · exact ⟨w, Or.inl hw, hb⟩
    · exact ⟨w, Or.inr hw, hb⟩
  · rintro ⟨w, hw | hw, hb⟩
    · exact Or.inl ⟨w, hw, hb⟩
    · exact Or.inr ⟨w, hw, hb⟩

theorem innerK_hit (d : Bool) (e thr x y z : ℕ) (ws : List ℕ) (post : List ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hy : y ∈ post) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (x :: (pre ++ post)).Perm ws → accOK d acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ innerK d e thr ws x post acc pre tail := by
  induction post with
  | nil => simp at hy
  | cons b rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidBin e z x y ws kx ky c ∧
      c ∈ emitPair d e thr ws x b (Nat.lor acc (cutN d rest)) (revK pre rest)
        (innerK d e thr ws x rest (Nat.lor acc (sp d b)) (b :: pre) tail)
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hp : (x :: y :: revK pre rest).Perm ws := by
        rw [revK_eq]
        have p1 : (pre.reverse ++ rest).Perm (pre ++ rest) := (List.reverse_perm pre).append_right rest
        have p2 : (y :: (pre ++ rest)).Perm (pre ++ y :: rest) := List.perm_middle.symm
        exact ((p1.cons y).trans p2).cons x |>.trans hperm
      have hbase : Nat.lor acc (cutN d rest) = cutN d (revK pre rest) := by rw [hacc]; exact cutN_revK d pre rest
      have habr := hp.nodup_iff.mpr hnd
      have hxR : x ∉ revK pre rest := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
      have hyR : y ∉ revK pre rest := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hmemR : ∀ v, v ∈ revK pre rest ↔ v ∈ ws ∧ v ≠ x ∧ v ≠ y := by
        intro v; constructor
        · intro hv; exact ⟨hp.subset (by simp [hv]), fun e => hxR (e ▸ hv), fun e => hyR (e ▸ hv)⟩
        · rintro ⟨hv, h1, h2⟩; have := hp.mem_iff.mpr hv; simp [h1, h2] at this; exact this
      let kList : List ℕ :=
        (if kx = true then [x] else []) ++ (if ky = true then [y] else []) ++ revK pre rest
      have hkMem : ∀ v, v ∈ kList ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true) := by
        intro v; simp only [kList, List.mem_append, hmemR]
        cases kx <;> cases ky <;> simp <;> tauto
      refine emitPair_hit d e thr ws x y z (revK pre rest) kx ky _ hwB hzB hz hthr hprop hfresh hnd hp hbase slack ?_
      intro i hi
      obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · rw [hkMem] at hw
        rcases hw with ⟨hws, hnx, hny⟩ | ⟨rfl, hkx⟩ | ⟨rfl, hky⟩
        · exact Or.inr (Or.inl ((cutN_bit d _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx, hny⟩, hb⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hkx, hb⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hky, hb⟩))
    · have hp : (x :: ((b :: pre) ++ rest)).Perm ws :=
        (List.perm_middle.symm.cons x).trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hy' (Nat.lor acc (sp d b)) (b :: pre) tail hp (accOK_cons hacc b) slack cut
      exact ⟨c, hgood, emitPair_mono d e thr ws x b _ _ _ hmem⟩

theorem outerK_hit (d : Bool) (e thr x y z : ℕ) (ws : List ℕ) (post : List ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hx : x ∈ post) (hy : y ∈ post) (hne : x ≠ y) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK d acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ outerK d e thr ws post acc pre tail := by
  have cut_swap :
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) := by
    intro h kept hk; exact h kept (fun v => by rw [hk]; tauto)
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ innerK d e thr ws a rest acc pre
      (outerK d e thr ws rest (Nat.lor acc (sp d a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy' : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      have hp : (x :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
      exact innerK_hit d e thr x y z ws rest kx ky hwB hzB hz hthr hprop hfresh hnd hy' acc pre _ hp hacc slack cut
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hp : (y :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := innerK_hit d e thr y x z ws rest ky kx hwB hzB (opsN_comm x y z hz)
          hthr hprop hfresh hnd hx' acc pre _ hp hacc (by omega) (cut_swap cut)
        exact ⟨c, goodKidBin_swap hgood, hmem⟩
      · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := ih hx' hy' (Nat.lor acc (sp d a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
        exact ⟨c, hgood, innerK_mono d e thr ws a _ _ _ _ hmem⟩

theorem kidsBin_hit (d : Bool) (e h : ℕ) (tl : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ h :: tl, Bounded u) (hzB : Bounded z)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl) (hy : y ∈ h :: tl) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hprop : z ≠ 0 ∧ z ≠ allM) (hord : x = h ∨ y = h ∨ h ≤ z) (hfresh : z ∉ h :: tl)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) :
    ∃ c, goodKidBin e z x y (h :: tl) kx ky c ∧ c ∈ kidsBin d e (h :: tl) := by
  have cut_swap :
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) := by
    intro hc kept hk; exact hc kept (fun v => by rw [hk]; tauto)
  unfold kidsBin
  by_cases exh : x = h
  · subst exh
    have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
    exact innerK_hit d e 0 x y z (x :: tl) tl kx ky hwB hzB hz (Nat.zero_le _) hprop hfresh hnd hy' 0 [] _
      (by simp) (accOK_nil d) slack cut
  · by_cases eyh : y = h
    · subst eyh
      have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left hne
      obtain ⟨c, hgood, hmem⟩ := innerK_hit d e 0 y x z (y :: tl) tl ky kx hwB hzB (opsN_comm x y z hz)
        (Nat.zero_le _) hprop hfresh hnd hx' 0 [] _ (by simp) (accOK_nil d) (by omega) (cut_swap cut)
      exact ⟨c, goodKidBin_swap hgood, hmem⟩
    · have hle : h ≤ z := by rcases hord with r | r | r; exact absurd r exh; exact absurd r eyh; exact r
      have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left exh
      have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left eyh
      have hacc : accOK d (sp d h) [h] := by unfold accOK; change sp d h = sp d h ||| 0; simp
      obtain ⟨c, hgood, hmem⟩ := outerK_hit d e h x y z (h :: tl) tl kx ky hwB hzB hz hle hprop hfresh hnd hx' hy' hne
        (sp d h) [h] [] (by simp) hacc slack cut
      exact ⟨c, hgood, innerK_mono d e 0 (h :: tl) h _ _ _ _ hmem⟩

theorem kidsBinRoot_hit (d : Bool) (e : ℕ) (ws : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hnd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) :
    ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ kidsBinRoot d e ws :=
  outerK_hit d e 0 x y z ws ws kx ky hwB hzB hz (Nat.zero_le _) hprop hfresh hnd hx hy hne
    0 [] [] (by simp) (accOK_nil d) slack cut

theorem emitUn_mono (d' : Bool) (e thr : ℕ) (ws : List ℕ) (a base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (hc : c ∈ tail) :
    c ∈ emitUn d' e thr ws a base rest tail := by
  unfold emitUn; rw [forceN_eq]
  cases Nat.ble thr (negN a); · exact hc
  cases Nat.beq (negN a) 0; swap; · exact hc
  cases isProper (negN a); · exact hc
  cases memN (negN a) ws; swap; · exact hc
  dsimp only
  have m1 : c ∈ (Bool.rec tail ((e, negN a :: rest) :: tail) (Nat.beq (Nat.lor (sp d' (negN a)) base) fullM) : List (ℕ × List ℕ)) := by
    cases Nat.beq (Nat.lor (sp d' (negN a)) base) fullM; exact hc; exact List.mem_cons_of_mem _ hc
  cases Nat.beq e 0; swap; · exact m1
  dsimp only
  cases Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM; exact m1; exact List.mem_cons_of_mem _ m1

theorem emitUn_hit (d' : Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) (rest : List ℕ)
    (ka : Bool) (tail : List (ℕ × List ℕ))
    (hwB : ∀ u ∈ ws, Bounded u)
    (hthr : thr ≤ negN a) (hprop : negN a ≠ 0 ∧ negN a ≠ allM) (hfresh : negN a ∉ ws)
    (hnd : ws.Nodup) (hperm : (a :: rest).Perm ws)
    (hbase : base = cutN d' rest) (slack : ka.toNat ≤ e)
    (cut : ∀ i < nP, (sp d' (negN a)).testBit i = true ∨ (cutN d' rest).testBit i = true ∨
      (ka = true ∧ (sp d' a).testBit i = true)) :
    ∃ c, goodKidUn e (negN a) a ws ka c ∧ c ∈ emitUn d' e thr ws a base rest tail := by
  have har : (a :: rest).Nodup := hperm.nodup_iff.mpr hnd
  have haR : a ∉ rest := (List.nodup_cons.mp har).1
  have hrnd : rest.Nodup := (List.nodup_cons.mp har).2
  have hlen : rest.length + 1 = ws.length := by simpa using hperm.length_eq
  have hmemR : ∀ v, v ∈ rest ↔ v ∈ ws ∧ v ≠ a := by
    intro v; constructor
    · intro hv; exact ⟨hperm.subset (by simp [hv]), fun e => haR (e ▸ hv)⟩
    · rintro ⟨hv, h1⟩; have := hperm.mem_iff.mpr hv; simp [h1] at this; exact this
  have hrB : ∀ u ∈ rest, Bounded u := fun u hu => hwB u (hperm.subset (by simp [hu]))
  have haB : Bounded a := hwB a (hperm.subset (by simp))
  have hzB : Bounded (negN a) := bounded_negN haB
  have hble : Nat.ble thr (negN a) = true := Nat.ble_eq_true_of_le hthr
  have hz0 : Nat.beq (negN a) 0 = false := by
    cases hb : Nat.beq (negN a) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hprop.1
  have hpr : isProper (negN a) = true := isProper_of hprop.1 hprop.2
  have hmemf : memN (negN a) ws = false := memN_false (negN a) ws hfresh
  have mkEq : ∀ (x : ℕ), (∀ i < nP, x.testBit i = true) → (∀ i, ¬ (i < nP) → x.testBit i = false) →
      Nat.beq x fullM = true := by
    intro x ht hf; rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
    change x.testBit i = (2 ^ nP - 1).testBit i; rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < nP
    · simp [hi, ht i hi]
    · simp [hi, hf i hi]
  have hspz_ge : ∀ i, ¬ (i < nP) → (sp d' (negN a)).testBit i = false := fun i hi => sp_bit_ge hzB d' i hi
  have hbase_ge : ∀ i, ¬ (i < nP) → base.testBit i = false := fun i hi => hbase ▸ cutN_ge d' rest hrB i hi
  have hspa_ge : ∀ i, ¬ (i < nP) → (sp d' a).testBit i = false := fun i hi => sp_bit_ge haB d' i hi
  unfold emitUn; rw [forceN_eq, hble, hz0, hpr, hmemf]; dsimp only
  cases ka
  · have hfull : Nat.beq (Nat.lor (sp d' (negN a)) base) fullM = true := mkEq _ (fun i hi => by
      change (sp d' (negN a) ||| base).testBit i = true; rw [Nat.testBit_or, Bool.or_eq_true, hbase]
      rcases cut i hi with h | h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · cases h) (fun i hi => by
      change (sp d' (negN a) ||| base).testBit i = false; rw [Nat.testBit_or, hspz_ge i hi, hbase_ge i hi]; rfl)
    refine ⟨(e, negN a :: rest), ⟨rest, by simp, hrnd, fun v => by simp [hmemR], by simp; omega⟩, ?_⟩
    have hm1 : (e, negN a :: rest) ∈ (Bool.rec tail ((e, negN a :: rest) :: tail) (Nat.beq (Nat.lor (sp d' (negN a)) base) fullM) : List (ℕ × List ℕ)) := by
      rw [hfull]; exact List.mem_cons_self
    cases Nat.beq e 0; swap; · exact hm1
    dsimp only
    cases Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM; exact hm1; exact List.mem_cons_of_mem _ hm1
  · have he0 : Nat.beq e 0 = false := by
      cases hb : Nat.beq e 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
    have hfull : Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM = true := mkEq _ (fun i hi => by
      change ((sp d' (negN a) ||| base) ||| sp d' a).testBit i = true
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
      rcases cut i hi with h | h | ⟨_, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) (fun i hi => by
      change ((sp d' (negN a) ||| base) ||| sp d' a).testBit i = false
      rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi]; rfl)
    rw [he0]; dsimp only; rw [hfull]
    refine ⟨(Nat.pred e, negN a :: a :: rest), ⟨a :: rest, by simp, har, fun v => ?_, by simp; omega⟩, List.mem_cons_self⟩
    simp only [List.mem_cons, hmemR]; tauto

theorem unaryK_hit (d' : Bool) (e thr x : ℕ) (ws : List ℕ) (post : List ℕ) (kx : Bool)
    (hwB : ∀ u ∈ ws, Bounded u)
    (hthr : thr ≤ negN x) (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hfresh : negN x ∉ ws)
    (hnd : ws.Nodup) (hx : x ∈ post) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK d' acc pre → kx.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) →
      ∃ c, goodKidUn e (negN x) x ws kx c ∧ c ∈ unaryK d' e thr ws post acc pre tail := by
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidUn e (negN x) x ws kx c ∧
      c ∈ emitUn d' e thr ws a (Nat.lor acc (cutN d' rest)) (revK pre rest)
        (unaryK d' e thr ws rest (Nat.lor acc (sp d' a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hp : (x :: revK pre rest).Perm ws := by
        rw [revK_eq]
        have p1 : (pre.reverse ++ rest).Perm (pre ++ rest) := (List.reverse_perm pre).append_right rest
        have p2 : (x :: (pre ++ rest)).Perm (pre ++ x :: rest) := List.perm_middle.symm
        exact ((p1.cons x).trans p2).trans hperm
      have hbase : Nat.lor acc (cutN d' rest) = cutN d' (revK pre rest) := by rw [hacc]; exact cutN_revK d' pre rest
      have hxr := hp.nodup_iff.mpr hnd
      have hxR : x ∉ revK pre rest := (List.nodup_cons.mp hxr).1
      have hmemR : ∀ v, v ∈ revK pre rest ↔ v ∈ ws ∧ v ≠ x := by
        intro v; constructor
        · intro hv; exact ⟨hp.subset (by simp [hv]), fun e => hxR (e ▸ hv)⟩
        · rintro ⟨hv, h1⟩; have := hp.mem_iff.mpr hv; simp [h1] at this; exact this
      let kList : List ℕ := (if kx = true then [x] else []) ++ revK pre rest
      have hkMem : ∀ v, v ∈ kList ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true) := by
        intro v; simp only [kList, List.mem_append, hmemR]
        cases kx <;> simp <;> tauto
      refine emitUn_hit d' e thr ws x (revK pre rest) kx _ hwB hthr hprop hfresh hnd hp hbase slack ?_
      intro i hi
      obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · rw [hkMem] at hw
        rcases hw with ⟨hws, hnx⟩ | ⟨rfl, hkx⟩
        · exact Or.inr (Or.inl ((cutN_bit d' _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx⟩, hb⟩))
        · exact Or.inr (Or.inr ⟨hkx, hb⟩)
    · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hx' (Nat.lor acc (sp d' a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
      exact ⟨c, hgood, emitUn_mono d' e thr ws a _ _ _ hmem⟩

theorem kidsUn_hit (d' : Bool) (e h : ℕ) (tl : List ℕ) (x : ℕ) (kx : Bool)
    (hwB : ∀ u ∈ h :: tl, Bounded u)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl)
    (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hord : x = h ∨ h ≤ negN x) (hfresh : negN x ∉ h :: tl)
    (slack : kx.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) :
    ∃ c, goodKidUn e (negN x) x (h :: tl) kx c ∧ c ∈ kidsUn d' e (h :: tl) := by
  unfold kidsUn
  by_cases exh : x = h
  · subst exh
    have hmemR : ∀ v, v ∈ tl ↔ v ∈ x :: tl ∧ v ≠ x := by
      have hxT : x ∉ tl := (List.nodup_cons.mp hnd).1
      intro v; constructor
      · intro hv; exact ⟨List.mem_cons_of_mem _ hv, fun e => hxT (e ▸ hv)⟩
      · rintro ⟨hv, h1⟩; exact (List.mem_cons.mp hv).resolve_left h1
    let kList : List ℕ := (if kx = true then [x] else []) ++ tl
    have hkMem : ∀ v, v ∈ kList ↔ (v ∈ x :: tl ∧ v ≠ x) ∨ (v = x ∧ kx = true) := by
      intro v; simp only [kList, List.mem_append, hmemR]
      cases kx <;> simp <;> tauto
    refine emitUn_hit d' e 0 (x :: tl) x tl kx _ hwB (Nat.zero_le _) hprop hfresh hnd (.refl _) rfl slack ?_
    intro i hi
    obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hb
    · rw [hkMem] at hw
      rcases hw with ⟨hws, hnx⟩ | ⟨rfl, hkx⟩
      · exact Or.inr (Or.inl ((cutN_bit d' _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx⟩, hb⟩))
      · exact Or.inr (Or.inr ⟨hkx, hb⟩)
  · have hle : h ≤ negN x := hord.resolve_left exh
    have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left exh
    have hacc : accOK d' (sp d' h) [h] := by unfold accOK; change sp d' h = sp d' h ||| 0; simp
    obtain ⟨c, hgood, hmem⟩ := unaryK_hit d' e h x (h :: tl) tl kx hwB hle hprop hfresh hnd hx'
      (sp d' h) [h] [] (by simp) hacc slack cut
    exact ⟨c, hgood, emitUn_mono d' e 0 (h :: tl) h _ _ _ hmem⟩

theorem kidsUnRoot_hit (d' : Bool) (e : ℕ) (ws : List ℕ) (x : ℕ) (kx : Bool)
    (hwB : ∀ u ∈ ws, Bounded u)
    (hnd : ws.Nodup) (hx : x ∈ ws)
    (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hfresh : negN x ∉ ws)
    (slack : kx.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) :
    ∃ c, goodKidUn e (negN x) x ws kx c ∧ c ∈ kidsUnRoot d' e ws :=
  unaryK_hit d' e 0 x ws ws kx hwB (Nat.zero_le _) hprop hfresh hnd hx
    0 [] [] (by simp) (accOK_nil d') slack cut


inductive Step where
  | un (a z : ℕ) : Step
  | bi (a b z : ℕ) : Step
  deriving DecidableEq

def Step.out : Step → ℕ
  | .un _ z => z
  | .bi _ _ z => z

def Step.uses (g : Step) (v : ℕ) : Prop :=
  match g with
  | .un a _ => v = a
  | .bi a b _ => v = a ∨ v = b

def Step.isNot : Step → ℕ
  | .un _ _ => 1
  | .bi _ _ _ => 0

def Step.ok (av : Finset ℕ) : Step → Prop
  | .un a z => a ∈ av ∧ z = negN a ∧ z ≠ 0 ∧ z ≠ allM
  | .bi a b z => a ∈ av ∧ b ∈ av ∧ a ≠ b ∧ z ∈ opsN a b ∧ z ≠ 0 ∧ z ≠ allM

def notCount : List Step → ℕ
  | [] => 0
  | g :: L => g.isNot + notCount L

def run (t : ℕ) : Finset ℕ → List Step → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.ok av ∧ run t (insert g.out av) L

def used (t : ℕ) : List Step → ℕ → Prop
  | [], v => v = t
  | g :: L, v => g.uses v ∨ used t L v

def tight (t : ℕ) : Finset ℕ → List Step → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.ok av ∧ g.out ∉ av ∧ used t L g.out ∧ tight t (insert g.out av) L

def normal : Finset ℕ → List Step → Prop
  | _, [] => True
  | av, g :: L =>
    (∀ g2 ∈ L.head?, ¬ (g2.ok av ∧ g2.out < g.out)) ∧ normal (insert g.out av) L

theorem run_sub (t : ℕ) : ∀ (L : List Step) (av av' : Finset ℕ),
    av ⊆ av' → run t av L → run t av' L
  | [], _, _, hsub, ht => hsub ht
  | .un a z :: L, _, _, hsub, ⟨⟨ha, hz, h0, h1⟩, hr⟩ =>
    ⟨⟨hsub ha, hz, h0, h1⟩, run_sub t L _ _ (Finset.insert_subset_insert z hsub) hr⟩
  | .bi a b z :: L, _, _, hsub, ⟨⟨ha, hb, hab, hz, h0, h1⟩, hr⟩ =>
    ⟨⟨hsub ha, hsub hb, hab, hz, h0, h1⟩, run_sub t L _ _ (Finset.insert_subset_insert z hsub) hr⟩

theorem run_bounded (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ),
    (∀ u ∈ av, Bounded u) → run t av L → ∀ g ∈ L, Bounded g.out
  | [], _, _, _, _, hm => by simp at hm
  | .un a z :: L, av, hav, ⟨⟨ha, hz, _, _⟩, hr⟩, g, hm => by
    have hzB : Bounded z := hz ▸ bounded_negN (hav a ha)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hzB
    · exact run_bounded t L (insert z av) (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hzB
        · exact hav u hu') hr g hm'
  | .bi a b z :: L, av, hav, ⟨⟨ha, hb, _, hz, _, _⟩, hr⟩, g, hm => by
    have hzB : Bounded z := by
      simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact bounded_and (hav a ha)
      · exact bounded_or (hav a ha) (hav b hb)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hzB
    · exact run_bounded t L (insert z av) (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hzB
        · exact hav u hu') hr g hm'

theorem run_used_drop (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ) (w : ℕ),
    ¬ used t L w → run t (insert w av) L → run t av L
  | [], av, w, hu, ht => (Finset.mem_insert.mp ht).resolve_left (fun e => hu e.symm)
  | .un a z :: L, av, w, hu, ⟨⟨ha, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl e.symm)
    have hu' : ¬ used t L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact run_used_drop t L (insert z av) w hu' hr
  | .bi a b z :: L, av, w, hu, ⟨⟨ha, hb, hab, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl (Or.inl e.symm))
    have hb' : b ≠ w := fun e => hu (Or.inl (Or.inr e.symm))
    have hu' : ¬ used t L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', (Finset.mem_insert.mp hb).resolve_left hb', hab, hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact run_used_drop t L (insert z av) w hu' hr

theorem run_of_tight (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ), tight t av L → run t av L
  | [], _, h => h
  | _ :: L, _, ⟨hok, _, _, ht⟩ => ⟨hok, run_of_tight t L _ ht⟩

theorem tighten (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ), run t av L →
    ∃ L', L'.length ≤ L.length ∧ notCount L' ≤ notCount L ∧ tight t av L' := by
  intro L
  induction L with
  | nil => intro av h; exact ⟨[], Nat.le_refl _, Nat.le_refl _, h⟩
  | cons g L ih =>
    intro av ⟨hok, hr⟩
    obtain ⟨L', hl, hn, ht⟩ := ih (insert g.out av) hr
    by_cases hmem : g.out ∈ av
    · rw [Finset.insert_eq_of_mem hmem] at ht
      exact ⟨L', by simp; omega, by simp [notCount]; omega, ht⟩
    · by_cases hu : used t L' g.out
      · exact ⟨g :: L', by simp; omega, by simp [notCount]; omega, hok, hmem, hu, ht⟩
      · have hr' := run_used_drop t L' av g.out hu (run_of_tight t L' _ ht)
        have aux : ∀ n (M : List Step) (av0 : Finset ℕ), M.length ≤ n → run t av0 M →
            ∃ M', M'.length ≤ M.length ∧ notCount M' ≤ notCount M ∧ tight t av0 M' := by
          intro n; induction n with
          | zero =>
            intro M av0 hM hr0
            cases M with
            | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
            | cons _ _ => simp at hM
          | succ n ihn =>
            intro M av0 hM hr0
            cases M with
            | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
            | cons g0 M0 =>
              obtain ⟨hok0, hr1⟩ := hr0
              obtain ⟨M1, hM1, hn1, ht1⟩ := ihn M0 (insert g0.out av0) (by simp at hM; omega) hr1
              by_cases hm0 : g0.out ∈ av0
              · rw [Finset.insert_eq_of_mem hm0] at ht1
                exact ⟨M1, by simp; omega, by simp [notCount]; omega, ht1⟩
              · by_cases hu0 : used t M1 g0.out
                · exact ⟨g0 :: M1, by simp; omega, by simp [notCount]; omega, hok0, hm0, hu0, ht1⟩
                · obtain ⟨M2, hM2, hn2, ht2⟩ := ihn M1 av0 (by simp at hM; omega)
                    (run_used_drop t M1 av0 g0.out hu0 (run_of_tight t M1 _ ht1))
                  exact ⟨M2, by simp; omega, by simp [notCount]; omega, ht2⟩
        obtain ⟨M', hM', hnM', htM'⟩ := aux L'.length L' av (Nat.le_refl _) hr'
        exact ⟨M', by simp; omega, by simp [notCount]; omega, htM'⟩

def invs : List Step → ℕ
  | [] => 0
  | g :: L => (L.filter (fun g2 => decide (g2.out < g.out))).length + invs L

theorem swap_invs (g1 g2 : Step) (L : List Step) (h : g2.out < g1.out) :
    invs (g2 :: g1 :: L) < invs (g1 :: g2 :: L) := by
  have h1 : decide (g2.out < g1.out) = true := decide_eq_true h
  have h2 : decide (g1.out < g2.out) = false := decide_eq_false (Nat.not_lt_of_gt h)
  simp only [invs, List.filter_cons, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
  omega

theorem step_ok_mono {av av' : Finset ℕ} {g : Step} (hsub : av ⊆ av') (h : g.ok av) : g.ok av' := by
  cases g with
  | un a z => exact ⟨hsub h.1, h.2⟩
  | bi a b z => exact ⟨hsub h.1, hsub h.2.1, h.2.2⟩

theorem not_uses_of_ok_fresh {av : Finset ℕ} {g1 g2 : Step} (hfresh : g1.out ∉ av) (hok : g2.ok av) :
    ¬ g2.uses g1.out := by
  cases g2 with
  | un a z => intro h; exact hfresh (h ▸ hok.1)
  | bi a b z => rintro (h | h); exact hfresh (h ▸ hok.1); exact hfresh (h ▸ hok.2.1)

theorem used_iff (t : ℕ) (L : List Step) (v : ℕ) : used t L v ↔ v = t ∨ ∃ g ∈ L, g.uses v := by
  induction L with
  | nil => simp [used]
  | cons g L ih => simp [used, ih]; tauto

theorem used_perm {t : ℕ} {L1 L2 : List Step} (hp : L1.Perm L2) (v : ℕ) : used t L1 v ↔ used t L2 v := by
  simp only [used_iff]
  constructor
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mp hg, hu⟩
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mpr hg, hu⟩

theorem notCount_perm {L1 L2 : List Step} (hp : L1.Perm L2) : notCount L1 = notCount L2 := by
  induction hp with
  | nil => rfl
  | cons g _ ih => simp [notCount, ih]
  | swap g1 g2 _ => simp [notCount]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sort_normal_tight (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ),
    tight t av L → ∃ L', L'.length = L.length ∧ notCount L' = notCount L ∧ tight t av L' ∧ normal av L' := by
  have aux : ∀ (m : ℕ) (L : List Step) (av : Finset ℕ),
      invs L ≤ m → tight t av L →
      ∃ L', L'.Perm L ∧ tight t av L' ∧ normal av L' := by
    intro m; induction m with
    | zero =>
      intro L av hm ht
      refine ⟨L, List.Perm.refl _, ht, ?_⟩
      clear ht
      induction L generalizing av with
      | nil => trivial
      | cons g1 L ih =>
        simp only [invs, Nat.le_zero, Nat.add_eq_zero_iff] at hm
        refine ⟨?_, ih (insert g1.out av) (by omega)⟩
        cases L with
        | nil => simp
        | cons g2 L' =>
          intro g hg hbad
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
          subst hg
          have hc := hm.1
          simp only [List.filter_cons, decide_eq_true hbad.2, ite_true, List.length_cons] at hc
          omega
    | succ m ih =>
      have step : ∀ (L : List Step) (av : Finset ℕ), tight t av L →
          (∃ L', L'.Perm L ∧ tight t av L' ∧ invs L' < invs L) ∨ normal av L := by
        intro L
        induction L with
        | nil => intro _ _; exact Or.inr trivial
        | cons g1 L ihL =>
          intro av ht
          cases L with
          | nil => exact Or.inr ⟨by simp, trivial⟩
          | cons g2 L' =>
            by_cases hbad : g2.ok av ∧ g2.out < g1.out
            · left
              obtain ⟨hok1, hf1, hu1, hok2, hf2, hu2, ht'⟩ := ht
              have hnu : ¬ g2.uses g1.out := not_uses_of_ok_fresh hf1 hbad.1
              have hu1' : used t L' g1.out := hu1.resolve_left hnu
              have hne : g2.out ≠ g1.out := fun e => hf2 (e ▸ Finset.mem_insert_self _ _)
              have hf2' : g2.out ∉ av := fun hm => hf2 (Finset.mem_insert_of_mem hm)
              have hf1' : g1.out ∉ insert g2.out av := by
                intro hm; rcases Finset.mem_insert.mp hm with e | hm
                · exact hne e.symm
                · exact hf1 hm
              refine ⟨g2 :: g1 :: L', List.Perm.swap g1 g2 L', ?_, swap_invs g1 g2 L' hbad.2⟩
              refine ⟨hbad.1, hf2', Or.inr hu2, step_ok_mono (Finset.subset_insert _ _) hok1, hf1', hu1', ?_⟩
              simpa [Finset.insert_comm] using ht'
            · rcases ihL (insert g1.out av) ht.2.2.2 with ⟨L2, hp2, ht2, hi2⟩ | hno
              · left
                have hfl : (L2.filter (fun g => decide (g.out < g1.out))).length =
                    ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length :=
                  (hp2.filter _).length_eq
                refine ⟨g1 :: L2, hp2.cons g1, ⟨ht.1, ht.2.1, (used_perm hp2 g1.out).mpr ht.2.2.1, ht2⟩, ?_⟩
                show (L2.filter (fun g => decide (g.out < g1.out))).length + invs L2 <
                  ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length + invs (g2 :: L')
                rw [hfl]; omega
              · exact Or.inr ⟨by intro g hg; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg; subst hg; exact hbad, hno⟩
      intro L av hm ht
      rcases step L av ht with ⟨L1, hp1, ht1, hi1⟩ | hno
      · obtain ⟨L2, hp2, ht2, hn2⟩ := ih L1 av (by omega) ht1
        exact ⟨L2, hp2.trans hp1, ht2, hn2⟩
      · exact ⟨L, List.Perm.refl _, ht, hno⟩
  intro L av ht
  obtain ⟨L', hp, ht', hn⟩ := aux (invs L) L av (Nat.le_refl _) ht
  exact ⟨L', hp.length_eq, notCount_perm hp, ht', hn⟩

theorem run_sep_t (i : ℕ) (hi : i < nP) :
    ∀ (L : List Step) (av : Finset ℕ),
      (∀ u ∈ av, Bounded u) → run fullM av L →
      ∃ w ∈ av, used fullM L w ∧ (sp (Nat.ble 1 (notCount L)) w).testBit i = true := by
  intro L
  induction L with
  | nil =>
    intro av _ hr
    have hD : (sp false fullM).testBit i = true := by
      rw [sp_bit bounded_fullM false i hi]
      change (2 ^ nP - 1).testBit i && !(2 ^ nP - 1).testBit (nP + i) = true
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      have hge : ¬ (nP + i < nP) := by omega
      simp [hi, hge]
    exact ⟨fullM, hr, rfl, hD⟩
  | cons g L ih =>
    intro av hav ⟨hok, hr⟩
    have hzB : Bounded g.out := by
      cases g with
      | un a z => exact hok.2.1 ▸ bounded_negN (hav a hok.1)
      | bi a b z =>
        have hz := hok.2.2.2.1
        simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact bounded_and (hav a hok.1)
        · exact bounded_or (hav a hok.1) (hav b hok.2.1)
    have hav' : ∀ u ∈ insert g.out av, Bounded u := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hzB
      · exact hav u hu'
    obtain ⟨w, hw, hu, hp⟩ := ih (insert g.out av) hav' hr
    cases g with
    | un a z =>
      have hble : Nat.ble 1 (notCount (.un a z :: L)) = true := by
        simp [notCount, Step.isNot]
      rw [hble]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨a, hok.1, Or.inl rfl, un_sep _ i hi a (hav a hok.1) (hok.2.1 ▸ hp)⟩
      · exact ⟨w, hw', Or.inr hu, sp_weaken _ i hi w (hav w hw') hp⟩
    | bi a b z =>
      have hble : Nat.ble 1 (notCount (.bi a b z :: L)) = Nat.ble 1 (notCount L) := by
        simp [notCount, Step.isNot]
      rw [hble]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rcases ops_sep _ i hi a b w (hav a hok.1) (hav b hok.2.1) hok.2.2.2.1 hp with h | h
        · exact ⟨a, hok.1, Or.inl (Or.inl rfl), h⟩
        · exact ⟨b, hok.2.1, Or.inl (Or.inr rfl), h⟩
      · exact ⟨w, hw', Or.inr hu, hp⟩

theorem single_of {t : ℕ} {ws : List ℕ} (hn : ws.Nodup) (ht : t ∈ ws) (h : ∀ v ∈ ws, v = t) : ws = [t] := by
  have sub : ws.toFinset ⊆ {t} := fun v hv => Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at c
  match ws, ht, h, c with
  | [w], _, h, _ => rw [h w (by simp)]
  | _ :: _ :: _, _, _, c => simp at c

theorem short_of2 {a b : ℕ} {ws : List ℕ} (ka kb : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, (v = a ∧ ka = false) ∨ (v = b ∧ kb = false)) : ws.length + ka.toNat + kb.toNat ≤ 2 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) ∪ (if kb = false then {b} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  have u := Finset.card_union_le (if ka = false then ({a} : Finset ℕ) else ∅) (if kb = false then {b} else ∅)
  cases ka <;> cases kb <;> simp at c u ⊢ <;> omega

theorem short_of1 {a : ℕ} {ws : List ℕ} (ka : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, v = a ∧ ka = false) : ws.length + ka.toNat ≤ 1 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩; simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  cases ka <;> simp at c ⊢ <;> omega

theorem frontier_card (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ) (ws : List ℕ), tight t av L → ws.Nodup →
    (∀ v ∈ ws, v ∈ av ∧ used t L v) → ws.length + notCount L ≤ L.length + 1 := by
  intro L
  induction L with
  | nil =>
    intro av ws _ hn hm
    cases ws with
    | nil => simp [notCount]
    | cons w l =>
      have e := single_of hn ((hm w (by simp)).2 ▸ List.mem_cons_self) (fun v hv => (hm v hv).2)
      rw [e]; simp [notCount]
  | cons g L ih =>
    intro av ws ht hn hm
    classical
    have hz : g.out ∉ ws := fun h => ht.2.1 (hm _ h).1
    have c1 := ih (insert g.out av) (g.out :: ws.filter (fun v => decide (used t L v))) ht.2.2.2
      (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem (hm v this.1).1, of_decide_eq_true this.2⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L v))
    cases g with
    | un a z =>
      have c2 := short_of1 (a := a) false (hn.filter (fun v => !decide (used t L v)))
        (by
          intro v hv
          have hv' := List.mem_filter.mp hv
          have nu : ¬ used t L v := by simpa using hv'.2
          exact ⟨(hm v hv'.1).2.resolve_right nu, rfl⟩)
      simp only [List.length_cons, notCount, Step.isNot] at c1 c2 ⊢; omega
    | bi a b z =>
      have c2 := short_of2 (a := a) (b := b) false false (hn.filter (fun v => !decide (used t L v)))
        (by
          intro v hv
          have hv' := List.mem_filter.mp hv
          have nu : ¬ used t L v := by simpa using hv'.2
          rcases (hm v hv'.1).2.resolve_right nu with e | e
          · exact Or.inl ⟨e, rfl⟩
          · exact Or.inr ⟨e, rfl⟩)
      simp only [List.length_cons, notCount, Step.isNot] at c1 c2 ⊢; omega

theorem step_child_bi (av : Finset ℕ) (a b z : ℕ) (L' : List Step) (ws : List ℕ) (e k : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (ht : tight fullM av (.bi a b z :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM (.bi a b z :: L') v)
    (he : e + ws.length + notCount (.bi a b z :: L') = k + 2) :
    ∃ ka kb : Bool, ka.toNat + kb.toNat ≤ e ∧ a ∈ ws ∧ b ∈ ws ∧ z ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
        (∀ i < nP, ∃ w ∈ z :: kept, (sp (Nat.ble 1 (notCount L')) w).testBit i = true) ∧
        (kept.Nodup → (z :: kept).Nodup) ∧
        (∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v) := by
  classical
  have ha : a ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl (Or.inl rfl)⟩
  have hb : b ∈ ws := (hm _).mpr ⟨ht.1.2.1, Or.inl (Or.inr rfl)⟩
  have hz : z ∉ ws := fun h => ht.2.1 ((hm _).mp h).1
  have hzB : Bounded z := by
    have hz' := ht.1.2.2.2.1
    simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl
    · exact bounded_and (hav a ht.1.1)
    · exact bounded_or (hav a ht.1.1) (hav b ht.1.2.1)
  have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hzB
    · exact hav u hu'
  refine ⟨decide (used fullM L' a), decide (used fullM L' b), ?_, ha, hb, hz, ?_⟩
  · have c1 := frontier_card fullM L' (insert z av) (z :: ws.filter (fun v => decide (used fullM L' v)))
      ht.2.2.2 (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of2 (a := a) (b := b) (decide (used fullM L' a)) (decide (used fullM L' b))
      (hn.filter (fun v => !decide (used fullM L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used fullM L' v := by simpa using hv'.2
        rcases ((hm v).mp hv'.1).2.resolve_right nu with e | e
        · exact Or.inl ⟨e, by rw [← e]; simpa using nu⟩
        · exact Or.inr ⟨e, by rw [← e]; simpa using nu⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used fullM L' v))
    simp only [List.length_cons, notCount, Step.isNot] at c1 he; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used fullM L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with (e | e) | e
          · exact absurd e h2
          · exact absurd e h3
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
        · exact ⟨ht.1.2.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = a
        · exact Or.inr (Or.inl ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩)
        · by_cases e2 : v = b
          · exact Or.inr (Or.inr ⟨e2, by rw [← e2]; exact decide_eq_true h2⟩)
          · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr h2⟩, e1, e2⟩
    have mem : ∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ht.2.2.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => ht.2.1 ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L' (insert z av) hav' (run_of_tight fullM L' _ ht.2.2.2)
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

theorem step_child_un (av : Finset ℕ) (a z : ℕ) (L' : List Step) (ws : List ℕ) (e k : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (ht : tight fullM av (.un a z :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM (.un a z :: L') v)
    (he : e + ws.length + notCount (.un a z :: L') = k + 2) :
    ∃ ka : Bool, ka.toNat ≤ e ∧ a ∈ ws ∧ z ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a) ∨ (v = a ∧ ka = true)) →
        (∀ i < nP, ∃ w ∈ z :: kept, (sp (Nat.ble 1 (notCount L')) w).testBit i = true) ∧
        (kept.Nodup → (z :: kept).Nodup) ∧
        (∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v) := by
  classical
  have ha : a ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl rfl⟩
  have hz : z ∉ ws := fun h => ht.2.1 ((hm _).mp h).1
  have hzB : Bounded z := ht.1.2.1 ▸ bounded_negN (hav a ht.1.1)
  have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hzB
    · exact hav u hu'
  refine ⟨decide (used fullM L' a), ?_, ha, hz, ?_⟩
  · have c1 := frontier_card fullM L' (insert z av) (z :: ws.filter (fun v => decide (used fullM L' v)))
      ht.2.2.2 (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of1 (a := a) (decide (used fullM L' a))
      (hn.filter (fun v => !decide (used fullM L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used fullM L' v := by simpa using hv'.2
        have e := ((hm v).mp hv'.1).2.resolve_right nu
        exact ⟨e, by rw [← e]; simpa using nu⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used fullM L' v))
    simp only [List.length_cons, notCount, Step.isNot] at c1 he; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used fullM L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with e | e
          · exact absurd e h2
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = a
        · exact Or.inr ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩
        · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr h2⟩, e1⟩
    have mem : ∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ht.2.2.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => ht.2.1 ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L' (insert z av) hav' (run_of_tight fullM L' _ ht.2.2.2)
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

theorem isGoal_single : isGoal [fullM] = true := by
  change Nat.beq fullM fullM = true; exact Nat.beq_refl _

theorem anyK_of_mem (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (d : ℕ × List ℕ)
    (hm : d ∈ l) (hf : f d.1 d.2 = true) : anyK f l = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    change Bool.rec (anyK f xs) true (f x.1 x.2) = true
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hf]
    · cases f x.1 x.2
      · exact ih hm'
      · rfl

theorem normal_head_ord {av : Finset ℕ} {g : Step} {L' : List Step}
    (hno : ∀ g2 ∈ L'.head?, ¬ (g2.ok av ∧ g2.out < g.out))
    (ht : tight fullM (insert g.out av) L') :
    ∀ g2 ∈ L'.head?, g2.uses g.out ∨ g.out ≤ g2.out := by
  intro g2 hg2
  have nn := hno g2 hg2
  cases L' with
  | nil => simp at hg2
  | cons g2' L'' =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
    subst hg2
    have hok := ht.1
    cases g2' with
    | un a z =>
      by_cases c1 : a = g.out
      · exact Or.inl c1.symm
      · right; apply Nat.le_of_not_lt; intro lt
        exact nn ⟨⟨(Finset.mem_insert.mp hok.1).resolve_left c1, hok.2⟩, lt⟩
    | bi a b z =>
      by_cases c1 : a = g.out
      · exact Or.inl (Or.inl c1.symm)
      · by_cases c2 : b = g.out
        · exact Or.inl (Or.inr c2.symm)
        · right; apply Nat.le_of_not_lt; intro lt
          exact nn ⟨⟨(Finset.mem_insert.mp hok.1).resolve_left c1,
            (Finset.mem_insert.mp hok.2.1).resolve_left c2, hok.2.2⟩, lt⟩

theorem anyK_append_false (f : ℕ → List ℕ → Bool) : ∀ l1 l2 : List (ℕ × List ℕ), anyK f l1 = false →
    anyK f l2 = false → anyK f (l1 ++ l2) = false := by
  intro l1
  induction l1 with
  | nil => intro _ _ h2; exact h2
  | cons d l1 ih =>
    intro l2 h1 h2
    change Bool.rec (anyK f l1) true (f d.1 d.2) = false at h1
    change Bool.rec (anyK f (l1 ++ l2)) true (f d.1 d.2) = false
    cases hd : f d.1 d.2
    · rw [hd] at h1; exact ih l2 h1 h2
    · rw [hd] at h1; exact absurd h1 (by simp)

theorem chainK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (s n s2 : ℕ) (he : s + n = s2)
    (h1 : anyK f ((l.drop s).take n) = false) (h2 : anyK f (l.drop s2) = false) :
    anyK f (l.drop s) = false := by
  have hd : (l.drop s).drop n = l.drop s2 := by rw [List.drop_drop, he]
  rw [← List.take_append_drop n (l.drop s), hd]
  exact anyK_append_false f _ _ h1 h2

def evalGate (w : List ℕ) (g : Gate) : ℕ :=
  match g.op, g.inputs with
  | .and, [] => allM
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => Nat.land (w.getD i 0) (w.getD j 0)
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => Nat.lor (w.getD i 0) (w.getD j 0)
  | .not, [] => allM
  | .not, i :: _ => negN (w.getD i 0)
  | _, _ => 0

def evalGates (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun acc g => acc ++ [evalGate acc g]) w

theorem getD_mem_prop {P : ℕ → Prop} {w : List ℕ} (hw : ∀ u ∈ w, P u) (h0 : P 0) (i : ℕ) :
    P (w.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact h0
  | some u => exact hw u (List.mem_of_getElem? h)

theorem evalGate_bounded {w : List ℕ} (hb : ∀ u ∈ w, Bounded u) (g : Gate) :
    Bounded (evalGate w g) := by
  obtain ⟨op, ins⟩ := g
  cases op <;> cases ins with
  | nil => first | exact bounded_zero | exact bounded_allM
  | cons i ins =>
    cases ins with
    | nil =>
      first
      | exact bounded_zero
      | exact getD_mem_prop hb bounded_zero i
      | exact bounded_negN (getD_mem_prop hb bounded_zero i)
    | cons j ins =>
      first
      | exact bounded_zero
      | exact bounded_and (getD_mem_prop hb bounded_zero i)
      | exact bounded_or (getD_mem_prop hb bounded_zero i) (getD_mem_prop hb bounded_zero j)
      | exact bounded_negN (getD_mem_prop hb bounded_zero i)

theorem evalGates_bounded (gs : List Gate) :
    ∀ w : List ℕ, (∀ u ∈ w, Bounded u) → ∀ u ∈ evalGates gs w, Bounded u := by
  induction gs with
  | nil => intro w hb; exact hb
  | cons g gs ih =>
    intro w hb
    apply ih (w ++ [evalGate w g])
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hb u hu
    · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hb g

theorem getD_map_bit (w : List ℕ) (b i : ℕ) :
    (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? with
  | none => simp
  | some u => rfl

theorem evalGate_bit {b : ℕ} (hb : b < nP + nP) (w : List ℕ) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (evalGate w g).testBit b =
      g.op.eval (g.inputs.map (fun i => (w.map (fun x => x.testBit b)).getD i false)) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  have hallB : allM.testBit b = true := by
    change (2 ^ (nP + nP) - 1).testBit b = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb
  rcases hop with rfl | rfl | rfl
  · match ins, hlen with
    | [], _ => exact hallB
    | [i], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.all_cons, List.all_nil, id, Bool.and_true]
    | [i, j], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.all_cons, List.all_nil, id, Bool.and_true]; exact Nat.testBit_and _ _ _
  · match ins, hlen with
    | [], _ => simp [evalGate, GateOp.eval]
    | [i], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.any_cons, List.any_nil, id, Bool.or_false]
    | [i, j], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.any_cons, List.any_nil, id, Bool.or_false]; exact Nat.testBit_or _ _ _
  · match ins, hlen with
    | [], _ =>
      change allM.testBit b = true
      exact hallB
    | [i], _ =>
      simp only [evalGate, GateOp.eval, List.map_cons, List.map_nil, getD_map_bit, negN]
      change (w.getD i 0 ^^^ allM).testBit b = _
      rw [Nat.testBit_xor, hallB]; cases (w.getD i 0).testBit b <;> rfl
    | [i, j], _ =>
      simp only [evalGate, GateOp.eval, List.map_cons, List.map_nil, getD_map_bit, negN]
      change (w.getD i 0 ^^^ allM).testBit b = _
      rw [Nat.testBit_xor, hallB]; cases (w.getD i 0).testBit b <;> rfl

theorem evalGates_bit {b : ℕ} (hb : b < nP + nP) (gs : List Gate) :
    ∀ w : List ℕ, (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
      (evalGates gs w).map (fun x => x.testBit b) =
        gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map (fun i => acc.getD i false))])
          (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih =>
    intro w hg
    change (evalGates gs (w ++ [evalGate w g])).map _ = _
    rw [ih (w ++ [evalGate w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, evalGate_bit hb w g (hg g List.mem_cons_self)]

def holds (av : Finset ℕ) (u : ℕ) : Prop := u = 0 ∨ u = allM ∨ u ∈ av

theorem compile_all (hnP : 0 < nP) (allowNot : Bool) (gs : List Gate) (out : ℕ) :
    ∀ (w : List ℕ) (av : Finset ℕ),
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ (allowNot = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2) →
      (∀ u ∈ w, Bounded u) → (∀ u ∈ w, holds av u) →
      (evalGates gs w).getD out 0 = fullM →
      ∃ L : List Step, L.length ≤ gs.length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
  induction gs with
  | nil =>
    intro w av _ _ hw hout
    have hf : holds av fullM := hout ▸ getD_mem_prop hw (.inl rfl) out
    have hne0 : fullM ≠ 0 := by
      intro h; have := congrArg (fun n => n.testBit 0) h
      change (2 ^ nP - 1).testBit 0 = false at this
      rw [Nat.testBit_two_pow_sub_one] at this; simp [hnP] at this
    have hneA : fullM ≠ allM := by
      intro h; have := congrArg (fun n => n.testBit nP) h
      change (2 ^ nP - 1).testBit nP = (2 ^ (nP + nP) - 1).testBit nP at this
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at this
      have h2 : nP < nP + nP := by omega
      simp [h2] at this
    rcases hf with h | h | h
    · exact absurd h hne0
    · exact absurd h hneA
    · exact ⟨[], Nat.le_refl _, fun _ => rfl, h⟩
  | cons g gs ih =>
    intro w av hg hb hw hout
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have hbw : ∀ u ∈ w ++ [evalGate w g], Bounded u := by
      intro u hu; rcases List.mem_append.mp hu with hu | hu
      · exact hb u hu
      · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hb g
    have stay : holds av (evalGate w g) →
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      intro hz
      obtain ⟨L, hl, hn, hr⟩ := ih (w ++ [evalGate w g]) av hgs hbw (fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hz) hout
      exact ⟨L, by simp; omega, hn, hr⟩
    have stepBi (a b z : ℕ) (ha : a ∈ av) (hb' : b ∈ av) (hab : a ≠ b) (hz : z ∈ opsN a b)
        (heq : evalGate w g = z) :
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      by_cases hz0 : z = 0
      · exact stay (.inl (heq.trans hz0))
      · by_cases hz1 : z = allM
        · exact stay (.inr (.inl (heq.trans hz1)))
        · obtain ⟨L, hl, hn, hr⟩ := ih (w ++ [evalGate w g]) (insert z av) hgs hbw (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases hw u hu with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (Finset.mem_insert_of_mem h))
            · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
          exact ⟨.bi a b z :: L, by simp; omega, fun hno => by simp [notCount, Step.isNot, hn hno],
            ⟨ha, hb', hab, hz, hz0, hz1⟩, hr⟩
    have stepUn (hallow : allowNot = true) (a : ℕ) (ha : a ∈ av) (heq : evalGate w g = negN a) :
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      by_cases hz0 : negN a = 0
      · exact stay (.inl (heq.trans hz0))
      · by_cases hz1 : negN a = allM
        · exact stay (.inr (.inl (heq.trans hz1)))
        · obtain ⟨L, hl, _, hr⟩ := ih (w ++ [evalGate w g]) (insert (negN a) av) hgs hbw (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases hw u hu with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (Finset.mem_insert_of_mem h))
            · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
          exact ⟨.un a (negN a) :: L, by simp; omega, (fun hno => by rw [hallow] at hno; cases hno),
            ⟨ha, rfl, hz0, hz1⟩, hr⟩
    obtain ⟨op, ins⟩ := g
    obtain ⟨hop, hlen⟩ := hg ⟨op, ins⟩ List.mem_cons_self
    have rdh := getD_mem_prop hw (.inl rfl)
    have rdb := getD_mem_prop hb bounded_zero
    rcases hop with rfl | rfl | ⟨hallow, rfl⟩
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; left; dsimp only [evalGate]; rw [ha0]; exact Nat.zero_and _
        · apply stay
          rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha1]; exact allM_and_of (rdb j)]
          exact rdh j
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay; left; dsimp only [evalGate]; rw [hb0]; exact Nat.and_zero _
          · apply stay
            rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb1]; exact and_allM_of (rdb i)]
            exact .inr (.inr haM)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.and_self _]
              exact .inr (.inr hbM)
            · exact stepBi (w.getD i 0) (w.getD j 0) (Nat.land (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inl rfl)
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay
          rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha0]; exact Nat.zero_or _]
          exact rdh j
        · apply stay; right; left; dsimp only [evalGate]; rw [ha1]; exact allM_or_of (rdb j)
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay
            rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb0]; exact Nat.or_zero _]
            exact .inr (.inr haM)
          · apply stay; right; left; dsimp only [evalGate]; rw [hb1]; exact or_allM_of (rdb i)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.or_self _]
              exact .inr (.inr hbM)
            · exact stepBi (w.getD i 0) (w.getD j 0) (Nat.lor (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; right; left; dsimp only [evalGate]; rw [ha0]; exact negN_zero
        · apply stay; left; dsimp only [evalGate]; rw [ha1]; exact negN_allM
        · exact stepUn hallow (w.getD i 0) haM rfl
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; right; left; dsimp only [evalGate]; rw [ha0]; exact negN_zero
        · apply stay; left; dsimp only [evalGate]; rw [ha1]; exact negN_allM
        · exact stepUn hallow (w.getD i 0) haM rfl



def rw0 : ℕ := ((((((((((((0x1 <<< 48) + 0xe003c007800f) <<< 48) + 0x1e003c0078) <<< 48) + 0xf001e003c0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x7fff)
def rw1 : ℕ := ((((((((((((0xe <<< 48) + 0x1c00380070) <<< 48) + 0xe001c00380) <<< 48) + 0x7000e001c00) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000)
def rw2 : ℕ := ((((((((((((0x30 <<< 48) + 0x6000c00180) <<< 48) + 0x30006000c00) <<< 48) + 0x180030006000) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000)
def rw3 : ℕ := ((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0)
def rw4 : ℕ := ((((((((((((0xc00 <<< 48) + 0x180030006000) <<< 48) + 0xc00180030006) <<< 48) + 0xc0018003f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x0)
def rw5 : ℕ := ((((((((((((0x40 <<< 48) + 0x8001000200) <<< 48) + 0x40008001000) <<< 48) + 0x200040008000) <<< 48) + 0xfffe00) <<< 48) + 0xfff) <<< 48) + 0xe0003fffffff)
def rw6 : ℕ := ((((((((((((0x82 <<< 48) + 0x210442088411) <<< 48) + 0x82210442088) <<< 48) + 0x411082210440) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x0)
def rw7 : ℕ := ((((((((((((0x500 <<< 48) + 0x4a0094012802) <<< 48) + 0x5004a0094012) <<< 48) + 0x8025004a0080) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000)
def rw8 : ℕ := ((((((((((((0x14 <<< 48) + 0x8029005200a4) <<< 48) + 0x14802900520) <<< 48) + 0xa401480293f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0)
def rw9 : ℕ := ((((((((((((0xa29 <<< 48) + 0x145228a45148) <<< 48) + 0xa29145228a45) <<< 48) + 0x148a29145200) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0)
def rawInputs : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def availInputs : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4]
def cellV : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4, 1, 2, 3, 4, 1, 3, 4, 3, 4, 0, 1, 2, 4, 2, 4]
def uOf (idx : Fin 300) : Fin 5 := Fin.ofNat 5 (cellU.getD idx.val 0)
def vOf (idx : Fin 300) : Fin 5 := Fin.ofNat 5 (cellV.getD idx.val 0)
def targetFn (i j : Fin 5) : Bool := Nat.testBit 11803809 (5 * i.val + j.val)

def ws_0 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_1 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_2 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_3 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_4 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_5 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_6 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_7 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_8 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_9 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_10 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_11 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_12 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_13 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_14 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_15 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_16 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_17 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_18 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_19 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_20 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_21 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_22 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_23 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_24 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_25 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_26 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_27 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_28 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_29 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_30 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_31 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_32 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_33 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_34 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_35 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_36 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_37 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_38 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_39 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_40 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_41 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_42 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_43 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_44 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_45 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_46 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_47 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_48 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_49 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_50 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_51 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_52 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_53 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_54 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_55 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_56 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_57 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_58 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_59 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_60 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_61 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_62 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_63 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_64 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_65 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_66 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_67 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_68 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_69 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_70 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_71 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_72 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_73 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_74 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_75 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_76 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_77 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_78 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_79 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_80 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_81 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_82 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_83 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_84 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_85 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_86 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8, rw9]
def ws_87 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8, rw9]
def ws_88 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_89 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_90 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_91 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_92 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_93 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_94 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_95 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_96 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_97 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]


def directed (s : Bool) (w i : ℕ) : Prop :=
  w.testBit i = !s ∧ w.testBit (nP + i) = s

def orientedCover (ws : List ℕ) : Prop :=
  ∃ sign : ℕ → Bool, ∀ i < nP, ∃ w ∈ ws, directed (sign w) w i

theorem binary_directed {s : Bool} {a b z i : ℕ} (hop : z ∈ opsN a b)
    (h : directed s z i) : directed s a i ∨ directed s b i := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · change (a &&& b).testBit i = !s ∧ (a &&& b).testBit (nP+i) = s at h
    simp only [Nat.testBit_and] at h
    unfold directed
    cases s <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP+i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP+i) <;> simp_all
  · change (a ||| b).testBit i = !s ∧ (a ||| b).testBit (nP+i) = s at h
    simp only [Nat.testBit_or] at h
    unfold directed
    cases s <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP+i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP+i) <;> simp_all

theorem unary_directed {s : Bool} {a i : ℕ} (hi : i < nP)
    (h : directed s (negN a) i) : directed (!s) a i := by
  have h1 : i < nP + nP := by omega
  have h2 : nP + i < nP + nP := by omega
  cases s <;> cases h3 : a.testBit i <;> cases h4 : a.testBit (nP+i) <;>
    simp_all [directed, negN, allM, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

theorem oriented_of_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : ws.length + notCount L = k + 1) : orientedCover ws := by
  induction L generalizing av ws k with
  | nil =>
    refine ⟨fun _ => false, fun i hi => ⟨fullM, (hm _).mpr ⟨ht, rfl⟩, ?_⟩⟩
    have h2 : ¬ nP + i < nP := by omega
    simp [directed, fullM, Nat.testBit_two_pow_sub_one, hi, h2]
  | cons g L ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hl' : L.length ≤ k := by simpa using hl
      have bound : Bounded g.out :=
        run_bounded fullM (g :: L) av hav (run_of_tight fullM _ _ ht) g (by simp)
      have hav' : ∀ u ∈ insert g.out av, Bounded u := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact bound
        · exact hav _ h
      cases g with
      | bi a b z =>
        obtain ⟨ka,kb,slack,ha,hb,_,next⟩ := step_child_bi av a b z L ws 0 k hav ht hl' hn hm (by omega)
        have hf : ka = false ∧ kb = false := by cases ka <;> cases kb <;> simp at slack ⊢
        rcases hf with ⟨rfl,rfl⟩
        let rest := (ws.erase a).erase b
        have hd := hn.erase a
        have hrest : ∀ w, w ∈ rest ↔ w ∈ ws ∧ w ≠ a ∧ w ≠ b := by
          intro w
          rw [show rest = (ws.erase a).erase b from rfl, hd.mem_erase_iff, hn.mem_erase_iff]
          tauto
        obtain ⟨_,hd',hm'⟩ := next rest (by simpa using hrest)
        have hb' : b ∈ ws.erase a := hn.mem_erase_iff.mpr ⟨Ne.symm ht.1.2.2.1, hb⟩
        have hlen : (z :: rest).length + notCount L = k + 1 := by
          have hp := List.length_pos_of_mem hb'
          have hq := List.length_pos_of_mem ha
          simp only [rest, List.length_cons, List.length_erase_of_mem hb', List.length_erase_of_mem ha] at hp ⊢
          simp only [notCount, Step.isNot] at he
          omega
        obtain ⟨s,hs⟩ := ih _ _ _ hav' ht.2.2.2 hl' (hd' (hd.erase b)) hm' hlen
        refine ⟨fun w => if w = a ∨ w = b then s z else s w, ?_⟩
        intro i hi
        obtain ⟨w,hw,h⟩ := hs i hi
        rcases List.mem_cons.mp hw with rfl | hwr
        · rcases binary_directed ht.1.2.2.2.1 h with h | h
          · exact ⟨a,ha,by simpa using h⟩
          · exact ⟨b,hb,by simpa using h⟩
        · obtain ⟨hw,ha,hb⟩ := (hrest w).mp hwr
          exact ⟨w,hw,by simpa [ha,hb] using h⟩
      | un a z =>
        obtain ⟨ka,slack,ha,_,next⟩ := step_child_un av a z L ws 0 k hav ht hl' hn hm (by omega)
        have hf : ka = false := by cases ka <;> simp at slack ⊢
        subst ka
        have hrest : ∀ w, w ∈ ws.erase a ↔ w ∈ ws ∧ w ≠ a := by
          intro w
          rw [hn.mem_erase_iff, and_comm]
        obtain ⟨_,hd',hm'⟩ := next (ws.erase a) (by simpa using hrest)
        have hlen : (z :: ws.erase a).length + notCount L = k + 1 := by
          have hp := List.length_pos_of_mem ha
          simp only [List.length_cons, List.length_erase_of_mem ha]
          simp only [notCount, Step.isNot] at he
          omega
        obtain ⟨s,hs⟩ := ih _ _ _ hav' ht.2.2.2 hl' (hd' (hn.erase a)) hm' hlen
        refine ⟨fun w => if w = a then !(s z) else s w, ?_⟩
        intro i hi
        obtain ⟨w,hw,h⟩ := hs i hi
        rcases List.mem_cons.mp hw with rfl | hwr
        · have hz : w = negN a := ht.1.2.1
          exact ⟨a,ha,by simpa using unary_directed hi (hz ▸ h : directed (s w) (negN a) i)⟩
        · obtain ⟨hw,ha⟩ := (hrest w).mp hwr
          exact ⟨w,hw,by simpa [ha] using h⟩



def signMask (s : Bool) (w : ℕ) : ℕ := if s then sp0 (negN w) else sp0 w

theorem signMask_bit {s : Bool} {w i : ℕ} (hi : i < nP) (h : directed s w i) :
    (signMask s w).testBit i = true := by
  have h1 : i < nP+nP := by omega
  have h2 : nP+i < nP+nP := by omega
  cases s <;> simp_all [directed, signMask, sp0_bit, negN, allM, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

theorem sign_unsigned {s : Bool} {w i : ℕ} (hi : i < nP) (hb : Bounded w)
    (h : directed s w i) : (sp true w).testBit i = true := by
  rw [sp_bit hb true i hi]
  obtain ⟨h1,h2⟩ := h
  cases s <;> simp_all

def covers (x : ℕ) : Bool := Nat.beq (Nat.land fullM x) fullM

theorem covers_of {x : ℕ} (h : ∀ i < nP, x.testBit i = true) : covers x = true := by
  unfold covers
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  change ((2^nP-1) &&& x).testBit i = (2^nP-1).testBit i
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < nP
  · simp [hi,h i hi]
  · simp [hi]

def signSearch : List ℕ → ℕ → Bool
  | [], acc => covers acc
  | w :: ws, acc =>
    if covers (acc ||| cutN true (w :: ws)) then
      signSearch ws (acc ||| signMask false w) || signSearch ws (acc ||| signMask true w)
    else false

theorem signSearch_of (ws : List ℕ) (acc : ℕ) (s : ℕ → Bool) (hb : ∀ w ∈ ws, Bounded w)
    (h : ∀ i < nP, acc.testBit i = true ∨ ∃ w ∈ ws, directed (s w) w i) :
    signSearch ws acc = true := by
  induction ws generalizing acc with
  | nil => exact covers_of (by simpa using h)
  | cons w ws ih =>
    have hcut : covers (acc ||| cutN true (w :: ws)) = true := by
      apply covers_of
      intro i hi
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases h i hi with ha | ⟨v,hv,hd⟩
      · exact Or.inl ha
      · exact Or.inr ((cutN_bit _ _ _).mpr ⟨v,hv,sign_unsigned hi (hb _ hv) hd⟩)
    have hnext : signSearch ws (acc ||| signMask (s w) w) = true := by
      apply ih _ (fun v hv => hb v (List.mem_cons_of_mem _ hv))
      intro i hi
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases h i hi with ha | ⟨v,hv,hd⟩
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl (Or.inr (signMask_bit hi hd))
        · exact Or.inr ⟨v,hv,hd⟩
    cases hw : s w <;> simp [signSearch,hcut,hw] at hnext ⊢ <;> simp [hnext]

theorem signSearch_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : ws.length + notCount L = k + 1) : signSearch ws 0 = true := by
  obtain ⟨s,hs⟩ := oriented_of_tight L av ws k hav ht hl hn hm he
  exact signSearch_of ws 0 s (fun w hw => hav w ((hm w).mp hw).1) (fun i hi => Or.inr (hs i hi))


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def eligible (e t : ℕ) (ws : List ℕ) : Bool :=
  if e = 0 ∧ t ≠ 0 then signSearch ws 0 else true

theorem eligible_of_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k e : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 1) : eligible e (notCount L) ws = true := by
  unfold eligible
  split
  · rename_i h
    exact signSearch_tight L av ws k hav ht hl hn hm (by omega)
  · rfl

def guarded_node : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, ws => isGoal ws
  | k + 1, t, e, ws =>
    if eligible e t ws then
      Bool.rec
        (let hasNot := Nat.ble 1 t
         let binRes := anyK (guarded_node k t) (kidsBin hasNot e ws)
         Bool.rec binRes
           (Bool.rec (anyK (guarded_node k (Nat.pred t)) (kidsUn (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
           hasNot)
        true (isGoal ws)
    else false

def guarded_root (k t e : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec
    (let hasNot := Nat.ble 1 t
     let binRes := anyK (guarded_node k t) (kidsBinRoot hasNot e ws)
     Bool.rec binRes
       (Bool.rec (anyK (guarded_node k (Nat.pred t)) (kidsUnRoot (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
       hasNot)
    true (isGoal ws)


theorem guarded_node_complete (k : ℕ) :
    ∀ (L : List Step) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ),
      (∀ u ∈ av, Bounded u) →
      tight fullM av L → normal av L → L.length ≤ k → (h :: tl).Nodup →
      (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used fullM L v) →
      e + (h :: tl).length + notCount L = k + 1 →
      (∀ g ∈ L.head?, g.uses h ∨ h ≤ g.out) →
      guarded_node k (notCount L) e (h :: tl) = true := by
  induction k with
  | zero =>
    intro L av h tl e _ hti _ hl hn hm _ _
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hL
    have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [e1]; exact isGoal_single
  | succ k ih =>
    intro L av h tl e hav hti hno hl hn hm he ho
    have hwB : ∀ u ∈ h :: tl, Bounded u := fun u hu => hav u ((hm u).mp hu).1
    rw [guarded_node, if_pos (eligible_of_tight L av (h :: tl) (k+1) e hav hti hl hn hm he)]
    change Bool.rec _ true (isGoal (h :: tl)) = true
    cases hg : isGoal (h :: tl)
    · dsimp only
      cases L with
      | nil =>
        have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
        rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
      | cons g L' =>
        cases g with
        | bi a b z =>
          have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
          have hzB : Bounded z := by
            have hz' := hti.1.2.2.2.1
            simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
            rcases hz' with rfl | rfl
            · exact bounded_and (hav a hti.1.1)
            · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ b = h ∨ h ≤ z := by
            rcases ho (.bi a b z) (by simp) with (r1 | r2) | r3
            · exact Or.inl r1.symm
            · exact Or.inr (Or.inl r2.symm)
            · exact Or.inr (Or.inr r3)
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBin_hit (Nat.ble 1 (notCount L')) e h tl a b z ka kb
            hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hbin : anyK (guarded_node k (notCount L')) (kidsBin (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hnt]
          cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
        | un a z =>
          have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
          have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
            rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
          have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
          have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ h ≤ negN a := by
            rcases ho (.un a z) (by simp) with r1 | r2
            · exact Or.inl r1.symm
            · exact Or.inr (hti.1.2.1 ▸ r2)
          have hzEq : z = negN a := hti.1.2.1
          subst hzEq
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUn_hit (Nat.ble 1 (notCount L')) e h tl a ka
            hwB hn ha hti.1.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hun : anyK (guarded_node k (notCount L')) (kidsUn (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hble1, hpred]
          cases anyK (guarded_node k (notCount (.un a (negN a) :: L'))) (kidsBin true e (h :: tl))
          · exact hun
          · rfl
    · rfl

theorem guardedRoot_complete (k : ℕ) (L : List Step) (av : Finset ℕ) (ws : List ℕ) (e : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (hti : tight fullM av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup)
    (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 2) : guarded_root k (notCount L) e ws = true := by
  have hwB : ∀ u ∈ ws, Bounded u := fun u hu => hav u ((hm u).mp hu).1
  change Bool.rec _ true (isGoal ws) = true
  cases hg : isGoal ws
  · dsimp only
    cases L with
    | nil =>
      have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
      rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
    | cons g L' =>
      cases g with
      | bi a b z =>
        have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
        have hzB : Bounded z := by
          have hz' := hti.1.2.2.2.1
          simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
          rcases hz' with rfl | rfl
          · exact bounded_and (hav a hti.1.1)
          · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' ws e k hav hti
          (by simpa using hl) hn hm he
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBinRoot_hit (Nat.ble 1 (notCount L')) e ws a b z ka kb
          hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hbin : anyK (guarded_node k (notCount L')) (kidsBinRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact guarded_node_complete k L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hnt]
        cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
      | un a z =>
        have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
        have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
          rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
        have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
        have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' ws e k hav hti
          (by simpa using hl) hn hm he
        have hzEq : z = negN a := hti.1.2.1
        subst hzEq
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUnRoot_hit (Nat.ble 1 (notCount L')) e ws a ka
          hwB hn ha hti.1.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hun : anyK (guarded_node k (notCount L')) (kidsUnRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact guarded_node_complete k L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hble1, hpred]
        cases anyK (guarded_node k (notCount (.un a (negN a) :: L'))) (kidsBinRoot true e ws)
        · exact hun
        · rfl
  · rfl

theorem extract_live (k : ℕ) (inp : List ℕ) (hnd : inp.Nodup) (hinpB : ∀ u ∈ inp, Bounded u)
    (L : List Step) (hrun : run fullM inp.toFinset L) (hlen : L.length ≤ k + 1) :
    ∃ (ws : List ℕ) (t : ℕ),
      ws.Sublist inp ∧ ws.length + t ≤ k + 2 ∧ t ≤ notCount L ∧
      cutFull (Nat.ble 1 t) ws = true ∧
      guarded_root k t (k + 2 - ws.length - t) ws = true := by
  classical
  obtain ⟨L1, hl1, hn1, ht1⟩ := tighten fullM L inp.toFinset hrun
  obtain ⟨L2, hl2, hn2, ht2, hno2⟩ := sort_normal_tight fullM L1 inp.toFinset ht1
  have havB : ∀ u ∈ inp.toFinset, Bounded u := fun u hu => hinpB u (List.mem_toFinset.mp hu)
  let ws := inp.filter (fun v => decide (used fullM L2 v))
  have hsub : ws.Sublist inp := List.filter_sublist
  have hwsnd : ws.Nodup := hnd.filter _
  have hwsmem : ∀ v, v ∈ ws ↔ v ∈ inp.toFinset ∧ used fullM L2 v := by
    intro v; simp [ws]
  have hwsB : ∀ u ∈ ws, Bounded u := fun u hu => hinpB u (hsub.subset hu)
  have hcard : ws.length + notCount L2 ≤ L2.length + 1 :=
    frontier_card fullM L2 inp.toFinset ws ht2 hwsnd (fun v hv => (hwsmem v).mp hv)
  have hcut : cutFull (Nat.ble 1 (notCount L2)) ws = true := by
    apply cutFull_of _ ws hwsB
    intro i hi
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L2 inp.toFinset havB (run_of_tight fullM L2 _ ht2)
    exact ⟨w, (hwsmem w).mpr ⟨hw, hu⟩, hb⟩
  refine ⟨ws, notCount L2, hsub, by omega, by omega, hcut, ?_⟩
  exact guardedRoot_complete k L2 inp.toFinset ws (k + 2 - ws.length - notCount L2) havB ht2 hno2
    (by omega) hwsnd hwsmem (by omega)



theorem cons_false_guard (f : ℕ → List ℕ → Bool) (e : ℕ) (w : List ℕ) (l : List (ℕ × List ℕ))
    (head : f e w = false) (tail : anyK f l = false) : anyK f ((e,w) :: l) = false := by
  change Bool.rec _ true (f e w) = false
  rw [head]
  exact tail

theorem replace_false_guard (f : ℕ → List ℕ → Bool) {xs ys : List (ℕ × List ℕ)}
    (hxy : xs = ys) (hy : anyK f ys = false) : anyK f xs = false := hxy ▸ hy

theorem guardedRoot_split_zero (k e : ℕ) (ws : List ℕ) (hg : isGoal ws = false)
    (hbin : anyK (guarded_node k 0) (kidsBinRoot false e ws) = false) : guarded_root k 0 e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hb0 : Nat.ble 1 0 = false := rfl
  rw [hb0]; exact hbin

theorem guardedRoot_split_pos (k t e : ℕ) (ws : List ℕ) (hg : isGoal ws = false)
    (hbin : anyK (guarded_node k (t + 1)) (kidsBinRoot true e ws) = false)
    (hun : anyK (guarded_node k t) (kidsUnRoot (Nat.ble 1 t) e ws) = false) : guarded_root k (t + 1) e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hb1 : Nat.ble 1 (t + 1) = true := Nat.ble_eq_true_of_le (by omega)
  rw [hb1, hbin]; exact hun


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_2 : guarded_root 9 3 0 ws_2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_5 : guarded_root 9 3 0 ws_5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_8 : guarded_root 9 3 0 ws_8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_11 : guarded_root 9 3 0 ws_11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_14 : guarded_root 9 3 0 ws_14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_20 : guarded_root 9 3 0 ws_20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_23 : guarded_root 9 3 0 ws_23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_26 : guarded_root 9 3 0 ws_26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_29 : guarded_root 9 3 0 ws_29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_32 : guarded_root 9 3 0 ws_32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_34 : guarded_root 9 2 0 ws_34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_37 : guarded_root 9 3 0 ws_37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_40 : guarded_root 9 3 0 ws_40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_43 : guarded_root 9 3 0 ws_43 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_46 : guarded_root 9 3 0 ws_46 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_49 : guarded_root 9 3 0 ws_49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_51 : guarded_root 9 2 0 ws_51 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_54 : guarded_root 9 3 0 ws_54 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_57 : guarded_root 9 3 0 ws_57 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_60 : guarded_root 9 3 0 ws_60 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_63 : guarded_root 9 3 0 ws_63 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_66 : guarded_root 9 3 0 ws_66 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_68 : guarded_root 9 2 0 ws_68 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_71 : guarded_root 9 3 0 ws_71 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_74 : guarded_root 9 3 0 ws_74 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_77 : guarded_root 9 3 0 ws_77 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_80 : guarded_root 9 3 0 ws_80 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_83 : guarded_root 9 3 0 ws_83 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_85 : guarded_root 9 2 0 ws_85 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_87 : guarded_root 9 2 0 ws_87 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_89 : guarded_root 9 2 0 ws_89 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_91 : guarded_root 9 2 0 ws_91 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_93 : guarded_root 9 2 0 ws_93 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_95 : guarded_root 9 2 0 ws_95 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_73 : guarded_root 9 2 1 ws_73 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_1 : guarded_root 9 2 1 ws_1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_39 : guarded_root 9 2 1 ws_39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_19 : guarded_root 9 2 1 ws_19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_70 : guarded_root 9 2 1 ws_70 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_4 : guarded_root 9 2 1 ws_4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_7 : guarded_root 9 2 1 ws_7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_33 : guarded_root 9 1 1 ws_33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_88 : guarded_root 9 1 1 ws_88 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_97 : guarded_root 9 1 0 ws_97 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_84 : guarded_root 9 1 1 ws_84 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_31 : guarded_root 9 2 1 ws_31 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_76 : guarded_root 9 2 1 ws_76 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_56 : guarded_root 9 2 1 ws_56 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_10 : guarded_root 9 2 1 ws_10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_36 : guarded_root 9 2 1 ws_36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_79 : guarded_root 9 2 1 ws_79 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_42 : guarded_root 9 2 1 ws_42 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_82 : guarded_root 9 2 1 ws_82 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_28 : guarded_root 9 2 1 ws_28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_50 : guarded_root 9 1 1 ws_50 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_48 : guarded_root 9 2 1 ws_48 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_22 : guarded_root 9 2 1 ws_22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_86 : guarded_root 9 1 1 ws_86 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_25 : guarded_root 9 2 1 ws_25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_17 : guarded_root 9 2 0 ws_17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_53 : guarded_root 9 2 1 ws_53 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_67 : guarded_root 9 1 1 ws_67 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_59 : guarded_root 9 2 1 ws_59 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_65 : guarded_root 9 2 1 ws_65 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_90 : guarded_root 9 1 1 ws_90 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_45 : guarded_root 9 2 1 ws_45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_13 : guarded_root 9 2 1 ws_13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_62 : guarded_root 9 2 1 ws_62 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_92 : guarded_root 9 1 1 ws_92 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_72 : guarded_root 9 1 2 ws_72 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_94 : guarded_root 9 1 1 ws_94 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_0 : guarded_root 9 1 2 ws_0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_3 : guarded_root 9 1 2 ws_3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_38 : guarded_root 9 1 2 ws_38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_69 : guarded_root 9 1 2 ws_69 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_6 : guarded_root 9 1 2 ws_6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_18 : guarded_root 9 1 2 ws_18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_75 : guarded_root 9 1 2 ws_75 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_81 : guarded_root 9 1 2 ws_81 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_30 : guarded_root 9 1 2 ws_30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_55 : guarded_root 9 1 2 ws_55 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_24 : guarded_root 9 1 2 ws_24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_78 : guarded_root 9 1 2 ws_78 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_27 : guarded_root 9 1 2 ws_27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_9 : guarded_root 9 1 2 ws_9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_21 : guarded_root 9 1 2 ws_21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_35 : guarded_root 9 1 2 ws_35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_47 : guarded_root 9 1 2 ws_47 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_41 : guarded_root 9 1 2 ws_41 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_52 : guarded_root 9 1 2 ws_52 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_58 : guarded_root 9 1 2 ws_58 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_44 : guarded_root 9 1 2 ws_44 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_64 : guarded_root 9 1 2 ws_64 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_61 : guarded_root 9 1 2 ws_61 = false := by decide +kernel

def cg_12_0w0 : List ℕ := [((((((((((((0x3e <<< 48) + 0x7c00f801f0) <<< 48) + 0x3e007c00f80) <<< 48) + 0x1f003e007c00) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffff8000), rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w1 : List ℕ := [((((((((((((0x3e <<< 48) + 0x7c00f801f0) <<< 48) + 0x3e007c00f80) <<< 48) + 0x1f003e007c00) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffff8000), rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w2 : List ℕ := [((((((((((((0x3e <<< 48) + 0x7c00f801f0) <<< 48) + 0x3e007c00f80) <<< 48) + 0x1f003e007c00) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffff8000), rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w3 : List ℕ := [((((((((((((0x3ce <<< 48) + 0x79c0f381e70) <<< 48) + 0x3ce079c0f381) <<< 48) + 0xe703ce079c00) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw3, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w4 : List ℕ := [((((((((((((0x3ce <<< 48) + 0x79c0f381e70) <<< 48) + 0x3ce079c0f381) <<< 48) + 0xe703ce079c00) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw3, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w5 : List ℕ := [((((((((((((0x3ce <<< 48) + 0x79c0f381e70) <<< 48) + 0x3ce079c0f381) <<< 48) + 0xe703ce079c00) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w6 : List ℕ := [((((((((((((0xc0e <<< 48) + 0x181c30386070) <<< 48) + 0xc0e181c30386) <<< 48) + 0x70c0e181c3f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw1, rw4, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_12_0w7 : List ℕ := [((((((((((((0xc0e <<< 48) + 0x181c30386070) <<< 48) + 0xc0e181c30386) <<< 48) + 0x70c0e181c3f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw4, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_12_0w8 : List ℕ := [((((((((((((0xc0e <<< 48) + 0x181c30386070) <<< 48) + 0xc0e181c30386) <<< 48) + 0x70c0e181c3f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_12_0w9 : List ℕ := [0x3fff8000, rw1, rw5, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_12_0w10 : List ℕ := [((((((((((((0x4e <<< 48) + 0x9c01380270) <<< 48) + 0x4e009c01380) <<< 48) + 0x27004e009c00) <<< 48) + 0xfffe00) <<< 48) + 0xfff) <<< 48) + 0xffffffffffff), rw1, rw5, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_12_0w11 : List ℕ := [((((((((((((0x4e <<< 48) + 0x9c01380270) <<< 48) + 0x4e009c01380) <<< 48) + 0x27004e009c00) <<< 48) + 0xfffe00) <<< 48) + 0xfff) <<< 48) + 0xffffffffffff), rw5, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_12_0w12 : List ℕ := [((((((((((((0x2 <<< 48) + 0x400080010) <<< 48) + 0x2000400080) <<< 48) + 0x10002000400) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw1, rw6, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_12_0w13 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw1, rw6, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_12_0w14 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw6, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_12_0w15 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_12_0w16 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw2, rw3, rw4, rw5, rw7, rw8]
def cg_12_0w17 : List ℕ := [0x1fffc0000000, rw1, rw7, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_12_0w18 : List ℕ := [0x1fffc0000000, rw7, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_12_0w19 : List ℕ := [((((((((((((0x50e <<< 48) + 0x4a1c94392872) <<< 48) + 0x50e4a1c94392) <<< 48) + 0x87250e4a1c80) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffffff8000), rw1, rw7, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_12_0w20 : List ℕ := [((((((((((((0x4 <<< 48) + 0x800100020) <<< 48) + 0x4000800100) <<< 48) + 0x20004000800) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw1, rw8, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w21 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw8, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w22 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw8, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w23 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w24 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw2, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w25 : List ℕ := [((((((((((((0x3f0 <<< 48) + 0x7e00fc01f80) <<< 48) + 0x3f007e00fc01) <<< 48) + 0xf803f007e000) <<< 48) + 0x1ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw3, rw1, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w26 : List ℕ := [((((((((((((0x3f0 <<< 48) + 0x7e00fc01f80) <<< 48) + 0x3f007e00fc01) <<< 48) + 0xf803f007e000) <<< 48) + 0x1ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw3, rw1, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w27 : List ℕ := [((((((((((((0x3f0 <<< 48) + 0x7e00fc01f80) <<< 48) + 0x3f007e00fc01) <<< 48) + 0xf803f007e000) <<< 48) + 0x1ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw1, rw4, rw5, rw6, rw7, rw8]
def cg_12_0w28 : List ℕ := [((((((((((((0xc30 <<< 48) + 0x186030c06180) <<< 48) + 0xc30186030c06) <<< 48) + 0x180c3018603f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw2, rw4, rw1, rw3, rw5, rw6, rw7, rw8]
def cg_12_0w29 : List ℕ := [((((((((((((0xc30 <<< 48) + 0x186030c06180) <<< 48) + 0xc30186030c06) <<< 48) + 0x180c3018603f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw4, rw1, rw3, rw5, rw6, rw7, rw8]
def cg_12_0w30 : List ℕ := [((((((((((((0xc30 <<< 48) + 0x186030c06180) <<< 48) + 0xc30186030c06) <<< 48) + 0x180c3018603f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw2, rw1, rw3, rw5, rw6, rw7, rw8]
def cg_12_0w31 : List ℕ := [0xfffe00000000000, rw2, rw5, rw1, rw3, rw4, rw6, rw7, rw8]
def cg_12_0w32 : List ℕ := [((((((((((((0x70 <<< 48) + 0xe001c00380) <<< 48) + 0x7000e001c00) <<< 48) + 0x38007000e000) <<< 48) + 0xfffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe0003fffffff), rw2, rw5, rw1, rw3, rw4, rw6, rw7, rw8]
def cg_12_0w33 : List ℕ := [((((((((((((0x70 <<< 48) + 0xe001c00380) <<< 48) + 0x7000e001c00) <<< 48) + 0x38007000e000) <<< 48) + 0xfffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe0003fffffff), rw5, rw1, rw3, rw4, rw6, rw7, rw8]
def cg_12_0w34 : List ℕ := [((0x7fff000 <<< 48) + 0x0), rw2, rw6, rw1, rw3, rw4, rw5, rw7, rw8]
def cg_12_0w35 : List ℕ := [((((((((((((0xb2 <<< 48) + 0x216442c88591) <<< 48) + 0xb2216442c88) <<< 48) + 0x5910b2216440) <<< 48) + 0x7fff000000) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw2, rw6, rw1, rw3, rw4, rw5, rw7, rw8]
def cg_12_0w36 : List ℕ := [((0x3fff8000000 <<< 48) + 0x0), rw2, rw7, rw1, rw3, rw4, rw5, rw6, rw8]
def cg_12_0w37 : List ℕ := [((((((((((((0x530 <<< 48) + 0x4a6094c12982) <<< 48) + 0x5304a6094c12) <<< 48) + 0x9825304a6080) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffc0000000), rw2, rw7, rw1, rw3, rw4, rw5, rw6, rw8]
def cg_12_0w38 : List ℕ := [((((((((((((0x10 <<< 48) + 0x2000400080) <<< 48) + 0x10002000400) <<< 48) + 0x80010002000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw2, rw8, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w39 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw8, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w40 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw8, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w41 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w42 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw1, rw3, rw4, rw5, rw6, rw7]
def cg_12_0w43 : List ℕ := [((((((((((((0xfc0 <<< 48) + 0x1f803f007e00) <<< 48) + 0xfc01f803f007) <<< 48) + 0xe00fc01f803f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw4, rw1, rw2, rw5, rw6, rw7, rw8]
def cg_12_0w44 : List ℕ := [((((((((((((0xfc0 <<< 48) + 0x1f803f007e00) <<< 48) + 0xfc01f803f007) <<< 48) + 0xe00fc01f803f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw4, rw1, rw2, rw5, rw6, rw7, rw8]
def cg_12_0w45 : List ℕ := [((((((((((((0xfc0 <<< 48) + 0x1f803f007e00) <<< 48) + 0xfc01f803f007) <<< 48) + 0xe00fc01f803f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw1, rw2, rw5, rw6, rw7, rw8]
def cg_12_0w46 : List ℕ := [((((((((((((0x40 <<< 48) + 0x8001000200) <<< 48) + 0x40008001000) <<< 48) + 0x200040008000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw3, rw5, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_12_0w47 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw3, rw5, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_12_0w48 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw3, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_12_0w49 : List ℕ := [((((((((((((0x80 <<< 48) + 0x10002000400) <<< 48) + 0x80010002000) <<< 48) + 0x400080010000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw3, rw6, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_12_0w50 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw3, rw6, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_12_0w51 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw6, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_12_0w52 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw3, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_12_0w53 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw1, rw2, rw4, rw5, rw7, rw8]
def cg_12_0w54 : List ℕ := [((((((((((((0x100 <<< 48) + 0x20004000800) <<< 48) + 0x100020004000) <<< 48) + 0x800100020000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw3, rw7, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_12_0w55 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw3, rw7, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_12_0w56 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw7, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_12_0w57 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw3, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_12_0w58 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw1, rw2, rw4, rw5, rw6, rw8]
def cg_12_0w59 : List ℕ := [((((0x1ff <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw8, rw1, rw2, rw4, rw5, rw6, rw7]
def cg_12_0w60 : List ℕ := [((((((((((((0x3d4 <<< 48) + 0x87a90f521ea4) <<< 48) + 0x3d487a90f521) <<< 48) + 0xea43d487a93f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw8, rw1, rw2, rw4, rw5, rw6, rw7]
def cg_12_0w61 : List ℕ := [((((0xfffe00 <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw5, rw1, rw2, rw3, rw6, rw7, rw8]
def cg_12_0w62 : List ℕ := [((((((((((((0xc40 <<< 48) + 0x188031006200) <<< 48) + 0xc40188031006) <<< 48) + 0x200c4018803f) <<< 48) + 0xfffffffffe00) <<< 48) + 0xfff) <<< 48) + 0xe0003fffffff), rw4, rw5, rw1, rw2, rw3, rw6, rw7, rw8]
def cg_12_0w63 : List ℕ := [((((((((((((0xc40 <<< 48) + 0x188031006200) <<< 48) + 0xc40188031006) <<< 48) + 0x200c4018803f) <<< 48) + 0xfffffffffe00) <<< 48) + 0xfff) <<< 48) + 0xe0003fffffff), rw5, rw1, rw2, rw3, rw6, rw7, rw8]
def cg_12_0w64 : List ℕ := [((((0x7fff000000 <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw6, rw1, rw2, rw3, rw5, rw7, rw8]
def cg_12_0w65 : List ℕ := [((((((((((((0xc82 <<< 48) + 0x39047208e411) <<< 48) + 0xc8239047208e) <<< 48) + 0x411c8239047f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x7fff000) <<< 48) + 0x0), rw4, rw6, rw1, rw2, rw3, rw5, rw7, rw8]
def cg_12_0w66 : List ℕ := [((((((((((((0x400 <<< 48) + 0x80010002000) <<< 48) + 0x400080010002) <<< 48) + 0x400080000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw7, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_12_0w67 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw4, rw7, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_12_0w68 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw7, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_12_0w69 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw4, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_12_0w70 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw1, rw2, rw3, rw5, rw6, rw8]
def cg_12_0w71 : List ℕ := [((((((0x3f <<< 48) + 0xff8000000000) <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw8, rw1, rw2, rw3, rw5, rw6, rw7]
def cg_12_0w72 : List ℕ := [((((((((((((0xc14 <<< 48) + 0x9829305260a4) <<< 48) + 0xc14982930526) <<< 48) + 0xa4c1498293f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw4, rw8, rw1, rw2, rw3, rw5, rw6, rw7]
def cg_12_0w73 : List ℕ := [((((((((((((0xc2 <<< 48) + 0x218443088611) <<< 48) + 0xc2218443088) <<< 48) + 0x6110c2218440) <<< 48) + 0x7ffffffe00) <<< 48) + 0x7ffffff) <<< 48) + 0xe0003fffffff), rw5, rw6, rw1, rw2, rw3, rw4, rw7, rw8]
def cg_12_0w74 : List ℕ := [((((((((((((0xc2 <<< 48) + 0x218443088611) <<< 48) + 0xc2218443088) <<< 48) + 0x6110c2218440) <<< 48) + 0x7ffffffe00) <<< 48) + 0x7ffffff) <<< 48) + 0xe0003fffffff), rw6, rw1, rw2, rw3, rw4, rw7, rw8]
def cg_12_0w75 : List ℕ := [((((((((((((0xc2 <<< 48) + 0x218443088611) <<< 48) + 0xc2218443088) <<< 48) + 0x6110c2218440) <<< 48) + 0x7ffffffe00) <<< 48) + 0x7ffffff) <<< 48) + 0xe0003fffffff), rw5, rw1, rw2, rw3, rw4, rw7, rw8]
def cg_12_0w76 : List ℕ := [((((((((((((0x540 <<< 48) + 0x4a8095012a02) <<< 48) + 0x5404a8095012) <<< 48) + 0xa025404a8080) <<< 48) + 0xfffe00) <<< 48) + 0x3fff8000fff) <<< 48) + 0xffffffffffff), rw5, rw7, rw1, rw2, rw3, rw4, rw6, rw8]
def cg_12_0w77 : List ℕ := [((((((((((((0x540 <<< 48) + 0x4a8095012a02) <<< 48) + 0x5404a8095012) <<< 48) + 0xa025404a8080) <<< 48) + 0xfffe00) <<< 48) + 0x3fff8000fff) <<< 48) + 0xffffffffffff), rw7, rw1, rw2, rw3, rw4, rw6, rw8]
def cg_12_0w78 : List ℕ := [((((((((((((0x540 <<< 48) + 0x4a8095012a02) <<< 48) + 0x5404a8095012) <<< 48) + 0xa025404a8080) <<< 48) + 0xfffe00) <<< 48) + 0x3fff8000fff) <<< 48) + 0xffffffffffff), rw5, rw1, rw2, rw3, rw4, rw6, rw8]
def cg_12_0w79 : List ℕ := [((((((((((((0x54 <<< 48) + 0x80a9015202a4) <<< 48) + 0x5480a901520) <<< 48) + 0x2a405480a93f) <<< 48) + 0xff8000ffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw5, rw8, rw1, rw2, rw3, rw4, rw6, rw7]
def cg_12_0w80 : List ℕ := [((((((((((((0x54 <<< 48) + 0x80a9015202a4) <<< 48) + 0x5480a901520) <<< 48) + 0x2a405480a93f) <<< 48) + 0xff8000ffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw8, rw1, rw2, rw3, rw4, rw6, rw7]
def cg_12_0w81 : List ℕ := [((((((((((((0x54 <<< 48) + 0x80a9015202a4) <<< 48) + 0x5480a901520) <<< 48) + 0x2a405480a93f) <<< 48) + 0xff8000ffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw5, rw1, rw2, rw3, rw4, rw6, rw7]
def cg_12_0w82 : List ℕ := [((((((((((((0x582 <<< 48) + 0x6b04d609ac13) <<< 48) + 0x5826b04d609a) <<< 48) + 0xc135826b04c0) <<< 48) + 0x7fff000000) <<< 48) + 0x3fffffff000) <<< 48) + 0x1fffc0000000), rw6, rw7, rw1, rw2, rw3, rw4, rw5, rw8]
def cg_12_0w83 : List ℕ := [((((((((((((0x582 <<< 48) + 0x6b04d609ac13) <<< 48) + 0x5826b04d609a) <<< 48) + 0xc135826b04c0) <<< 48) + 0x7fff000000) <<< 48) + 0x3fffffff000) <<< 48) + 0x1fffc0000000), rw7, rw1, rw2, rw3, rw4, rw5, rw8]
def cg_12_0w84 : List ℕ := [((((((((((((0x582 <<< 48) + 0x6b04d609ac13) <<< 48) + 0x5826b04d609a) <<< 48) + 0xc135826b04c0) <<< 48) + 0x7fff000000) <<< 48) + 0x3fffffff000) <<< 48) + 0x1fffc0000000), rw6, rw1, rw2, rw3, rw4, rw5, rw8]
def cg_12_0w85 : List ℕ := [((((((((((((0x96 <<< 48) + 0xa12d425a84b5) <<< 48) + 0x96a12d425a8) <<< 48) + 0x4b5096a12d7f) <<< 48) + 0xffffff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw6, rw8, rw1, rw2, rw3, rw4, rw5, rw7]
def cg_12_0w86 : List ℕ := [((((((((((((0x96 <<< 48) + 0xa12d425a84b5) <<< 48) + 0x96a12d425a8) <<< 48) + 0x4b5096a12d7f) <<< 48) + 0xffffff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw8, rw1, rw2, rw3, rw4, rw5, rw7]
def cg_12_0w87 : List ℕ := [((((((((((((0x96 <<< 48) + 0xa12d425a84b5) <<< 48) + 0x96a12d425a8) <<< 48) + 0x4b5096a12d7f) <<< 48) + 0xffffff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw6, rw1, rw2, rw3, rw4, rw5, rw7]
def cg_12_0w88 : List ℕ := [((((((((((((0x514 <<< 48) + 0xca29945328a6) <<< 48) + 0x514ca2994532) <<< 48) + 0x8a6514ca29bf) <<< 48) + 0xff80000001ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw7, rw8, rw1, rw2, rw3, rw4, rw5, rw6]
def cg_12_0w89 : List ℕ := [((((((((((((0x514 <<< 48) + 0xca29945328a6) <<< 48) + 0x514ca2994532) <<< 48) + 0x8a6514ca29bf) <<< 48) + 0xff80000001ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw8, rw1, rw2, rw3, rw4, rw5, rw6]
def cg_12_0w90 : List ℕ := [((((((((((((0x514 <<< 48) + 0xca29945328a6) <<< 48) + 0x514ca2994532) <<< 48) + 0x8a6514ca29bf) <<< 48) + 0xff80000001ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw7, rw1, rw2, rw3, rw4, rw5, rw6]
def cg_12_0l91 : List (ℕ × List ℕ) := []
def cg_12_0l90 : List (ℕ × List ℕ) := (1,cg_12_0w90) :: cg_12_0l91
def cg_12_0l89 : List (ℕ × List ℕ) := (1,cg_12_0w89) :: cg_12_0l90
def cg_12_0l88 : List (ℕ × List ℕ) := (0,cg_12_0w88) :: cg_12_0l89
def cg_12_0l87 : List (ℕ × List ℕ) := (1,cg_12_0w87) :: cg_12_0l88
def cg_12_0l86 : List (ℕ × List ℕ) := (1,cg_12_0w86) :: cg_12_0l87
def cg_12_0l85 : List (ℕ × List ℕ) := (0,cg_12_0w85) :: cg_12_0l86
def cg_12_0l84 : List (ℕ × List ℕ) := (1,cg_12_0w84) :: cg_12_0l85
def cg_12_0l83 : List (ℕ × List ℕ) := (1,cg_12_0w83) :: cg_12_0l84
def cg_12_0l82 : List (ℕ × List ℕ) := (0,cg_12_0w82) :: cg_12_0l83
def cg_12_0l81 : List (ℕ × List ℕ) := (1,cg_12_0w81) :: cg_12_0l82
def cg_12_0l80 : List (ℕ × List ℕ) := (1,cg_12_0w80) :: cg_12_0l81
def cg_12_0l79 : List (ℕ × List ℕ) := (0,cg_12_0w79) :: cg_12_0l80
def cg_12_0l78 : List (ℕ × List ℕ) := (1,cg_12_0w78) :: cg_12_0l79
def cg_12_0l77 : List (ℕ × List ℕ) := (1,cg_12_0w77) :: cg_12_0l78
def cg_12_0l76 : List (ℕ × List ℕ) := (0,cg_12_0w76) :: cg_12_0l77
def cg_12_0l75 : List (ℕ × List ℕ) := (1,cg_12_0w75) :: cg_12_0l76
def cg_12_0l74 : List (ℕ × List ℕ) := (1,cg_12_0w74) :: cg_12_0l75
def cg_12_0l73 : List (ℕ × List ℕ) := (0,cg_12_0w73) :: cg_12_0l74
def cg_12_0l72 : List (ℕ × List ℕ) := (0,cg_12_0w72) :: cg_12_0l73
def cg_12_0l71 : List (ℕ × List ℕ) := (0,cg_12_0w71) :: cg_12_0l72
def cg_12_0l70 : List (ℕ × List ℕ) := (2,cg_12_0w70) :: cg_12_0l71
def cg_12_0l69 : List (ℕ × List ℕ) := (1,cg_12_0w69) :: cg_12_0l70
def cg_12_0l68 : List (ℕ × List ℕ) := (1,cg_12_0w68) :: cg_12_0l69
def cg_12_0l67 : List (ℕ × List ℕ) := (0,cg_12_0w67) :: cg_12_0l68
def cg_12_0l66 : List (ℕ × List ℕ) := (0,cg_12_0w66) :: cg_12_0l67
def cg_12_0l65 : List (ℕ × List ℕ) := (0,cg_12_0w65) :: cg_12_0l66
def cg_12_0l64 : List (ℕ × List ℕ) := (0,cg_12_0w64) :: cg_12_0l65
def cg_12_0l63 : List (ℕ × List ℕ) := (1,cg_12_0w63) :: cg_12_0l64
def cg_12_0l62 : List (ℕ × List ℕ) := (0,cg_12_0w62) :: cg_12_0l63
def cg_12_0l61 : List (ℕ × List ℕ) := (0,cg_12_0w61) :: cg_12_0l62
def cg_12_0l60 : List (ℕ × List ℕ) := (0,cg_12_0w60) :: cg_12_0l61
def cg_12_0l59 : List (ℕ × List ℕ) := (0,cg_12_0w59) :: cg_12_0l60
def cg_12_0l58 : List (ℕ × List ℕ) := (2,cg_12_0w58) :: cg_12_0l59
def cg_12_0l57 : List (ℕ × List ℕ) := (1,cg_12_0w57) :: cg_12_0l58
def cg_12_0l56 : List (ℕ × List ℕ) := (1,cg_12_0w56) :: cg_12_0l57
def cg_12_0l55 : List (ℕ × List ℕ) := (0,cg_12_0w55) :: cg_12_0l56
def cg_12_0l54 : List (ℕ × List ℕ) := (0,cg_12_0w54) :: cg_12_0l55
def cg_12_0l53 : List (ℕ × List ℕ) := (2,cg_12_0w53) :: cg_12_0l54
def cg_12_0l52 : List (ℕ × List ℕ) := (1,cg_12_0w52) :: cg_12_0l53
def cg_12_0l51 : List (ℕ × List ℕ) := (1,cg_12_0w51) :: cg_12_0l52
def cg_12_0l50 : List (ℕ × List ℕ) := (0,cg_12_0w50) :: cg_12_0l51
def cg_12_0l49 : List (ℕ × List ℕ) := (0,cg_12_0w49) :: cg_12_0l50
def cg_12_0l48 : List (ℕ × List ℕ) := (1,cg_12_0w48) :: cg_12_0l49
def cg_12_0l47 : List (ℕ × List ℕ) := (0,cg_12_0w47) :: cg_12_0l48
def cg_12_0l46 : List (ℕ × List ℕ) := (0,cg_12_0w46) :: cg_12_0l47
def cg_12_0l45 : List (ℕ × List ℕ) := (1,cg_12_0w45) :: cg_12_0l46
def cg_12_0l44 : List (ℕ × List ℕ) := (1,cg_12_0w44) :: cg_12_0l45
def cg_12_0l43 : List (ℕ × List ℕ) := (0,cg_12_0w43) :: cg_12_0l44
def cg_12_0l42 : List (ℕ × List ℕ) := (2,cg_12_0w42) :: cg_12_0l43
def cg_12_0l41 : List (ℕ × List ℕ) := (1,cg_12_0w41) :: cg_12_0l42
def cg_12_0l40 : List (ℕ × List ℕ) := (1,cg_12_0w40) :: cg_12_0l41
def cg_12_0l39 : List (ℕ × List ℕ) := (0,cg_12_0w39) :: cg_12_0l40
def cg_12_0l38 : List (ℕ × List ℕ) := (0,cg_12_0w38) :: cg_12_0l39
def cg_12_0l37 : List (ℕ × List ℕ) := (0,cg_12_0w37) :: cg_12_0l38
def cg_12_0l36 : List (ℕ × List ℕ) := (0,cg_12_0w36) :: cg_12_0l37
def cg_12_0l35 : List (ℕ × List ℕ) := (0,cg_12_0w35) :: cg_12_0l36
def cg_12_0l34 : List (ℕ × List ℕ) := (0,cg_12_0w34) :: cg_12_0l35
def cg_12_0l33 : List (ℕ × List ℕ) := (1,cg_12_0w33) :: cg_12_0l34
def cg_12_0l32 : List (ℕ × List ℕ) := (0,cg_12_0w32) :: cg_12_0l33
def cg_12_0l31 : List (ℕ × List ℕ) := (0,cg_12_0w31) :: cg_12_0l32
def cg_12_0l30 : List (ℕ × List ℕ) := (1,cg_12_0w30) :: cg_12_0l31
def cg_12_0l29 : List (ℕ × List ℕ) := (1,cg_12_0w29) :: cg_12_0l30
def cg_12_0l28 : List (ℕ × List ℕ) := (0,cg_12_0w28) :: cg_12_0l29
def cg_12_0l27 : List (ℕ × List ℕ) := (1,cg_12_0w27) :: cg_12_0l28
def cg_12_0l26 : List (ℕ × List ℕ) := (1,cg_12_0w26) :: cg_12_0l27
def cg_12_0l25 : List (ℕ × List ℕ) := (0,cg_12_0w25) :: cg_12_0l26
def cg_12_0l24 : List (ℕ × List ℕ) := (2,cg_12_0w24) :: cg_12_0l25
def cg_12_0l23 : List (ℕ × List ℕ) := (1,cg_12_0w23) :: cg_12_0l24
def cg_12_0l22 : List (ℕ × List ℕ) := (1,cg_12_0w22) :: cg_12_0l23
def cg_12_0l21 : List (ℕ × List ℕ) := (0,cg_12_0w21) :: cg_12_0l22
def cg_12_0l20 : List (ℕ × List ℕ) := (0,cg_12_0w20) :: cg_12_0l21
def cg_12_0l19 : List (ℕ × List ℕ) := (0,cg_12_0w19) :: cg_12_0l20
def cg_12_0l18 : List (ℕ × List ℕ) := (1,cg_12_0w18) :: cg_12_0l19
def cg_12_0l17 : List (ℕ × List ℕ) := (0,cg_12_0w17) :: cg_12_0l18
def cg_12_0l16 : List (ℕ × List ℕ) := (2,cg_12_0w16) :: cg_12_0l17
def cg_12_0l15 : List (ℕ × List ℕ) := (1,cg_12_0w15) :: cg_12_0l16
def cg_12_0l14 : List (ℕ × List ℕ) := (1,cg_12_0w14) :: cg_12_0l15
def cg_12_0l13 : List (ℕ × List ℕ) := (0,cg_12_0w13) :: cg_12_0l14
def cg_12_0l12 : List (ℕ × List ℕ) := (0,cg_12_0w12) :: cg_12_0l13
def cg_12_0l11 : List (ℕ × List ℕ) := (1,cg_12_0w11) :: cg_12_0l12
def cg_12_0l10 : List (ℕ × List ℕ) := (0,cg_12_0w10) :: cg_12_0l11
def cg_12_0l9 : List (ℕ × List ℕ) := (0,cg_12_0w9) :: cg_12_0l10
def cg_12_0l8 : List (ℕ × List ℕ) := (1,cg_12_0w8) :: cg_12_0l9
def cg_12_0l7 : List (ℕ × List ℕ) := (1,cg_12_0w7) :: cg_12_0l8
def cg_12_0l6 : List (ℕ × List ℕ) := (0,cg_12_0w6) :: cg_12_0l7
def cg_12_0l5 : List (ℕ × List ℕ) := (1,cg_12_0w5) :: cg_12_0l6
def cg_12_0l4 : List (ℕ × List ℕ) := (1,cg_12_0w4) :: cg_12_0l5
def cg_12_0l3 : List (ℕ × List ℕ) := (0,cg_12_0w3) :: cg_12_0l4
def cg_12_0l2 : List (ℕ × List ℕ) := (1,cg_12_0w2) :: cg_12_0l3
def cg_12_0l1 : List (ℕ × List ℕ) := (1,cg_12_0w1) :: cg_12_0l2
def cg_12_0l0 : List (ℕ × List ℕ) := (0,cg_12_0w0) :: cg_12_0l1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0eq : kidsBinRoot true 2 ws_12 = cg_12_0l0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v0 : guarded_node 9 1 0 cg_12_0w0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v1 : guarded_node 9 1 1 cg_12_0w1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v2 : guarded_node 9 1 1 cg_12_0w2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v3 : guarded_node 9 1 0 cg_12_0w3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v4 : guarded_node 9 1 1 cg_12_0w4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v5 : guarded_node 9 1 1 cg_12_0w5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v6 : guarded_node 9 1 0 cg_12_0w6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v7 : guarded_node 9 1 1 cg_12_0w7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v8 : guarded_node 9 1 1 cg_12_0w8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v9 : guarded_node 9 1 0 cg_12_0w9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v10 : guarded_node 9 1 0 cg_12_0w10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v11 : guarded_node 9 1 1 cg_12_0w11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v12 : guarded_node 9 1 0 cg_12_0w12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v13 : guarded_node 9 1 0 cg_12_0w13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v14 : guarded_node 9 1 1 cg_12_0w14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v15 : guarded_node 9 1 1 cg_12_0w15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v16 : guarded_node 9 1 2 cg_12_0w16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v17 : guarded_node 9 1 0 cg_12_0w17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v18 : guarded_node 9 1 1 cg_12_0w18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v19 : guarded_node 9 1 0 cg_12_0w19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v20 : guarded_node 9 1 0 cg_12_0w20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v21 : guarded_node 9 1 0 cg_12_0w21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v22 : guarded_node 9 1 1 cg_12_0w22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v23 : guarded_node 9 1 1 cg_12_0w23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v24 : guarded_node 9 1 2 cg_12_0w24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v25 : guarded_node 9 1 0 cg_12_0w25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v26 : guarded_node 9 1 1 cg_12_0w26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v27 : guarded_node 9 1 1 cg_12_0w27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v28 : guarded_node 9 1 0 cg_12_0w28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v29 : guarded_node 9 1 1 cg_12_0w29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v30 : guarded_node 9 1 1 cg_12_0w30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v31 : guarded_node 9 1 0 cg_12_0w31 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v32 : guarded_node 9 1 0 cg_12_0w32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v33 : guarded_node 9 1 1 cg_12_0w33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v34 : guarded_node 9 1 0 cg_12_0w34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v35 : guarded_node 9 1 0 cg_12_0w35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v36 : guarded_node 9 1 0 cg_12_0w36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v37 : guarded_node 9 1 0 cg_12_0w37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v38 : guarded_node 9 1 0 cg_12_0w38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v39 : guarded_node 9 1 0 cg_12_0w39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v40 : guarded_node 9 1 1 cg_12_0w40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v41 : guarded_node 9 1 1 cg_12_0w41 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v42 : guarded_node 9 1 2 cg_12_0w42 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v43 : guarded_node 9 1 0 cg_12_0w43 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v44 : guarded_node 9 1 1 cg_12_0w44 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v45 : guarded_node 9 1 1 cg_12_0w45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v46 : guarded_node 9 1 0 cg_12_0w46 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v47 : guarded_node 9 1 0 cg_12_0w47 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v48 : guarded_node 9 1 1 cg_12_0w48 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v49 : guarded_node 9 1 0 cg_12_0w49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v50 : guarded_node 9 1 0 cg_12_0w50 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v51 : guarded_node 9 1 1 cg_12_0w51 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v52 : guarded_node 9 1 1 cg_12_0w52 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v53 : guarded_node 9 1 2 cg_12_0w53 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v54 : guarded_node 9 1 0 cg_12_0w54 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v55 : guarded_node 9 1 0 cg_12_0w55 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v56 : guarded_node 9 1 1 cg_12_0w56 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v57 : guarded_node 9 1 1 cg_12_0w57 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v58 : guarded_node 9 1 2 cg_12_0w58 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v59 : guarded_node 9 1 0 cg_12_0w59 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v60 : guarded_node 9 1 0 cg_12_0w60 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v61 : guarded_node 9 1 0 cg_12_0w61 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v62 : guarded_node 9 1 0 cg_12_0w62 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v63 : guarded_node 9 1 1 cg_12_0w63 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v64 : guarded_node 9 1 0 cg_12_0w64 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v65 : guarded_node 9 1 0 cg_12_0w65 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v66 : guarded_node 9 1 0 cg_12_0w66 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v67 : guarded_node 9 1 0 cg_12_0w67 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v68 : guarded_node 9 1 1 cg_12_0w68 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v69 : guarded_node 9 1 1 cg_12_0w69 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v70 : guarded_node 9 1 2 cg_12_0w70 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v71 : guarded_node 9 1 0 cg_12_0w71 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v72 : guarded_node 9 1 0 cg_12_0w72 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v73 : guarded_node 9 1 0 cg_12_0w73 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v74 : guarded_node 9 1 1 cg_12_0w74 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v75 : guarded_node 9 1 1 cg_12_0w75 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v76 : guarded_node 9 1 0 cg_12_0w76 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v77 : guarded_node 9 1 1 cg_12_0w77 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v78 : guarded_node 9 1 1 cg_12_0w78 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v79 : guarded_node 9 1 0 cg_12_0w79 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v80 : guarded_node 9 1 1 cg_12_0w80 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v81 : guarded_node 9 1 1 cg_12_0w81 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v82 : guarded_node 9 1 0 cg_12_0w82 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v83 : guarded_node 9 1 1 cg_12_0w83 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v84 : guarded_node 9 1 1 cg_12_0w84 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v85 : guarded_node 9 1 0 cg_12_0w85 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v86 : guarded_node 9 1 1 cg_12_0w86 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v87 : guarded_node 9 1 1 cg_12_0w87 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v88 : guarded_node 9 1 0 cg_12_0w88 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v89 : guarded_node 9 1 1 cg_12_0w89 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0v90 : guarded_node 9 1 1 cg_12_0w90 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p91 : anyK (guarded_node 9 1) cg_12_0l91 = false := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p90 : anyK (guarded_node 9 1) cg_12_0l90 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w90 cg_12_0l91 cg_12_0v90 cg_12_0p91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p89 : anyK (guarded_node 9 1) cg_12_0l89 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w89 cg_12_0l90 cg_12_0v89 cg_12_0p90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p88 : anyK (guarded_node 9 1) cg_12_0l88 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w88 cg_12_0l89 cg_12_0v88 cg_12_0p89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p87 : anyK (guarded_node 9 1) cg_12_0l87 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w87 cg_12_0l88 cg_12_0v87 cg_12_0p88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p86 : anyK (guarded_node 9 1) cg_12_0l86 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w86 cg_12_0l87 cg_12_0v86 cg_12_0p87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p85 : anyK (guarded_node 9 1) cg_12_0l85 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w85 cg_12_0l86 cg_12_0v85 cg_12_0p86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p84 : anyK (guarded_node 9 1) cg_12_0l84 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w84 cg_12_0l85 cg_12_0v84 cg_12_0p85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p83 : anyK (guarded_node 9 1) cg_12_0l83 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w83 cg_12_0l84 cg_12_0v83 cg_12_0p84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p82 : anyK (guarded_node 9 1) cg_12_0l82 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w82 cg_12_0l83 cg_12_0v82 cg_12_0p83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p81 : anyK (guarded_node 9 1) cg_12_0l81 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w81 cg_12_0l82 cg_12_0v81 cg_12_0p82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p80 : anyK (guarded_node 9 1) cg_12_0l80 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w80 cg_12_0l81 cg_12_0v80 cg_12_0p81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p79 : anyK (guarded_node 9 1) cg_12_0l79 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w79 cg_12_0l80 cg_12_0v79 cg_12_0p80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p78 : anyK (guarded_node 9 1) cg_12_0l78 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w78 cg_12_0l79 cg_12_0v78 cg_12_0p79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p77 : anyK (guarded_node 9 1) cg_12_0l77 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w77 cg_12_0l78 cg_12_0v77 cg_12_0p78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p76 : anyK (guarded_node 9 1) cg_12_0l76 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w76 cg_12_0l77 cg_12_0v76 cg_12_0p77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p75 : anyK (guarded_node 9 1) cg_12_0l75 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w75 cg_12_0l76 cg_12_0v75 cg_12_0p76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p74 : anyK (guarded_node 9 1) cg_12_0l74 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w74 cg_12_0l75 cg_12_0v74 cg_12_0p75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p73 : anyK (guarded_node 9 1) cg_12_0l73 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w73 cg_12_0l74 cg_12_0v73 cg_12_0p74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p72 : anyK (guarded_node 9 1) cg_12_0l72 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w72 cg_12_0l73 cg_12_0v72 cg_12_0p73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p71 : anyK (guarded_node 9 1) cg_12_0l71 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w71 cg_12_0l72 cg_12_0v71 cg_12_0p72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p70 : anyK (guarded_node 9 1) cg_12_0l70 = false := cons_false_guard (guarded_node 9 1) 2 cg_12_0w70 cg_12_0l71 cg_12_0v70 cg_12_0p71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p69 : anyK (guarded_node 9 1) cg_12_0l69 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w69 cg_12_0l70 cg_12_0v69 cg_12_0p70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p68 : anyK (guarded_node 9 1) cg_12_0l68 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w68 cg_12_0l69 cg_12_0v68 cg_12_0p69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p67 : anyK (guarded_node 9 1) cg_12_0l67 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w67 cg_12_0l68 cg_12_0v67 cg_12_0p68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p66 : anyK (guarded_node 9 1) cg_12_0l66 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w66 cg_12_0l67 cg_12_0v66 cg_12_0p67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p65 : anyK (guarded_node 9 1) cg_12_0l65 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w65 cg_12_0l66 cg_12_0v65 cg_12_0p66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p64 : anyK (guarded_node 9 1) cg_12_0l64 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w64 cg_12_0l65 cg_12_0v64 cg_12_0p65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p63 : anyK (guarded_node 9 1) cg_12_0l63 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w63 cg_12_0l64 cg_12_0v63 cg_12_0p64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p62 : anyK (guarded_node 9 1) cg_12_0l62 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w62 cg_12_0l63 cg_12_0v62 cg_12_0p63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p61 : anyK (guarded_node 9 1) cg_12_0l61 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w61 cg_12_0l62 cg_12_0v61 cg_12_0p62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p60 : anyK (guarded_node 9 1) cg_12_0l60 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w60 cg_12_0l61 cg_12_0v60 cg_12_0p61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p59 : anyK (guarded_node 9 1) cg_12_0l59 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w59 cg_12_0l60 cg_12_0v59 cg_12_0p60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p58 : anyK (guarded_node 9 1) cg_12_0l58 = false := cons_false_guard (guarded_node 9 1) 2 cg_12_0w58 cg_12_0l59 cg_12_0v58 cg_12_0p59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p57 : anyK (guarded_node 9 1) cg_12_0l57 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w57 cg_12_0l58 cg_12_0v57 cg_12_0p58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p56 : anyK (guarded_node 9 1) cg_12_0l56 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w56 cg_12_0l57 cg_12_0v56 cg_12_0p57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p55 : anyK (guarded_node 9 1) cg_12_0l55 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w55 cg_12_0l56 cg_12_0v55 cg_12_0p56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p54 : anyK (guarded_node 9 1) cg_12_0l54 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w54 cg_12_0l55 cg_12_0v54 cg_12_0p55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p53 : anyK (guarded_node 9 1) cg_12_0l53 = false := cons_false_guard (guarded_node 9 1) 2 cg_12_0w53 cg_12_0l54 cg_12_0v53 cg_12_0p54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p52 : anyK (guarded_node 9 1) cg_12_0l52 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w52 cg_12_0l53 cg_12_0v52 cg_12_0p53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p51 : anyK (guarded_node 9 1) cg_12_0l51 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w51 cg_12_0l52 cg_12_0v51 cg_12_0p52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p50 : anyK (guarded_node 9 1) cg_12_0l50 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w50 cg_12_0l51 cg_12_0v50 cg_12_0p51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p49 : anyK (guarded_node 9 1) cg_12_0l49 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w49 cg_12_0l50 cg_12_0v49 cg_12_0p50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p48 : anyK (guarded_node 9 1) cg_12_0l48 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w48 cg_12_0l49 cg_12_0v48 cg_12_0p49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p47 : anyK (guarded_node 9 1) cg_12_0l47 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w47 cg_12_0l48 cg_12_0v47 cg_12_0p48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p46 : anyK (guarded_node 9 1) cg_12_0l46 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w46 cg_12_0l47 cg_12_0v46 cg_12_0p47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p45 : anyK (guarded_node 9 1) cg_12_0l45 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w45 cg_12_0l46 cg_12_0v45 cg_12_0p46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p44 : anyK (guarded_node 9 1) cg_12_0l44 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w44 cg_12_0l45 cg_12_0v44 cg_12_0p45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p43 : anyK (guarded_node 9 1) cg_12_0l43 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w43 cg_12_0l44 cg_12_0v43 cg_12_0p44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p42 : anyK (guarded_node 9 1) cg_12_0l42 = false := cons_false_guard (guarded_node 9 1) 2 cg_12_0w42 cg_12_0l43 cg_12_0v42 cg_12_0p43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p41 : anyK (guarded_node 9 1) cg_12_0l41 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w41 cg_12_0l42 cg_12_0v41 cg_12_0p42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p40 : anyK (guarded_node 9 1) cg_12_0l40 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w40 cg_12_0l41 cg_12_0v40 cg_12_0p41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p39 : anyK (guarded_node 9 1) cg_12_0l39 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w39 cg_12_0l40 cg_12_0v39 cg_12_0p40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p38 : anyK (guarded_node 9 1) cg_12_0l38 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w38 cg_12_0l39 cg_12_0v38 cg_12_0p39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p37 : anyK (guarded_node 9 1) cg_12_0l37 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w37 cg_12_0l38 cg_12_0v37 cg_12_0p38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p36 : anyK (guarded_node 9 1) cg_12_0l36 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w36 cg_12_0l37 cg_12_0v36 cg_12_0p37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p35 : anyK (guarded_node 9 1) cg_12_0l35 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w35 cg_12_0l36 cg_12_0v35 cg_12_0p36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p34 : anyK (guarded_node 9 1) cg_12_0l34 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w34 cg_12_0l35 cg_12_0v34 cg_12_0p35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p33 : anyK (guarded_node 9 1) cg_12_0l33 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w33 cg_12_0l34 cg_12_0v33 cg_12_0p34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p32 : anyK (guarded_node 9 1) cg_12_0l32 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w32 cg_12_0l33 cg_12_0v32 cg_12_0p33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p31 : anyK (guarded_node 9 1) cg_12_0l31 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w31 cg_12_0l32 cg_12_0v31 cg_12_0p32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p30 : anyK (guarded_node 9 1) cg_12_0l30 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w30 cg_12_0l31 cg_12_0v30 cg_12_0p31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p29 : anyK (guarded_node 9 1) cg_12_0l29 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w29 cg_12_0l30 cg_12_0v29 cg_12_0p30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p28 : anyK (guarded_node 9 1) cg_12_0l28 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w28 cg_12_0l29 cg_12_0v28 cg_12_0p29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p27 : anyK (guarded_node 9 1) cg_12_0l27 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w27 cg_12_0l28 cg_12_0v27 cg_12_0p28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p26 : anyK (guarded_node 9 1) cg_12_0l26 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w26 cg_12_0l27 cg_12_0v26 cg_12_0p27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p25 : anyK (guarded_node 9 1) cg_12_0l25 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w25 cg_12_0l26 cg_12_0v25 cg_12_0p26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p24 : anyK (guarded_node 9 1) cg_12_0l24 = false := cons_false_guard (guarded_node 9 1) 2 cg_12_0w24 cg_12_0l25 cg_12_0v24 cg_12_0p25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p23 : anyK (guarded_node 9 1) cg_12_0l23 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w23 cg_12_0l24 cg_12_0v23 cg_12_0p24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p22 : anyK (guarded_node 9 1) cg_12_0l22 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w22 cg_12_0l23 cg_12_0v22 cg_12_0p23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p21 : anyK (guarded_node 9 1) cg_12_0l21 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w21 cg_12_0l22 cg_12_0v21 cg_12_0p22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p20 : anyK (guarded_node 9 1) cg_12_0l20 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w20 cg_12_0l21 cg_12_0v20 cg_12_0p21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p19 : anyK (guarded_node 9 1) cg_12_0l19 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w19 cg_12_0l20 cg_12_0v19 cg_12_0p20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p18 : anyK (guarded_node 9 1) cg_12_0l18 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w18 cg_12_0l19 cg_12_0v18 cg_12_0p19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p17 : anyK (guarded_node 9 1) cg_12_0l17 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w17 cg_12_0l18 cg_12_0v17 cg_12_0p18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p16 : anyK (guarded_node 9 1) cg_12_0l16 = false := cons_false_guard (guarded_node 9 1) 2 cg_12_0w16 cg_12_0l17 cg_12_0v16 cg_12_0p17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p15 : anyK (guarded_node 9 1) cg_12_0l15 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w15 cg_12_0l16 cg_12_0v15 cg_12_0p16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p14 : anyK (guarded_node 9 1) cg_12_0l14 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w14 cg_12_0l15 cg_12_0v14 cg_12_0p15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p13 : anyK (guarded_node 9 1) cg_12_0l13 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w13 cg_12_0l14 cg_12_0v13 cg_12_0p14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p12 : anyK (guarded_node 9 1) cg_12_0l12 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w12 cg_12_0l13 cg_12_0v12 cg_12_0p13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p11 : anyK (guarded_node 9 1) cg_12_0l11 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w11 cg_12_0l12 cg_12_0v11 cg_12_0p12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p10 : anyK (guarded_node 9 1) cg_12_0l10 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w10 cg_12_0l11 cg_12_0v10 cg_12_0p11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p9 : anyK (guarded_node 9 1) cg_12_0l9 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w9 cg_12_0l10 cg_12_0v9 cg_12_0p10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p8 : anyK (guarded_node 9 1) cg_12_0l8 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w8 cg_12_0l9 cg_12_0v8 cg_12_0p9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p7 : anyK (guarded_node 9 1) cg_12_0l7 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w7 cg_12_0l8 cg_12_0v7 cg_12_0p8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p6 : anyK (guarded_node 9 1) cg_12_0l6 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w6 cg_12_0l7 cg_12_0v6 cg_12_0p7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p5 : anyK (guarded_node 9 1) cg_12_0l5 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w5 cg_12_0l6 cg_12_0v5 cg_12_0p6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p4 : anyK (guarded_node 9 1) cg_12_0l4 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w4 cg_12_0l5 cg_12_0v4 cg_12_0p5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p3 : anyK (guarded_node 9 1) cg_12_0l3 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w3 cg_12_0l4 cg_12_0v3 cg_12_0p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p2 : anyK (guarded_node 9 1) cg_12_0l2 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w2 cg_12_0l3 cg_12_0v2 cg_12_0p3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p1 : anyK (guarded_node 9 1) cg_12_0l1 = false := cons_false_guard (guarded_node 9 1) 1 cg_12_0w1 cg_12_0l2 cg_12_0v1 cg_12_0p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0p0 : anyK (guarded_node 9 1) cg_12_0l0 = false := cons_false_guard (guarded_node 9 1) 0 cg_12_0w0 cg_12_0l1 cg_12_0v0 cg_12_0p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_0_false : anyK (guarded_node 9 1) (kidsBinRoot true 2 ws_12) = false := replace_false_guard (guarded_node 9 1) cg_12_0eq cg_12_0p0
def cg_12_1w0 : List ℕ := [((((((((((((0xc3f <<< 48) + 0xf87ff0ffe1ff) <<< 48) + 0xc3ff87ff0ffe) <<< 48) + 0x1ffc3ff87fff) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffffffff), rw3, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_12_1l1 : List (ℕ × List ℕ) := []
def cg_12_1l0 : List (ℕ × List ℕ) := (1,cg_12_1w0) :: cg_12_1l1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_1eq : kidsUnRoot false 2 ws_12 = cg_12_1l0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_1v0 : guarded_node 9 0 1 cg_12_1w0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_1p1 : anyK (guarded_node 9 0) cg_12_1l1 = false := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_1p0 : anyK (guarded_node 9 0) cg_12_1l0 = false := cons_false_guard (guarded_node 9 0) 1 cg_12_1w0 cg_12_1l1 cg_12_1v0 cg_12_1p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_12_1_false : anyK (guarded_node 9 0) (kidsUnRoot false 2 ws_12) = false := replace_false_guard (guarded_node 9 0) cg_12_1eq cg_12_1p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_12 : guarded_root 9 1 2 ws_12 = false := guardedRoot_split_pos 9 0 2 ws_12 (by decide) cg_12_0_false cg_12_1_false

def cg_15_0w0 : List ℕ := [((((((((((((0xf <<< 48) + 0xe01fc03f807f) <<< 48) + 0xfe01fc03f8) <<< 48) + 0x7f00fe01fc0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffffffff), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w1 : List ℕ := [((((((((((((0xf <<< 48) + 0xe01fc03f807f) <<< 48) + 0xfe01fc03f8) <<< 48) + 0x7f00fe01fc0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffffffff), rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w2 : List ℕ := [((((((((((((0x31 <<< 48) + 0xe063c0c7818f) <<< 48) + 0x31e063c0c78) <<< 48) + 0x18f031e063c0) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000007fff), rw0, rw2, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w3 : List ℕ := [((((((((((((0x31 <<< 48) + 0xe063c0c7818f) <<< 48) + 0x31e063c0c78) <<< 48) + 0x18f031e063c0) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000007fff), rw2, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w4 : List ℕ := [((((((((((((0x3c1 <<< 48) + 0xe783cf079e0f) <<< 48) + 0x3c1e783cf079) <<< 48) + 0xe0f3c1e783c0) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw0, rw3, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w5 : List ℕ := [((((((((((((0xc01 <<< 48) + 0xf803f007e00f) <<< 48) + 0xc01f803f007e) <<< 48) + 0xfc01f803ff) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x7fff), rw0, rw4, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_15_0w6 : List ℕ := [((((((((((((0xc01 <<< 48) + 0xf803f007e00f) <<< 48) + 0xc01f803f007e) <<< 48) + 0xfc01f803ff) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x7fff), rw4, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_15_0w7 : List ℕ := [0x7fff, rw0, rw5, rw1, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_15_0w8 : List ℕ := [0x7fff, rw5, rw1, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_15_0w9 : List ℕ := [((((((((((((0x41 <<< 48) + 0xe083c107820f) <<< 48) + 0x41e083c1078) <<< 48) + 0x20f041e083c0) <<< 48) + 0xfffe00) <<< 48) + 0xfff) <<< 48) + 0xe0003fffffff), rw0, rw5, rw1, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_15_0w10 : List ℕ := [((((((((((0x200040008001 <<< 48) + 0x200040008) <<< 48) + 0x1000200040) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw0, rw6, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w11 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw0, rw6, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w12 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw6, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w13 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w14 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w15 : List ℕ := [((((((((((0x400080010002 <<< 48) + 0x400080010) <<< 48) + 0x2000400080) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw0, rw7, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w16 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw0, rw7, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w17 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw7, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w18 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w19 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w20 : List ℕ := [((((((((((0x800100020004 <<< 48) + 0x800100020) <<< 48) + 0x4000800100) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw0, rw8, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w21 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw0, rw8, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w22 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw8, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w23 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w24 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w25 : List ℕ := [((((((((((((0x3e <<< 48) + 0x7c00f801f0) <<< 48) + 0x3e007c00f80) <<< 48) + 0x1f003e007c00) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffff8000), rw1, rw2, rw0, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w26 : List ℕ := [((((((((((((0x3e <<< 48) + 0x7c00f801f0) <<< 48) + 0x3e007c00f80) <<< 48) + 0x1f003e007c00) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffff8000), rw2, rw0, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w27 : List ℕ := [((((((((((((0x3ce <<< 48) + 0x79c0f381e70) <<< 48) + 0x3ce079c0f381) <<< 48) + 0xe703ce079c00) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw3, rw0, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w28 : List ℕ := [((((((((((((0xc0e <<< 48) + 0x181c30386070) <<< 48) + 0xc0e181c30386) <<< 48) + 0x70c0e181c3f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw1, rw4, rw0, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_15_0w29 : List ℕ := [0x3fff8000, rw1, rw5, rw0, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_15_0w30 : List ℕ := [((((((((((((0x4e <<< 48) + 0x9c01380270) <<< 48) + 0x4e009c01380) <<< 48) + 0x27004e009c00) <<< 48) + 0xfffe00) <<< 48) + 0xfff) <<< 48) + 0xffffffffffff), rw1, rw5, rw0, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_15_0w31 : List ℕ := [((((((((((((0x2 <<< 48) + 0x400080010) <<< 48) + 0x2000400080) <<< 48) + 0x10002000400) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw1, rw6, rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w32 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw1, rw6, rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w33 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw6, rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w34 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w35 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w36 : List ℕ := [0x1fffc0000000, rw1, rw7, rw0, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w37 : List ℕ := [((((((((((((0x50e <<< 48) + 0x4a1c94392872) <<< 48) + 0x50e4a1c94392) <<< 48) + 0x87250e4a1c80) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffffff8000), rw1, rw7, rw0, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w38 : List ℕ := [((((((((((((0x4 <<< 48) + 0x800100020) <<< 48) + 0x4000800100) <<< 48) + 0x20004000800) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw1, rw8, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w39 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw8, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w40 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw8, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w41 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w42 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w43 : List ℕ := [((((((((((((0x3f0 <<< 48) + 0x7e00fc01f80) <<< 48) + 0x3f007e00fc01) <<< 48) + 0xf803f007e000) <<< 48) + 0x1ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw3, rw0, rw1, rw4, rw5, rw6, rw7, rw8]
def cg_15_0w44 : List ℕ := [((((((((((((0xc30 <<< 48) + 0x186030c06180) <<< 48) + 0xc30186030c06) <<< 48) + 0x180c3018603f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw2, rw4, rw0, rw1, rw3, rw5, rw6, rw7, rw8]
def cg_15_0w45 : List ℕ := [0xfffe00000000000, rw2, rw5, rw0, rw1, rw3, rw4, rw6, rw7, rw8]
def cg_15_0w46 : List ℕ := [((((((((((((0x70 <<< 48) + 0xe001c00380) <<< 48) + 0x7000e001c00) <<< 48) + 0x38007000e000) <<< 48) + 0xfffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe0003fffffff), rw2, rw5, rw0, rw1, rw3, rw4, rw6, rw7, rw8]
def cg_15_0w47 : List ℕ := [((0x7fff000 <<< 48) + 0x0), rw2, rw6, rw0, rw1, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w48 : List ℕ := [((((((((((((0xb2 <<< 48) + 0x216442c88591) <<< 48) + 0xb2216442c88) <<< 48) + 0x5910b2216440) <<< 48) + 0x7fff000000) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw2, rw6, rw0, rw1, rw3, rw4, rw5, rw7, rw8]
def cg_15_0w49 : List ℕ := [((0x3fff8000000 <<< 48) + 0x0), rw2, rw7, rw0, rw1, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w50 : List ℕ := [((((((((((((0x530 <<< 48) + 0x4a6094c12982) <<< 48) + 0x5304a6094c12) <<< 48) + 0x9825304a6080) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffc0000000), rw2, rw7, rw0, rw1, rw3, rw4, rw5, rw6, rw8]
def cg_15_0w51 : List ℕ := [((((((((((((0x10 <<< 48) + 0x2000400080) <<< 48) + 0x10002000400) <<< 48) + 0x80010002000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw2, rw8, rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w52 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw8, rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w53 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw8, rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w54 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w55 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_15_0w56 : List ℕ := [((((((((((((0xfc0 <<< 48) + 0x1f803f007e00) <<< 48) + 0xfc01f803f007) <<< 48) + 0xe00fc01f803f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw4, rw0, rw1, rw2, rw5, rw6, rw7, rw8]
def cg_15_0w57 : List ℕ := [((((((((((((0xfc0 <<< 48) + 0x1f803f007e00) <<< 48) + 0xfc01f803f007) <<< 48) + 0xe00fc01f803f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw4, rw0, rw1, rw2, rw5, rw6, rw7, rw8]
def cg_15_0w58 : List ℕ := [((((((((((((0x40 <<< 48) + 0x8001000200) <<< 48) + 0x40008001000) <<< 48) + 0x200040008000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw3, rw5, rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_15_0w59 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw3, rw5, rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_15_0w60 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_15_0w61 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw3, rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_15_0w62 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_15_0w63 : List ℕ := [((((((((((((0x80 <<< 48) + 0x10002000400) <<< 48) + 0x80010002000) <<< 48) + 0x400080010000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw3, rw6, rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_15_0w64 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw3, rw6, rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_15_0w65 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw6, rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_15_0w66 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw3, rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_15_0w67 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_15_0w68 : List ℕ := [((((((((((((0x100 <<< 48) + 0x20004000800) <<< 48) + 0x100020004000) <<< 48) + 0x800100020000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw3, rw7, rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_15_0w69 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw3, rw7, rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_15_0w70 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_15_0w71 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw3, rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_15_0w72 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_15_0w73 : List ℕ := [((((0x1ff <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw8, rw0, rw1, rw2, rw4, rw5, rw6, rw7]
def cg_15_0w74 : List ℕ := [((((0x1ff <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw8, rw0, rw1, rw2, rw4, rw5, rw6, rw7]
def cg_15_0w75 : List ℕ := [((((((((((((0x3d4 <<< 48) + 0x87a90f521ea4) <<< 48) + 0x3d487a90f521) <<< 48) + 0xea43d487a93f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw8, rw0, rw1, rw2, rw4, rw5, rw6, rw7]
def cg_15_0w76 : List ℕ := [((((0xfffe00 <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw5, rw0, rw1, rw2, rw3, rw6, rw7, rw8]
def cg_15_0w77 : List ℕ := [((((((((((((0xc40 <<< 48) + 0x188031006200) <<< 48) + 0xc40188031006) <<< 48) + 0x200c4018803f) <<< 48) + 0xfffffffffe00) <<< 48) + 0xfff) <<< 48) + 0xe0003fffffff), rw4, rw5, rw0, rw1, rw2, rw3, rw6, rw7, rw8]
def cg_15_0w78 : List ℕ := [((((0x7fff000000 <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw6, rw0, rw1, rw2, rw3, rw5, rw7, rw8]
def cg_15_0w79 : List ℕ := [((((((((((((0xc82 <<< 48) + 0x39047208e411) <<< 48) + 0xc8239047208e) <<< 48) + 0x411c8239047f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x7fff000) <<< 48) + 0x0), rw4, rw6, rw0, rw1, rw2, rw3, rw5, rw7, rw8]
def cg_15_0w80 : List ℕ := [((((((((((((0x400 <<< 48) + 0x80010002000) <<< 48) + 0x400080010002) <<< 48) + 0x400080000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw7, rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_15_0w81 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw4, rw7, rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_15_0w82 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_15_0w83 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw4, rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_15_0w84 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_15_0w85 : List ℕ := [((((((0x3f <<< 48) + 0xff8000000000) <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw8, rw0, rw1, rw2, rw3, rw5, rw6, rw7]
def cg_15_0w86 : List ℕ := [((((((((((((0xc14 <<< 48) + 0x9829305260a4) <<< 48) + 0xc14982930526) <<< 48) + 0xa4c1498293f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw4, rw8, rw0, rw1, rw2, rw3, rw5, rw6, rw7]
def cg_15_0w87 : List ℕ := [((((((((((((0xc2 <<< 48) + 0x218443088611) <<< 48) + 0xc2218443088) <<< 48) + 0x6110c2218440) <<< 48) + 0x7ffffffe00) <<< 48) + 0x7ffffff) <<< 48) + 0xe0003fffffff), rw5, rw6, rw0, rw1, rw2, rw3, rw4, rw7, rw8]
def cg_15_0w88 : List ℕ := [((((((((((((0xc2 <<< 48) + 0x218443088611) <<< 48) + 0xc2218443088) <<< 48) + 0x6110c2218440) <<< 48) + 0x7ffffffe00) <<< 48) + 0x7ffffff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw3, rw4, rw7, rw8]
def cg_15_0w89 : List ℕ := [((((((((((((0x540 <<< 48) + 0x4a8095012a02) <<< 48) + 0x5404a8095012) <<< 48) + 0xa025404a8080) <<< 48) + 0xfffe00) <<< 48) + 0x3fff8000fff) <<< 48) + 0xffffffffffff), rw5, rw7, rw0, rw1, rw2, rw3, rw4, rw6, rw8]
def cg_15_0w90 : List ℕ := [((((((((((((0x540 <<< 48) + 0x4a8095012a02) <<< 48) + 0x5404a8095012) <<< 48) + 0xa025404a8080) <<< 48) + 0xfffe00) <<< 48) + 0x3fff8000fff) <<< 48) + 0xffffffffffff), rw5, rw0, rw1, rw2, rw3, rw4, rw6, rw8]
def cg_15_0w91 : List ℕ := [((((((((((((0x54 <<< 48) + 0x80a9015202a4) <<< 48) + 0x5480a901520) <<< 48) + 0x2a405480a93f) <<< 48) + 0xff8000ffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw5, rw8, rw0, rw1, rw2, rw3, rw4, rw6, rw7]
def cg_15_0w92 : List ℕ := [((((((((((((0x582 <<< 48) + 0x6b04d609ac13) <<< 48) + 0x5826b04d609a) <<< 48) + 0xc135826b04c0) <<< 48) + 0x7fff000000) <<< 48) + 0x3fffffff000) <<< 48) + 0x1fffc0000000), rw6, rw7, rw0, rw1, rw2, rw3, rw4, rw5, rw8]
def cg_15_0w93 : List ℕ := [((((((((((((0x96 <<< 48) + 0xa12d425a84b5) <<< 48) + 0x96a12d425a8) <<< 48) + 0x4b5096a12d7f) <<< 48) + 0xffffff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw6, rw8, rw0, rw1, rw2, rw3, rw4, rw5, rw7]
def cg_15_0w94 : List ℕ := [((((((((((((0x514 <<< 48) + 0xca29945328a6) <<< 48) + 0x514ca2994532) <<< 48) + 0x8a6514ca29bf) <<< 48) + 0xff80000001ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw7, rw8, rw0, rw1, rw2, rw3, rw4, rw5, rw6]
def cg_15_0l95 : List (ℕ × List ℕ) := []
def cg_15_0l94 : List (ℕ × List ℕ) := (0,cg_15_0w94) :: cg_15_0l95
def cg_15_0l93 : List (ℕ × List ℕ) := (0,cg_15_0w93) :: cg_15_0l94
def cg_15_0l92 : List (ℕ × List ℕ) := (0,cg_15_0w92) :: cg_15_0l93
def cg_15_0l91 : List (ℕ × List ℕ) := (0,cg_15_0w91) :: cg_15_0l92
def cg_15_0l90 : List (ℕ × List ℕ) := (1,cg_15_0w90) :: cg_15_0l91
def cg_15_0l89 : List (ℕ × List ℕ) := (0,cg_15_0w89) :: cg_15_0l90
def cg_15_0l88 : List (ℕ × List ℕ) := (1,cg_15_0w88) :: cg_15_0l89
def cg_15_0l87 : List (ℕ × List ℕ) := (0,cg_15_0w87) :: cg_15_0l88
def cg_15_0l86 : List (ℕ × List ℕ) := (0,cg_15_0w86) :: cg_15_0l87
def cg_15_0l85 : List (ℕ × List ℕ) := (0,cg_15_0w85) :: cg_15_0l86
def cg_15_0l84 : List (ℕ × List ℕ) := (2,cg_15_0w84) :: cg_15_0l85
def cg_15_0l83 : List (ℕ × List ℕ) := (1,cg_15_0w83) :: cg_15_0l84
def cg_15_0l82 : List (ℕ × List ℕ) := (1,cg_15_0w82) :: cg_15_0l83
def cg_15_0l81 : List (ℕ × List ℕ) := (0,cg_15_0w81) :: cg_15_0l82
def cg_15_0l80 : List (ℕ × List ℕ) := (0,cg_15_0w80) :: cg_15_0l81
def cg_15_0l79 : List (ℕ × List ℕ) := (0,cg_15_0w79) :: cg_15_0l80
def cg_15_0l78 : List (ℕ × List ℕ) := (0,cg_15_0w78) :: cg_15_0l79
def cg_15_0l77 : List (ℕ × List ℕ) := (0,cg_15_0w77) :: cg_15_0l78
def cg_15_0l76 : List (ℕ × List ℕ) := (0,cg_15_0w76) :: cg_15_0l77
def cg_15_0l75 : List (ℕ × List ℕ) := (0,cg_15_0w75) :: cg_15_0l76
def cg_15_0l74 : List (ℕ × List ℕ) := (1,cg_15_0w74) :: cg_15_0l75
def cg_15_0l73 : List (ℕ × List ℕ) := (0,cg_15_0w73) :: cg_15_0l74
def cg_15_0l72 : List (ℕ × List ℕ) := (2,cg_15_0w72) :: cg_15_0l73
def cg_15_0l71 : List (ℕ × List ℕ) := (1,cg_15_0w71) :: cg_15_0l72
def cg_15_0l70 : List (ℕ × List ℕ) := (1,cg_15_0w70) :: cg_15_0l71
def cg_15_0l69 : List (ℕ × List ℕ) := (0,cg_15_0w69) :: cg_15_0l70
def cg_15_0l68 : List (ℕ × List ℕ) := (0,cg_15_0w68) :: cg_15_0l69
def cg_15_0l67 : List (ℕ × List ℕ) := (2,cg_15_0w67) :: cg_15_0l68
def cg_15_0l66 : List (ℕ × List ℕ) := (1,cg_15_0w66) :: cg_15_0l67
def cg_15_0l65 : List (ℕ × List ℕ) := (1,cg_15_0w65) :: cg_15_0l66
def cg_15_0l64 : List (ℕ × List ℕ) := (0,cg_15_0w64) :: cg_15_0l65
def cg_15_0l63 : List (ℕ × List ℕ) := (0,cg_15_0w63) :: cg_15_0l64
def cg_15_0l62 : List (ℕ × List ℕ) := (2,cg_15_0w62) :: cg_15_0l63
def cg_15_0l61 : List (ℕ × List ℕ) := (1,cg_15_0w61) :: cg_15_0l62
def cg_15_0l60 : List (ℕ × List ℕ) := (1,cg_15_0w60) :: cg_15_0l61
def cg_15_0l59 : List (ℕ × List ℕ) := (0,cg_15_0w59) :: cg_15_0l60
def cg_15_0l58 : List (ℕ × List ℕ) := (0,cg_15_0w58) :: cg_15_0l59
def cg_15_0l57 : List (ℕ × List ℕ) := (1,cg_15_0w57) :: cg_15_0l58
def cg_15_0l56 : List (ℕ × List ℕ) := (0,cg_15_0w56) :: cg_15_0l57
def cg_15_0l55 : List (ℕ × List ℕ) := (2,cg_15_0w55) :: cg_15_0l56
def cg_15_0l54 : List (ℕ × List ℕ) := (1,cg_15_0w54) :: cg_15_0l55
def cg_15_0l53 : List (ℕ × List ℕ) := (1,cg_15_0w53) :: cg_15_0l54
def cg_15_0l52 : List (ℕ × List ℕ) := (0,cg_15_0w52) :: cg_15_0l53
def cg_15_0l51 : List (ℕ × List ℕ) := (0,cg_15_0w51) :: cg_15_0l52
def cg_15_0l50 : List (ℕ × List ℕ) := (0,cg_15_0w50) :: cg_15_0l51
def cg_15_0l49 : List (ℕ × List ℕ) := (0,cg_15_0w49) :: cg_15_0l50
def cg_15_0l48 : List (ℕ × List ℕ) := (0,cg_15_0w48) :: cg_15_0l49
def cg_15_0l47 : List (ℕ × List ℕ) := (0,cg_15_0w47) :: cg_15_0l48
def cg_15_0l46 : List (ℕ × List ℕ) := (0,cg_15_0w46) :: cg_15_0l47
def cg_15_0l45 : List (ℕ × List ℕ) := (0,cg_15_0w45) :: cg_15_0l46
def cg_15_0l44 : List (ℕ × List ℕ) := (0,cg_15_0w44) :: cg_15_0l45
def cg_15_0l43 : List (ℕ × List ℕ) := (0,cg_15_0w43) :: cg_15_0l44
def cg_15_0l42 : List (ℕ × List ℕ) := (2,cg_15_0w42) :: cg_15_0l43
def cg_15_0l41 : List (ℕ × List ℕ) := (1,cg_15_0w41) :: cg_15_0l42
def cg_15_0l40 : List (ℕ × List ℕ) := (1,cg_15_0w40) :: cg_15_0l41
def cg_15_0l39 : List (ℕ × List ℕ) := (0,cg_15_0w39) :: cg_15_0l40
def cg_15_0l38 : List (ℕ × List ℕ) := (0,cg_15_0w38) :: cg_15_0l39
def cg_15_0l37 : List (ℕ × List ℕ) := (0,cg_15_0w37) :: cg_15_0l38
def cg_15_0l36 : List (ℕ × List ℕ) := (0,cg_15_0w36) :: cg_15_0l37
def cg_15_0l35 : List (ℕ × List ℕ) := (2,cg_15_0w35) :: cg_15_0l36
def cg_15_0l34 : List (ℕ × List ℕ) := (1,cg_15_0w34) :: cg_15_0l35
def cg_15_0l33 : List (ℕ × List ℕ) := (1,cg_15_0w33) :: cg_15_0l34
def cg_15_0l32 : List (ℕ × List ℕ) := (0,cg_15_0w32) :: cg_15_0l33
def cg_15_0l31 : List (ℕ × List ℕ) := (0,cg_15_0w31) :: cg_15_0l32
def cg_15_0l30 : List (ℕ × List ℕ) := (0,cg_15_0w30) :: cg_15_0l31
def cg_15_0l29 : List (ℕ × List ℕ) := (0,cg_15_0w29) :: cg_15_0l30
def cg_15_0l28 : List (ℕ × List ℕ) := (0,cg_15_0w28) :: cg_15_0l29
def cg_15_0l27 : List (ℕ × List ℕ) := (0,cg_15_0w27) :: cg_15_0l28
def cg_15_0l26 : List (ℕ × List ℕ) := (1,cg_15_0w26) :: cg_15_0l27
def cg_15_0l25 : List (ℕ × List ℕ) := (0,cg_15_0w25) :: cg_15_0l26
def cg_15_0l24 : List (ℕ × List ℕ) := (2,cg_15_0w24) :: cg_15_0l25
def cg_15_0l23 : List (ℕ × List ℕ) := (1,cg_15_0w23) :: cg_15_0l24
def cg_15_0l22 : List (ℕ × List ℕ) := (1,cg_15_0w22) :: cg_15_0l23
def cg_15_0l21 : List (ℕ × List ℕ) := (0,cg_15_0w21) :: cg_15_0l22
def cg_15_0l20 : List (ℕ × List ℕ) := (0,cg_15_0w20) :: cg_15_0l21
def cg_15_0l19 : List (ℕ × List ℕ) := (2,cg_15_0w19) :: cg_15_0l20
def cg_15_0l18 : List (ℕ × List ℕ) := (1,cg_15_0w18) :: cg_15_0l19
def cg_15_0l17 : List (ℕ × List ℕ) := (1,cg_15_0w17) :: cg_15_0l18
def cg_15_0l16 : List (ℕ × List ℕ) := (0,cg_15_0w16) :: cg_15_0l17
def cg_15_0l15 : List (ℕ × List ℕ) := (0,cg_15_0w15) :: cg_15_0l16
def cg_15_0l14 : List (ℕ × List ℕ) := (2,cg_15_0w14) :: cg_15_0l15
def cg_15_0l13 : List (ℕ × List ℕ) := (1,cg_15_0w13) :: cg_15_0l14
def cg_15_0l12 : List (ℕ × List ℕ) := (1,cg_15_0w12) :: cg_15_0l13
def cg_15_0l11 : List (ℕ × List ℕ) := (0,cg_15_0w11) :: cg_15_0l12
def cg_15_0l10 : List (ℕ × List ℕ) := (0,cg_15_0w10) :: cg_15_0l11
def cg_15_0l9 : List (ℕ × List ℕ) := (0,cg_15_0w9) :: cg_15_0l10
def cg_15_0l8 : List (ℕ × List ℕ) := (1,cg_15_0w8) :: cg_15_0l9
def cg_15_0l7 : List (ℕ × List ℕ) := (0,cg_15_0w7) :: cg_15_0l8
def cg_15_0l6 : List (ℕ × List ℕ) := (1,cg_15_0w6) :: cg_15_0l7
def cg_15_0l5 : List (ℕ × List ℕ) := (0,cg_15_0w5) :: cg_15_0l6
def cg_15_0l4 : List (ℕ × List ℕ) := (0,cg_15_0w4) :: cg_15_0l5
def cg_15_0l3 : List (ℕ × List ℕ) := (1,cg_15_0w3) :: cg_15_0l4
def cg_15_0l2 : List (ℕ × List ℕ) := (0,cg_15_0w2) :: cg_15_0l3
def cg_15_0l1 : List (ℕ × List ℕ) := (1,cg_15_0w1) :: cg_15_0l2
def cg_15_0l0 : List (ℕ × List ℕ) := (0,cg_15_0w0) :: cg_15_0l1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0eq : kidsBinRoot false 2 ws_15 = cg_15_0l0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedZeroStep (k e : ℕ) (ws : List ℕ) (hg : isGoal ws = false)
    (h : anyK (guarded_node k 0) (kidsBin false e ws) = false) :
    guarded_node (k+1) 0 e ws = false := by
  have he : eligible e 0 ws = true := by simp [eligible]
  rw [guarded_node, if_pos he]
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v0 : guarded_node 9 0 0 cg_15_0w0 = false := by decide +kernel
def cg_15_0v1kids := kidsBin false 1 cg_15_0w1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v1part0 : anyK (guarded_node 8 0) ((cg_15_0v1kids.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v1part16 : anyK (guarded_node 8 0) ((cg_15_0v1kids.drop 16).take 19) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v1part35 : anyK (guarded_node 8 0) ((cg_15_0v1kids.drop 35).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v1from38 : anyK (guarded_node 8 0) (cg_15_0v1kids.drop 38) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v1from35 : anyK (guarded_node 8 0) (cg_15_0v1kids.drop 35) = false := chainK (guarded_node 8 0) cg_15_0v1kids 35 3 38 rfl cg_15_0v1part35 cg_15_0v1from38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v1from16 : anyK (guarded_node 8 0) (cg_15_0v1kids.drop 16) = false := chainK (guarded_node 8 0) cg_15_0v1kids 16 19 35 rfl cg_15_0v1part16 cg_15_0v1from35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v1from0 : anyK (guarded_node 8 0) (cg_15_0v1kids.drop 0) = false := chainK (guarded_node 8 0) cg_15_0v1kids 0 16 16 rfl cg_15_0v1part0 cg_15_0v1from16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v1 : guarded_node 9 0 1 cg_15_0w1 = false := guardedZeroStep 8 1 cg_15_0w1 (by decide) cg_15_0v1from0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v2 : guarded_node 9 0 0 cg_15_0w2 = false := by decide +kernel
def cg_15_0v3kids := kidsBin false 1 cg_15_0w3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v3part0 : anyK (guarded_node 8 0) ((cg_15_0v3kids.drop 0).take 14) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v3part14 : anyK (guarded_node 8 0) ((cg_15_0v3kids.drop 14).take 21) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v3from35 : anyK (guarded_node 8 0) (cg_15_0v3kids.drop 35) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v3from14 : anyK (guarded_node 8 0) (cg_15_0v3kids.drop 14) = false := chainK (guarded_node 8 0) cg_15_0v3kids 14 21 35 rfl cg_15_0v3part14 cg_15_0v3from35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v3from0 : anyK (guarded_node 8 0) (cg_15_0v3kids.drop 0) = false := chainK (guarded_node 8 0) cg_15_0v3kids 0 14 14 rfl cg_15_0v3part0 cg_15_0v3from14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v3 : guarded_node 9 0 1 cg_15_0w3 = false := guardedZeroStep 8 1 cg_15_0w3 (by decide) cg_15_0v3from0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v4 : guarded_node 9 0 0 cg_15_0w4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v5 : guarded_node 9 0 0 cg_15_0w5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v6 : guarded_node 9 0 1 cg_15_0w6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v7 : guarded_node 9 0 0 cg_15_0w7 = false := by decide +kernel
def cg_15_0v8kids := kidsBin false 1 cg_15_0w8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8part0 : anyK (guarded_node 8 0) ((cg_15_0v8kids.drop 0).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8part4 : anyK (guarded_node 8 0) ((cg_15_0v8kids.drop 4).take 13) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8part17 : anyK (guarded_node 8 0) ((cg_15_0v8kids.drop 17).take 10) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8part27 : anyK (guarded_node 8 0) ((cg_15_0v8kids.drop 27).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8part30 : anyK (guarded_node 8 0) ((cg_15_0v8kids.drop 30).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8part33 : anyK (guarded_node 8 0) ((cg_15_0v8kids.drop 33).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8part37 : anyK (guarded_node 8 0) ((cg_15_0v8kids.drop 37).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8from45 : anyK (guarded_node 8 0) (cg_15_0v8kids.drop 45) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8from37 : anyK (guarded_node 8 0) (cg_15_0v8kids.drop 37) = false := chainK (guarded_node 8 0) cg_15_0v8kids 37 8 45 rfl cg_15_0v8part37 cg_15_0v8from45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8from33 : anyK (guarded_node 8 0) (cg_15_0v8kids.drop 33) = false := chainK (guarded_node 8 0) cg_15_0v8kids 33 4 37 rfl cg_15_0v8part33 cg_15_0v8from37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8from30 : anyK (guarded_node 8 0) (cg_15_0v8kids.drop 30) = false := chainK (guarded_node 8 0) cg_15_0v8kids 30 3 33 rfl cg_15_0v8part30 cg_15_0v8from33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8from27 : anyK (guarded_node 8 0) (cg_15_0v8kids.drop 27) = false := chainK (guarded_node 8 0) cg_15_0v8kids 27 3 30 rfl cg_15_0v8part27 cg_15_0v8from30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8from17 : anyK (guarded_node 8 0) (cg_15_0v8kids.drop 17) = false := chainK (guarded_node 8 0) cg_15_0v8kids 17 10 27 rfl cg_15_0v8part17 cg_15_0v8from27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8from4 : anyK (guarded_node 8 0) (cg_15_0v8kids.drop 4) = false := chainK (guarded_node 8 0) cg_15_0v8kids 4 13 17 rfl cg_15_0v8part4 cg_15_0v8from17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8from0 : anyK (guarded_node 8 0) (cg_15_0v8kids.drop 0) = false := chainK (guarded_node 8 0) cg_15_0v8kids 0 4 4 rfl cg_15_0v8part0 cg_15_0v8from4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v8 : guarded_node 9 0 1 cg_15_0w8 = false := guardedZeroStep 8 1 cg_15_0w8 (by decide) cg_15_0v8from0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v9 : guarded_node 9 0 0 cg_15_0w9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v10 : guarded_node 9 0 0 cg_15_0w10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v11 : guarded_node 9 0 0 cg_15_0w11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v12 : guarded_node 9 0 1 cg_15_0w12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v13 : guarded_node 9 0 1 cg_15_0w13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v14 : guarded_node 9 0 2 cg_15_0w14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v15 : guarded_node 9 0 0 cg_15_0w15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v16 : guarded_node 9 0 0 cg_15_0w16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v17 : guarded_node 9 0 1 cg_15_0w17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v18 : guarded_node 9 0 1 cg_15_0w18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v19 : guarded_node 9 0 2 cg_15_0w19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v20 : guarded_node 9 0 0 cg_15_0w20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v21 : guarded_node 9 0 0 cg_15_0w21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v22 : guarded_node 9 0 1 cg_15_0w22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v23 : guarded_node 9 0 1 cg_15_0w23 = false := by decide +kernel
def cg_15_0v24kids := kidsBin false 2 cg_15_0w24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v24part0 : anyK (guarded_node 8 0) ((cg_15_0v24kids.drop 0).take 18) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v24part18 : anyK (guarded_node 8 0) ((cg_15_0v24kids.drop 18).take 27) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v24part45 : anyK (guarded_node 8 0) ((cg_15_0v24kids.drop 45).take 10) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v24from55 : anyK (guarded_node 8 0) (cg_15_0v24kids.drop 55) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v24from45 : anyK (guarded_node 8 0) (cg_15_0v24kids.drop 45) = false := chainK (guarded_node 8 0) cg_15_0v24kids 45 10 55 rfl cg_15_0v24part45 cg_15_0v24from55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v24from18 : anyK (guarded_node 8 0) (cg_15_0v24kids.drop 18) = false := chainK (guarded_node 8 0) cg_15_0v24kids 18 27 45 rfl cg_15_0v24part18 cg_15_0v24from45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v24from0 : anyK (guarded_node 8 0) (cg_15_0v24kids.drop 0) = false := chainK (guarded_node 8 0) cg_15_0v24kids 0 18 18 rfl cg_15_0v24part0 cg_15_0v24from18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v24 : guarded_node 9 0 2 cg_15_0w24 = false := guardedZeroStep 8 2 cg_15_0w24 (by decide) cg_15_0v24from0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v25 : guarded_node 9 0 0 cg_15_0w25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v26 : guarded_node 9 0 1 cg_15_0w26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v27 : guarded_node 9 0 0 cg_15_0w27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v28 : guarded_node 9 0 0 cg_15_0w28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v29 : guarded_node 9 0 0 cg_15_0w29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v30 : guarded_node 9 0 0 cg_15_0w30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v31 : guarded_node 9 0 0 cg_15_0w31 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v32 : guarded_node 9 0 0 cg_15_0w32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v33 : guarded_node 9 0 1 cg_15_0w33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v34 : guarded_node 9 0 1 cg_15_0w34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v35 : guarded_node 9 0 2 cg_15_0w35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v36 : guarded_node 9 0 0 cg_15_0w36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v37 : guarded_node 9 0 0 cg_15_0w37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v38 : guarded_node 9 0 0 cg_15_0w38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v39 : guarded_node 9 0 0 cg_15_0w39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v40 : guarded_node 9 0 1 cg_15_0w40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v41 : guarded_node 9 0 1 cg_15_0w41 = false := by decide +kernel
def cg_15_0v42kids := kidsBin false 2 cg_15_0w42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42part0 : anyK (guarded_node 8 0) ((cg_15_0v42kids.drop 0).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42part5 : anyK (guarded_node 8 0) ((cg_15_0v42kids.drop 5).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42part7 : anyK (guarded_node 8 0) ((cg_15_0v42kids.drop 7).take 11) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42part18 : anyK (guarded_node 8 0) ((cg_15_0v42kids.drop 18).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42part26 : anyK (guarded_node 8 0) ((cg_15_0v42kids.drop 26).take 12) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42part38 : anyK (guarded_node 8 0) ((cg_15_0v42kids.drop 38).take 10) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42part48 : anyK (guarded_node 8 0) ((cg_15_0v42kids.drop 48).take 11) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42part59 : anyK (guarded_node 8 0) ((cg_15_0v42kids.drop 59).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from61 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 61) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from59 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 59) = false := chainK (guarded_node 8 0) cg_15_0v42kids 59 2 61 rfl cg_15_0v42part59 cg_15_0v42from61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from48 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 48) = false := chainK (guarded_node 8 0) cg_15_0v42kids 48 11 59 rfl cg_15_0v42part48 cg_15_0v42from59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from38 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 38) = false := chainK (guarded_node 8 0) cg_15_0v42kids 38 10 48 rfl cg_15_0v42part38 cg_15_0v42from48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from26 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 26) = false := chainK (guarded_node 8 0) cg_15_0v42kids 26 12 38 rfl cg_15_0v42part26 cg_15_0v42from38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from18 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 18) = false := chainK (guarded_node 8 0) cg_15_0v42kids 18 8 26 rfl cg_15_0v42part18 cg_15_0v42from26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from7 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 7) = false := chainK (guarded_node 8 0) cg_15_0v42kids 7 11 18 rfl cg_15_0v42part7 cg_15_0v42from18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from5 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 5) = false := chainK (guarded_node 8 0) cg_15_0v42kids 5 2 7 rfl cg_15_0v42part5 cg_15_0v42from7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42from0 : anyK (guarded_node 8 0) (cg_15_0v42kids.drop 0) = false := chainK (guarded_node 8 0) cg_15_0v42kids 0 5 5 rfl cg_15_0v42part0 cg_15_0v42from5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v42 : guarded_node 9 0 2 cg_15_0w42 = false := guardedZeroStep 8 2 cg_15_0w42 (by decide) cg_15_0v42from0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v43 : guarded_node 9 0 0 cg_15_0w43 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v44 : guarded_node 9 0 0 cg_15_0w44 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v45 : guarded_node 9 0 0 cg_15_0w45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v46 : guarded_node 9 0 0 cg_15_0w46 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v47 : guarded_node 9 0 0 cg_15_0w47 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v48 : guarded_node 9 0 0 cg_15_0w48 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v49 : guarded_node 9 0 0 cg_15_0w49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v50 : guarded_node 9 0 0 cg_15_0w50 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v51 : guarded_node 9 0 0 cg_15_0w51 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v52 : guarded_node 9 0 0 cg_15_0w52 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v53 : guarded_node 9 0 1 cg_15_0w53 = false := by decide +kernel
def cg_15_0v54kids := kidsBin false 1 cg_15_0w54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v54part0 : anyK (guarded_node 8 0) ((cg_15_0v54kids.drop 0).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v54part7 : anyK (guarded_node 8 0) ((cg_15_0v54kids.drop 7).take 17) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v54part24 : anyK (guarded_node 8 0) ((cg_15_0v54kids.drop 24).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v54from40 : anyK (guarded_node 8 0) (cg_15_0v54kids.drop 40) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v54from24 : anyK (guarded_node 8 0) (cg_15_0v54kids.drop 24) = false := chainK (guarded_node 8 0) cg_15_0v54kids 24 16 40 rfl cg_15_0v54part24 cg_15_0v54from40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v54from7 : anyK (guarded_node 8 0) (cg_15_0v54kids.drop 7) = false := chainK (guarded_node 8 0) cg_15_0v54kids 7 17 24 rfl cg_15_0v54part7 cg_15_0v54from24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v54from0 : anyK (guarded_node 8 0) (cg_15_0v54kids.drop 0) = false := chainK (guarded_node 8 0) cg_15_0v54kids 0 7 7 rfl cg_15_0v54part0 cg_15_0v54from7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v54 : guarded_node 9 0 1 cg_15_0w54 = false := guardedZeroStep 8 1 cg_15_0w54 (by decide) cg_15_0v54from0
def cg_15_0v55kids := kidsBin false 2 cg_15_0w55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55part0 : anyK (guarded_node 8 0) ((cg_15_0v55kids.drop 0).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55part5 : anyK (guarded_node 8 0) ((cg_15_0v55kids.drop 5).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55part7 : anyK (guarded_node 8 0) ((cg_15_0v55kids.drop 7).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55part14 : anyK (guarded_node 8 0) ((cg_15_0v55kids.drop 14).take 15) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55part29 : anyK (guarded_node 8 0) ((cg_15_0v55kids.drop 29).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55part37 : anyK (guarded_node 8 0) ((cg_15_0v55kids.drop 37).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55part45 : anyK (guarded_node 8 0) ((cg_15_0v55kids.drop 45).take 11) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55part56 : anyK (guarded_node 8 0) ((cg_15_0v55kids.drop 56).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from60 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 60) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from56 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 56) = false := chainK (guarded_node 8 0) cg_15_0v55kids 56 4 60 rfl cg_15_0v55part56 cg_15_0v55from60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from45 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 45) = false := chainK (guarded_node 8 0) cg_15_0v55kids 45 11 56 rfl cg_15_0v55part45 cg_15_0v55from56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from37 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 37) = false := chainK (guarded_node 8 0) cg_15_0v55kids 37 8 45 rfl cg_15_0v55part37 cg_15_0v55from45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from29 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 29) = false := chainK (guarded_node 8 0) cg_15_0v55kids 29 8 37 rfl cg_15_0v55part29 cg_15_0v55from37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from14 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 14) = false := chainK (guarded_node 8 0) cg_15_0v55kids 14 15 29 rfl cg_15_0v55part14 cg_15_0v55from29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from7 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 7) = false := chainK (guarded_node 8 0) cg_15_0v55kids 7 7 14 rfl cg_15_0v55part7 cg_15_0v55from14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from5 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 5) = false := chainK (guarded_node 8 0) cg_15_0v55kids 5 2 7 rfl cg_15_0v55part5 cg_15_0v55from7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55from0 : anyK (guarded_node 8 0) (cg_15_0v55kids.drop 0) = false := chainK (guarded_node 8 0) cg_15_0v55kids 0 5 5 rfl cg_15_0v55part0 cg_15_0v55from5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v55 : guarded_node 9 0 2 cg_15_0w55 = false := guardedZeroStep 8 2 cg_15_0w55 (by decide) cg_15_0v55from0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v56 : guarded_node 9 0 0 cg_15_0w56 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v57 : guarded_node 9 0 1 cg_15_0w57 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v58 : guarded_node 9 0 0 cg_15_0w58 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v59 : guarded_node 9 0 0 cg_15_0w59 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v60 : guarded_node 9 0 1 cg_15_0w60 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v61 : guarded_node 9 0 1 cg_15_0w61 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v62 : guarded_node 9 0 2 cg_15_0w62 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v63 : guarded_node 9 0 0 cg_15_0w63 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v64 : guarded_node 9 0 0 cg_15_0w64 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v65 : guarded_node 9 0 1 cg_15_0w65 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v66 : guarded_node 9 0 1 cg_15_0w66 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v67 : guarded_node 9 0 2 cg_15_0w67 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v68 : guarded_node 9 0 0 cg_15_0w68 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v69 : guarded_node 9 0 0 cg_15_0w69 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v70 : guarded_node 9 0 1 cg_15_0w70 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v71 : guarded_node 9 0 1 cg_15_0w71 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v72 : guarded_node 9 0 2 cg_15_0w72 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v73 : guarded_node 9 0 0 cg_15_0w73 = false := by decide +kernel
def cg_15_0v74kids := kidsBin false 1 cg_15_0w74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74part0 : anyK (guarded_node 8 0) ((cg_15_0v74kids.drop 0).take 15) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74part15 : anyK (guarded_node 8 0) ((cg_15_0v74kids.drop 15).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74part23 : anyK (guarded_node 8 0) ((cg_15_0v74kids.drop 23).take 13) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74part36 : anyK (guarded_node 8 0) ((cg_15_0v74kids.drop 36).take 9) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74from45 : anyK (guarded_node 8 0) (cg_15_0v74kids.drop 45) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74from36 : anyK (guarded_node 8 0) (cg_15_0v74kids.drop 36) = false := chainK (guarded_node 8 0) cg_15_0v74kids 36 9 45 rfl cg_15_0v74part36 cg_15_0v74from45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74from23 : anyK (guarded_node 8 0) (cg_15_0v74kids.drop 23) = false := chainK (guarded_node 8 0) cg_15_0v74kids 23 13 36 rfl cg_15_0v74part23 cg_15_0v74from36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74from15 : anyK (guarded_node 8 0) (cg_15_0v74kids.drop 15) = false := chainK (guarded_node 8 0) cg_15_0v74kids 15 8 23 rfl cg_15_0v74part15 cg_15_0v74from23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74from0 : anyK (guarded_node 8 0) (cg_15_0v74kids.drop 0) = false := chainK (guarded_node 8 0) cg_15_0v74kids 0 15 15 rfl cg_15_0v74part0 cg_15_0v74from15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v74 : guarded_node 9 0 1 cg_15_0w74 = false := guardedZeroStep 8 1 cg_15_0w74 (by decide) cg_15_0v74from0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v75 : guarded_node 9 0 0 cg_15_0w75 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v76 : guarded_node 9 0 0 cg_15_0w76 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v77 : guarded_node 9 0 0 cg_15_0w77 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v78 : guarded_node 9 0 0 cg_15_0w78 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v79 : guarded_node 9 0 0 cg_15_0w79 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v80 : guarded_node 9 0 0 cg_15_0w80 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v81 : guarded_node 9 0 0 cg_15_0w81 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v82 : guarded_node 9 0 1 cg_15_0w82 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v83 : guarded_node 9 0 1 cg_15_0w83 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v84 : guarded_node 9 0 2 cg_15_0w84 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v85 : guarded_node 9 0 0 cg_15_0w85 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v86 : guarded_node 9 0 0 cg_15_0w86 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v87 : guarded_node 9 0 0 cg_15_0w87 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v88 : guarded_node 9 0 1 cg_15_0w88 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v89 : guarded_node 9 0 0 cg_15_0w89 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v90 : guarded_node 9 0 1 cg_15_0w90 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v91 : guarded_node 9 0 0 cg_15_0w91 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v92 : guarded_node 9 0 0 cg_15_0w92 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v93 : guarded_node 9 0 0 cg_15_0w93 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0v94 : guarded_node 9 0 0 cg_15_0w94 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p95 : anyK (guarded_node 9 0) cg_15_0l95 = false := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p94 : anyK (guarded_node 9 0) cg_15_0l94 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w94 cg_15_0l95 cg_15_0v94 cg_15_0p95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p93 : anyK (guarded_node 9 0) cg_15_0l93 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w93 cg_15_0l94 cg_15_0v93 cg_15_0p94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p92 : anyK (guarded_node 9 0) cg_15_0l92 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w92 cg_15_0l93 cg_15_0v92 cg_15_0p93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p91 : anyK (guarded_node 9 0) cg_15_0l91 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w91 cg_15_0l92 cg_15_0v91 cg_15_0p92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p90 : anyK (guarded_node 9 0) cg_15_0l90 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w90 cg_15_0l91 cg_15_0v90 cg_15_0p91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p89 : anyK (guarded_node 9 0) cg_15_0l89 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w89 cg_15_0l90 cg_15_0v89 cg_15_0p90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p88 : anyK (guarded_node 9 0) cg_15_0l88 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w88 cg_15_0l89 cg_15_0v88 cg_15_0p89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p87 : anyK (guarded_node 9 0) cg_15_0l87 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w87 cg_15_0l88 cg_15_0v87 cg_15_0p88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p86 : anyK (guarded_node 9 0) cg_15_0l86 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w86 cg_15_0l87 cg_15_0v86 cg_15_0p87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p85 : anyK (guarded_node 9 0) cg_15_0l85 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w85 cg_15_0l86 cg_15_0v85 cg_15_0p86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p84 : anyK (guarded_node 9 0) cg_15_0l84 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w84 cg_15_0l85 cg_15_0v84 cg_15_0p85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p83 : anyK (guarded_node 9 0) cg_15_0l83 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w83 cg_15_0l84 cg_15_0v83 cg_15_0p84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p82 : anyK (guarded_node 9 0) cg_15_0l82 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w82 cg_15_0l83 cg_15_0v82 cg_15_0p83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p81 : anyK (guarded_node 9 0) cg_15_0l81 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w81 cg_15_0l82 cg_15_0v81 cg_15_0p82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p80 : anyK (guarded_node 9 0) cg_15_0l80 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w80 cg_15_0l81 cg_15_0v80 cg_15_0p81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p79 : anyK (guarded_node 9 0) cg_15_0l79 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w79 cg_15_0l80 cg_15_0v79 cg_15_0p80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p78 : anyK (guarded_node 9 0) cg_15_0l78 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w78 cg_15_0l79 cg_15_0v78 cg_15_0p79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p77 : anyK (guarded_node 9 0) cg_15_0l77 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w77 cg_15_0l78 cg_15_0v77 cg_15_0p78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p76 : anyK (guarded_node 9 0) cg_15_0l76 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w76 cg_15_0l77 cg_15_0v76 cg_15_0p77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p75 : anyK (guarded_node 9 0) cg_15_0l75 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w75 cg_15_0l76 cg_15_0v75 cg_15_0p76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p74 : anyK (guarded_node 9 0) cg_15_0l74 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w74 cg_15_0l75 cg_15_0v74 cg_15_0p75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p73 : anyK (guarded_node 9 0) cg_15_0l73 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w73 cg_15_0l74 cg_15_0v73 cg_15_0p74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p72 : anyK (guarded_node 9 0) cg_15_0l72 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w72 cg_15_0l73 cg_15_0v72 cg_15_0p73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p71 : anyK (guarded_node 9 0) cg_15_0l71 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w71 cg_15_0l72 cg_15_0v71 cg_15_0p72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p70 : anyK (guarded_node 9 0) cg_15_0l70 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w70 cg_15_0l71 cg_15_0v70 cg_15_0p71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p69 : anyK (guarded_node 9 0) cg_15_0l69 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w69 cg_15_0l70 cg_15_0v69 cg_15_0p70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p68 : anyK (guarded_node 9 0) cg_15_0l68 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w68 cg_15_0l69 cg_15_0v68 cg_15_0p69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p67 : anyK (guarded_node 9 0) cg_15_0l67 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w67 cg_15_0l68 cg_15_0v67 cg_15_0p68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p66 : anyK (guarded_node 9 0) cg_15_0l66 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w66 cg_15_0l67 cg_15_0v66 cg_15_0p67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p65 : anyK (guarded_node 9 0) cg_15_0l65 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w65 cg_15_0l66 cg_15_0v65 cg_15_0p66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p64 : anyK (guarded_node 9 0) cg_15_0l64 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w64 cg_15_0l65 cg_15_0v64 cg_15_0p65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p63 : anyK (guarded_node 9 0) cg_15_0l63 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w63 cg_15_0l64 cg_15_0v63 cg_15_0p64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p62 : anyK (guarded_node 9 0) cg_15_0l62 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w62 cg_15_0l63 cg_15_0v62 cg_15_0p63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p61 : anyK (guarded_node 9 0) cg_15_0l61 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w61 cg_15_0l62 cg_15_0v61 cg_15_0p62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p60 : anyK (guarded_node 9 0) cg_15_0l60 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w60 cg_15_0l61 cg_15_0v60 cg_15_0p61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p59 : anyK (guarded_node 9 0) cg_15_0l59 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w59 cg_15_0l60 cg_15_0v59 cg_15_0p60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p58 : anyK (guarded_node 9 0) cg_15_0l58 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w58 cg_15_0l59 cg_15_0v58 cg_15_0p59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p57 : anyK (guarded_node 9 0) cg_15_0l57 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w57 cg_15_0l58 cg_15_0v57 cg_15_0p58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p56 : anyK (guarded_node 9 0) cg_15_0l56 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w56 cg_15_0l57 cg_15_0v56 cg_15_0p57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p55 : anyK (guarded_node 9 0) cg_15_0l55 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w55 cg_15_0l56 cg_15_0v55 cg_15_0p56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p54 : anyK (guarded_node 9 0) cg_15_0l54 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w54 cg_15_0l55 cg_15_0v54 cg_15_0p55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p53 : anyK (guarded_node 9 0) cg_15_0l53 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w53 cg_15_0l54 cg_15_0v53 cg_15_0p54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p52 : anyK (guarded_node 9 0) cg_15_0l52 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w52 cg_15_0l53 cg_15_0v52 cg_15_0p53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p51 : anyK (guarded_node 9 0) cg_15_0l51 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w51 cg_15_0l52 cg_15_0v51 cg_15_0p52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p50 : anyK (guarded_node 9 0) cg_15_0l50 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w50 cg_15_0l51 cg_15_0v50 cg_15_0p51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p49 : anyK (guarded_node 9 0) cg_15_0l49 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w49 cg_15_0l50 cg_15_0v49 cg_15_0p50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p48 : anyK (guarded_node 9 0) cg_15_0l48 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w48 cg_15_0l49 cg_15_0v48 cg_15_0p49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p47 : anyK (guarded_node 9 0) cg_15_0l47 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w47 cg_15_0l48 cg_15_0v47 cg_15_0p48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p46 : anyK (guarded_node 9 0) cg_15_0l46 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w46 cg_15_0l47 cg_15_0v46 cg_15_0p47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p45 : anyK (guarded_node 9 0) cg_15_0l45 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w45 cg_15_0l46 cg_15_0v45 cg_15_0p46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p44 : anyK (guarded_node 9 0) cg_15_0l44 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w44 cg_15_0l45 cg_15_0v44 cg_15_0p45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p43 : anyK (guarded_node 9 0) cg_15_0l43 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w43 cg_15_0l44 cg_15_0v43 cg_15_0p44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p42 : anyK (guarded_node 9 0) cg_15_0l42 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w42 cg_15_0l43 cg_15_0v42 cg_15_0p43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p41 : anyK (guarded_node 9 0) cg_15_0l41 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w41 cg_15_0l42 cg_15_0v41 cg_15_0p42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p40 : anyK (guarded_node 9 0) cg_15_0l40 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w40 cg_15_0l41 cg_15_0v40 cg_15_0p41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p39 : anyK (guarded_node 9 0) cg_15_0l39 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w39 cg_15_0l40 cg_15_0v39 cg_15_0p40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p38 : anyK (guarded_node 9 0) cg_15_0l38 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w38 cg_15_0l39 cg_15_0v38 cg_15_0p39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p37 : anyK (guarded_node 9 0) cg_15_0l37 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w37 cg_15_0l38 cg_15_0v37 cg_15_0p38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p36 : anyK (guarded_node 9 0) cg_15_0l36 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w36 cg_15_0l37 cg_15_0v36 cg_15_0p37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p35 : anyK (guarded_node 9 0) cg_15_0l35 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w35 cg_15_0l36 cg_15_0v35 cg_15_0p36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p34 : anyK (guarded_node 9 0) cg_15_0l34 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w34 cg_15_0l35 cg_15_0v34 cg_15_0p35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p33 : anyK (guarded_node 9 0) cg_15_0l33 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w33 cg_15_0l34 cg_15_0v33 cg_15_0p34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p32 : anyK (guarded_node 9 0) cg_15_0l32 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w32 cg_15_0l33 cg_15_0v32 cg_15_0p33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p31 : anyK (guarded_node 9 0) cg_15_0l31 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w31 cg_15_0l32 cg_15_0v31 cg_15_0p32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p30 : anyK (guarded_node 9 0) cg_15_0l30 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w30 cg_15_0l31 cg_15_0v30 cg_15_0p31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p29 : anyK (guarded_node 9 0) cg_15_0l29 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w29 cg_15_0l30 cg_15_0v29 cg_15_0p30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p28 : anyK (guarded_node 9 0) cg_15_0l28 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w28 cg_15_0l29 cg_15_0v28 cg_15_0p29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p27 : anyK (guarded_node 9 0) cg_15_0l27 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w27 cg_15_0l28 cg_15_0v27 cg_15_0p28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p26 : anyK (guarded_node 9 0) cg_15_0l26 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w26 cg_15_0l27 cg_15_0v26 cg_15_0p27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p25 : anyK (guarded_node 9 0) cg_15_0l25 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w25 cg_15_0l26 cg_15_0v25 cg_15_0p26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p24 : anyK (guarded_node 9 0) cg_15_0l24 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w24 cg_15_0l25 cg_15_0v24 cg_15_0p25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p23 : anyK (guarded_node 9 0) cg_15_0l23 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w23 cg_15_0l24 cg_15_0v23 cg_15_0p24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p22 : anyK (guarded_node 9 0) cg_15_0l22 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w22 cg_15_0l23 cg_15_0v22 cg_15_0p23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p21 : anyK (guarded_node 9 0) cg_15_0l21 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w21 cg_15_0l22 cg_15_0v21 cg_15_0p22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p20 : anyK (guarded_node 9 0) cg_15_0l20 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w20 cg_15_0l21 cg_15_0v20 cg_15_0p21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p19 : anyK (guarded_node 9 0) cg_15_0l19 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w19 cg_15_0l20 cg_15_0v19 cg_15_0p20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p18 : anyK (guarded_node 9 0) cg_15_0l18 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w18 cg_15_0l19 cg_15_0v18 cg_15_0p19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p17 : anyK (guarded_node 9 0) cg_15_0l17 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w17 cg_15_0l18 cg_15_0v17 cg_15_0p18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p16 : anyK (guarded_node 9 0) cg_15_0l16 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w16 cg_15_0l17 cg_15_0v16 cg_15_0p17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p15 : anyK (guarded_node 9 0) cg_15_0l15 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w15 cg_15_0l16 cg_15_0v15 cg_15_0p16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p14 : anyK (guarded_node 9 0) cg_15_0l14 = false := cons_false_guard (guarded_node 9 0) 2 cg_15_0w14 cg_15_0l15 cg_15_0v14 cg_15_0p15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p13 : anyK (guarded_node 9 0) cg_15_0l13 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w13 cg_15_0l14 cg_15_0v13 cg_15_0p14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p12 : anyK (guarded_node 9 0) cg_15_0l12 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w12 cg_15_0l13 cg_15_0v12 cg_15_0p13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p11 : anyK (guarded_node 9 0) cg_15_0l11 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w11 cg_15_0l12 cg_15_0v11 cg_15_0p12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p10 : anyK (guarded_node 9 0) cg_15_0l10 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w10 cg_15_0l11 cg_15_0v10 cg_15_0p11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p9 : anyK (guarded_node 9 0) cg_15_0l9 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w9 cg_15_0l10 cg_15_0v9 cg_15_0p10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p8 : anyK (guarded_node 9 0) cg_15_0l8 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w8 cg_15_0l9 cg_15_0v8 cg_15_0p9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p7 : anyK (guarded_node 9 0) cg_15_0l7 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w7 cg_15_0l8 cg_15_0v7 cg_15_0p8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p6 : anyK (guarded_node 9 0) cg_15_0l6 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w6 cg_15_0l7 cg_15_0v6 cg_15_0p7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p5 : anyK (guarded_node 9 0) cg_15_0l5 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w5 cg_15_0l6 cg_15_0v5 cg_15_0p6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p4 : anyK (guarded_node 9 0) cg_15_0l4 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w4 cg_15_0l5 cg_15_0v4 cg_15_0p5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p3 : anyK (guarded_node 9 0) cg_15_0l3 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w3 cg_15_0l4 cg_15_0v3 cg_15_0p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p2 : anyK (guarded_node 9 0) cg_15_0l2 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w2 cg_15_0l3 cg_15_0v2 cg_15_0p3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p1 : anyK (guarded_node 9 0) cg_15_0l1 = false := cons_false_guard (guarded_node 9 0) 1 cg_15_0w1 cg_15_0l2 cg_15_0v1 cg_15_0p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0p0 : anyK (guarded_node 9 0) cg_15_0l0 = false := cons_false_guard (guarded_node 9 0) 0 cg_15_0w0 cg_15_0l1 cg_15_0v0 cg_15_0p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_15_0_false : anyK (guarded_node 9 0) (kidsBinRoot false 2 ws_15) = false := replace_false_guard (guarded_node 9 0) cg_15_0eq cg_15_0p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_15 : guarded_root 9 0 2 ws_15 = false := guardedRoot_split_zero 9 2 ws_15 (by decide) cg_15_0_false

def cg_16_0w0 : List ℕ := [((((((((((((0xf <<< 48) + 0xe01fc03f807f) <<< 48) + 0xfe01fc03f8) <<< 48) + 0x7f00fe01fc0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffffffff), rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w1 : List ℕ := [((((((((((((0xf <<< 48) + 0xe01fc03f807f) <<< 48) + 0xfe01fc03f8) <<< 48) + 0x7f00fe01fc0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffffffff), rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w2 : List ℕ := [((((((((((((0x31 <<< 48) + 0xe063c0c7818f) <<< 48) + 0x31e063c0c78) <<< 48) + 0x18f031e063c0) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000007fff), rw2, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w3 : List ℕ := [((((((((((((0x31 <<< 48) + 0xe063c0c7818f) <<< 48) + 0x31e063c0c78) <<< 48) + 0x18f031e063c0) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000007fff), rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w4 : List ℕ := [((((((((((((0x3c1 <<< 48) + 0xe783cf079e0f) <<< 48) + 0x3c1e783cf079) <<< 48) + 0xe0f3c1e783c0) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw3, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w5 : List ℕ := [((((((((((((0x3c1 <<< 48) + 0xe783cf079e0f) <<< 48) + 0x3c1e783cf079) <<< 48) + 0xe0f3c1e783c0) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w6 : List ℕ := [((((((((((((0xc01 <<< 48) + 0xf803f007e00f) <<< 48) + 0xc01f803f007e) <<< 48) + 0xfc01f803ff) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x7fff), rw4, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_16_0w7 : List ℕ := [((((((((((((0xc01 <<< 48) + 0xf803f007e00f) <<< 48) + 0xc01f803f007e) <<< 48) + 0xfc01f803ff) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x7fff), rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_16_0w8 : List ℕ := [0x7fff, rw5, rw1, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_16_0w9 : List ℕ := [((((((((((((0x41 <<< 48) + 0xe083c107820f) <<< 48) + 0x41e083c1078) <<< 48) + 0x20f041e083c0) <<< 48) + 0xfffe00) <<< 48) + 0xfff) <<< 48) + 0xe0003fffffff), rw5, rw1, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_16_0w10 : List ℕ := [((((((((((0x200040008001 <<< 48) + 0x200040008) <<< 48) + 0x1000200040) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw6, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w11 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw6, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w12 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w13 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w14 : List ℕ := [((((((((((0x400080010002 <<< 48) + 0x400080010) <<< 48) + 0x2000400080) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw7, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_16_0w15 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw7, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_16_0w16 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_16_0w17 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_16_0w18 : List ℕ := [((((((((((0x800100020004 <<< 48) + 0x800100020) <<< 48) + 0x4000800100) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw8, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w19 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw8, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w20 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w21 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w22 : List ℕ := [((((((((((((0x3e <<< 48) + 0x7c00f801f0) <<< 48) + 0x3e007c00f80) <<< 48) + 0x1f003e007c00) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffff8000), rw2, rw0, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w23 : List ℕ := [((((((((((((0x3e <<< 48) + 0x7c00f801f0) <<< 48) + 0x3e007c00f80) <<< 48) + 0x1f003e007c00) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffff8000), rw1, rw0, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w24 : List ℕ := [((((((((((((0x3ce <<< 48) + 0x79c0f381e70) <<< 48) + 0x3ce079c0f381) <<< 48) + 0xe703ce079c00) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw3, rw0, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w25 : List ℕ := [((((((((((((0x3ce <<< 48) + 0x79c0f381e70) <<< 48) + 0x3ce079c0f381) <<< 48) + 0xe703ce079c00) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w26 : List ℕ := [((((((((((((0xc0e <<< 48) + 0x181c30386070) <<< 48) + 0xc0e181c30386) <<< 48) + 0x70c0e181c3f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw4, rw0, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_16_0w27 : List ℕ := [((((((((((((0xc0e <<< 48) + 0x181c30386070) <<< 48) + 0xc0e181c30386) <<< 48) + 0x70c0e181c3f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_16_0w28 : List ℕ := [0x3fff8000, rw5, rw0, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_16_0w29 : List ℕ := [((((((((((((0x4e <<< 48) + 0x9c01380270) <<< 48) + 0x4e009c01380) <<< 48) + 0x27004e009c00) <<< 48) + 0xfffe00) <<< 48) + 0xfff) <<< 48) + 0xffffffffffff), rw5, rw0, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_16_0w30 : List ℕ := [((((((((((((0x2 <<< 48) + 0x400080010) <<< 48) + 0x2000400080) <<< 48) + 0x10002000400) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw6, rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w31 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw6, rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w32 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w33 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw0, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w34 : List ℕ := [0x1fffc0000000, rw7, rw0, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_16_0w35 : List ℕ := [((((((((((((0x50e <<< 48) + 0x4a1c94392872) <<< 48) + 0x50e4a1c94392) <<< 48) + 0x87250e4a1c80) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffffff8000), rw7, rw0, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_16_0w36 : List ℕ := [((((((((((((0x4 <<< 48) + 0x800100020) <<< 48) + 0x4000800100) <<< 48) + 0x20004000800) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw8, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w37 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw8, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w38 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w39 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw0, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w40 : List ℕ := [((((((((((((0x3f0 <<< 48) + 0x7e00fc01f80) <<< 48) + 0x3f007e00fc01) <<< 48) + 0xf803f007e000) <<< 48) + 0x1ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw3, rw0, rw1, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w41 : List ℕ := [((((((((((((0x3f0 <<< 48) + 0x7e00fc01f80) <<< 48) + 0x3f007e00fc01) <<< 48) + 0xf803f007e000) <<< 48) + 0x1ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw0, rw1, rw4, rw5, rw6, rw7, rw8]
def cg_16_0w42 : List ℕ := [((((((((((((0xc30 <<< 48) + 0x186030c06180) <<< 48) + 0xc30186030c06) <<< 48) + 0x180c3018603f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw4, rw0, rw1, rw3, rw5, rw6, rw7, rw8]
def cg_16_0w43 : List ℕ := [((((((((((((0xc30 <<< 48) + 0x186030c06180) <<< 48) + 0xc30186030c06) <<< 48) + 0x180c3018603f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw2, rw0, rw1, rw3, rw5, rw6, rw7, rw8]
def cg_16_0w44 : List ℕ := [0xfffe00000000000, rw5, rw0, rw1, rw3, rw4, rw6, rw7, rw8]
def cg_16_0w45 : List ℕ := [((((((((((((0x70 <<< 48) + 0xe001c00380) <<< 48) + 0x7000e001c00) <<< 48) + 0x38007000e000) <<< 48) + 0xfffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw3, rw4, rw6, rw7, rw8]
def cg_16_0w46 : List ℕ := [((0x7fff000 <<< 48) + 0x0), rw6, rw0, rw1, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w47 : List ℕ := [((((((((((((0xb2 <<< 48) + 0x216442c88591) <<< 48) + 0xb2216442c88) <<< 48) + 0x5910b2216440) <<< 48) + 0x7fff000000) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw6, rw0, rw1, rw3, rw4, rw5, rw7, rw8]
def cg_16_0w48 : List ℕ := [((0x3fff8000000 <<< 48) + 0x0), rw7, rw0, rw1, rw3, rw4, rw5, rw6, rw8]
def cg_16_0w49 : List ℕ := [((((((((((((0x530 <<< 48) + 0x4a6094c12982) <<< 48) + 0x5304a6094c12) <<< 48) + 0x9825304a6080) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffc0000000), rw7, rw0, rw1, rw3, rw4, rw5, rw6, rw8]
def cg_16_0w50 : List ℕ := [((((((((((((0x10 <<< 48) + 0x2000400080) <<< 48) + 0x10002000400) <<< 48) + 0x80010002000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw8, rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w51 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw8, rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w52 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w53 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw0, rw1, rw3, rw4, rw5, rw6, rw7]
def cg_16_0w54 : List ℕ := [((((((((((((0xfc0 <<< 48) + 0x1f803f007e00) <<< 48) + 0xfc01f803f007) <<< 48) + 0xe00fc01f803f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw4, rw0, rw1, rw2, rw5, rw6, rw7, rw8]
def cg_16_0w55 : List ℕ := [((((((((((((0xfc0 <<< 48) + 0x1f803f007e00) <<< 48) + 0xfc01f803f007) <<< 48) + 0xe00fc01f803f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw0, rw1, rw2, rw5, rw6, rw7, rw8]
def cg_16_0w56 : List ℕ := [((((((((((((0x40 <<< 48) + 0x8001000200) <<< 48) + 0x40008001000) <<< 48) + 0x200040008000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw5, rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_16_0w57 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_16_0w58 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw3, rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_16_0w59 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw0, rw1, rw2, rw4, rw6, rw7, rw8]
def cg_16_0w60 : List ℕ := [((((((((((((0x80 <<< 48) + 0x10002000400) <<< 48) + 0x80010002000) <<< 48) + 0x400080010000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw6, rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_16_0w61 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw6, rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_16_0w62 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw3, rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_16_0w63 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw0, rw1, rw2, rw4, rw5, rw7, rw8]
def cg_16_0w64 : List ℕ := [((((((((((((0x100 <<< 48) + 0x20004000800) <<< 48) + 0x100020004000) <<< 48) + 0x800100020000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw7, rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_16_0w65 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_16_0w66 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw3, rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_16_0w67 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw0, rw1, rw2, rw4, rw5, rw6, rw8]
def cg_16_0w68 : List ℕ := [((((0x1ff <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw8, rw0, rw1, rw2, rw4, rw5, rw6, rw7]
def cg_16_0w69 : List ℕ := [((((((((((((0x3d4 <<< 48) + 0x87a90f521ea4) <<< 48) + 0x3d487a90f521) <<< 48) + 0xea43d487a93f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw8, rw0, rw1, rw2, rw4, rw5, rw6, rw7]
def cg_16_0w70 : List ℕ := [((((0xfffe00 <<< 48) + 0x0) <<< 48) + 0x0), rw5, rw0, rw1, rw2, rw3, rw6, rw7, rw8]
def cg_16_0w71 : List ℕ := [((((((((((((0xc40 <<< 48) + 0x188031006200) <<< 48) + 0xc40188031006) <<< 48) + 0x200c4018803f) <<< 48) + 0xfffffffffe00) <<< 48) + 0xfff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw3, rw6, rw7, rw8]
def cg_16_0w72 : List ℕ := [((((0x7fff000000 <<< 48) + 0x0) <<< 48) + 0x0), rw6, rw0, rw1, rw2, rw3, rw5, rw7, rw8]
def cg_16_0w73 : List ℕ := [((((((((((((0xc82 <<< 48) + 0x39047208e411) <<< 48) + 0xc8239047208e) <<< 48) + 0x411c8239047f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x7fff000) <<< 48) + 0x0), rw6, rw0, rw1, rw2, rw3, rw5, rw7, rw8]
def cg_16_0w74 : List ℕ := [((((((((((((0x400 <<< 48) + 0x80010002000) <<< 48) + 0x400080010002) <<< 48) + 0x400080000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw7, rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_16_0w75 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_16_0w76 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw4, rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_16_0w77 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw0, rw1, rw2, rw3, rw5, rw6, rw8]
def cg_16_0w78 : List ℕ := [((((((0x3f <<< 48) + 0xff8000000000) <<< 48) + 0x0) <<< 48) + 0x0), rw8, rw0, rw1, rw2, rw3, rw5, rw6, rw7]
def cg_16_0w79 : List ℕ := [((((((((((((0xc14 <<< 48) + 0x9829305260a4) <<< 48) + 0xc14982930526) <<< 48) + 0xa4c1498293f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw8, rw0, rw1, rw2, rw3, rw5, rw6, rw7]
def cg_16_0w80 : List ℕ := [((((((((((((0xc2 <<< 48) + 0x218443088611) <<< 48) + 0xc2218443088) <<< 48) + 0x6110c2218440) <<< 48) + 0x7ffffffe00) <<< 48) + 0x7ffffff) <<< 48) + 0xe0003fffffff), rw6, rw0, rw1, rw2, rw3, rw4, rw7, rw8]
def cg_16_0w81 : List ℕ := [((((((((((((0xc2 <<< 48) + 0x218443088611) <<< 48) + 0xc2218443088) <<< 48) + 0x6110c2218440) <<< 48) + 0x7ffffffe00) <<< 48) + 0x7ffffff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw3, rw4, rw7, rw8]
def cg_16_0w82 : List ℕ := [((((((((((((0x540 <<< 48) + 0x4a8095012a02) <<< 48) + 0x5404a8095012) <<< 48) + 0xa025404a8080) <<< 48) + 0xfffe00) <<< 48) + 0x3fff8000fff) <<< 48) + 0xffffffffffff), rw7, rw0, rw1, rw2, rw3, rw4, rw6, rw8]
def cg_16_0w83 : List ℕ := [((((((((((((0x540 <<< 48) + 0x4a8095012a02) <<< 48) + 0x5404a8095012) <<< 48) + 0xa025404a8080) <<< 48) + 0xfffe00) <<< 48) + 0x3fff8000fff) <<< 48) + 0xffffffffffff), rw5, rw0, rw1, rw2, rw3, rw4, rw6, rw8]
def cg_16_0w84 : List ℕ := [((((((((((((0x54 <<< 48) + 0x80a9015202a4) <<< 48) + 0x5480a901520) <<< 48) + 0x2a405480a93f) <<< 48) + 0xff8000ffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw8, rw0, rw1, rw2, rw3, rw4, rw6, rw7]
def cg_16_0w85 : List ℕ := [((((((((((((0x54 <<< 48) + 0x80a9015202a4) <<< 48) + 0x5480a901520) <<< 48) + 0x2a405480a93f) <<< 48) + 0xff8000ffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw3, rw4, rw6, rw7]
def cg_16_0w86 : List ℕ := [((((((((((((0x582 <<< 48) + 0x6b04d609ac13) <<< 48) + 0x5826b04d609a) <<< 48) + 0xc135826b04c0) <<< 48) + 0x7fff000000) <<< 48) + 0x3fffffff000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw3, rw4, rw5, rw8]
def cg_16_0w87 : List ℕ := [((((((((((((0x582 <<< 48) + 0x6b04d609ac13) <<< 48) + 0x5826b04d609a) <<< 48) + 0xc135826b04c0) <<< 48) + 0x7fff000000) <<< 48) + 0x3fffffff000) <<< 48) + 0x1fffc0000000), rw6, rw0, rw1, rw2, rw3, rw4, rw5, rw8]
def cg_16_0w88 : List ℕ := [((((((((((((0x96 <<< 48) + 0xa12d425a84b5) <<< 48) + 0x96a12d425a8) <<< 48) + 0x4b5096a12d7f) <<< 48) + 0xffffff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw8, rw0, rw1, rw2, rw3, rw4, rw5, rw7]
def cg_16_0w89 : List ℕ := [((((((((((((0x96 <<< 48) + 0xa12d425a84b5) <<< 48) + 0x96a12d425a8) <<< 48) + 0x4b5096a12d7f) <<< 48) + 0xffffff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw6, rw0, rw1, rw2, rw3, rw4, rw5, rw7]
def cg_16_0w90 : List ℕ := [((((((((((((0x514 <<< 48) + 0xca29945328a6) <<< 48) + 0x514ca2994532) <<< 48) + 0x8a6514ca29bf) <<< 48) + 0xff80000001ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw8, rw0, rw1, rw2, rw3, rw4, rw5, rw6]
def cg_16_0w91 : List ℕ := [((((((((((((0x514 <<< 48) + 0xca29945328a6) <<< 48) + 0x514ca2994532) <<< 48) + 0x8a6514ca29bf) <<< 48) + 0xff80000001ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw3, rw4, rw5, rw6]
def cg_16_0l92 : List (ℕ × List ℕ) := []
def cg_16_0l91 : List (ℕ × List ℕ) := (0,cg_16_0w91) :: cg_16_0l92
def cg_16_0l90 : List (ℕ × List ℕ) := (0,cg_16_0w90) :: cg_16_0l91
def cg_16_0l89 : List (ℕ × List ℕ) := (0,cg_16_0w89) :: cg_16_0l90
def cg_16_0l88 : List (ℕ × List ℕ) := (0,cg_16_0w88) :: cg_16_0l89
def cg_16_0l87 : List (ℕ × List ℕ) := (0,cg_16_0w87) :: cg_16_0l88
def cg_16_0l86 : List (ℕ × List ℕ) := (0,cg_16_0w86) :: cg_16_0l87
def cg_16_0l85 : List (ℕ × List ℕ) := (0,cg_16_0w85) :: cg_16_0l86
def cg_16_0l84 : List (ℕ × List ℕ) := (0,cg_16_0w84) :: cg_16_0l85
def cg_16_0l83 : List (ℕ × List ℕ) := (0,cg_16_0w83) :: cg_16_0l84
def cg_16_0l82 : List (ℕ × List ℕ) := (0,cg_16_0w82) :: cg_16_0l83
def cg_16_0l81 : List (ℕ × List ℕ) := (0,cg_16_0w81) :: cg_16_0l82
def cg_16_0l80 : List (ℕ × List ℕ) := (0,cg_16_0w80) :: cg_16_0l81
def cg_16_0l79 : List (ℕ × List ℕ) := (0,cg_16_0w79) :: cg_16_0l80
def cg_16_0l78 : List (ℕ × List ℕ) := (0,cg_16_0w78) :: cg_16_0l79
def cg_16_0l77 : List (ℕ × List ℕ) := (1,cg_16_0w77) :: cg_16_0l78
def cg_16_0l76 : List (ℕ × List ℕ) := (0,cg_16_0w76) :: cg_16_0l77
def cg_16_0l75 : List (ℕ × List ℕ) := (0,cg_16_0w75) :: cg_16_0l76
def cg_16_0l74 : List (ℕ × List ℕ) := (0,cg_16_0w74) :: cg_16_0l75
def cg_16_0l73 : List (ℕ × List ℕ) := (0,cg_16_0w73) :: cg_16_0l74
def cg_16_0l72 : List (ℕ × List ℕ) := (0,cg_16_0w72) :: cg_16_0l73
def cg_16_0l71 : List (ℕ × List ℕ) := (0,cg_16_0w71) :: cg_16_0l72
def cg_16_0l70 : List (ℕ × List ℕ) := (0,cg_16_0w70) :: cg_16_0l71
def cg_16_0l69 : List (ℕ × List ℕ) := (0,cg_16_0w69) :: cg_16_0l70
def cg_16_0l68 : List (ℕ × List ℕ) := (0,cg_16_0w68) :: cg_16_0l69
def cg_16_0l67 : List (ℕ × List ℕ) := (1,cg_16_0w67) :: cg_16_0l68
def cg_16_0l66 : List (ℕ × List ℕ) := (0,cg_16_0w66) :: cg_16_0l67
def cg_16_0l65 : List (ℕ × List ℕ) := (0,cg_16_0w65) :: cg_16_0l66
def cg_16_0l64 : List (ℕ × List ℕ) := (0,cg_16_0w64) :: cg_16_0l65
def cg_16_0l63 : List (ℕ × List ℕ) := (1,cg_16_0w63) :: cg_16_0l64
def cg_16_0l62 : List (ℕ × List ℕ) := (0,cg_16_0w62) :: cg_16_0l63
def cg_16_0l61 : List (ℕ × List ℕ) := (0,cg_16_0w61) :: cg_16_0l62
def cg_16_0l60 : List (ℕ × List ℕ) := (0,cg_16_0w60) :: cg_16_0l61
def cg_16_0l59 : List (ℕ × List ℕ) := (1,cg_16_0w59) :: cg_16_0l60
def cg_16_0l58 : List (ℕ × List ℕ) := (0,cg_16_0w58) :: cg_16_0l59
def cg_16_0l57 : List (ℕ × List ℕ) := (0,cg_16_0w57) :: cg_16_0l58
def cg_16_0l56 : List (ℕ × List ℕ) := (0,cg_16_0w56) :: cg_16_0l57
def cg_16_0l55 : List (ℕ × List ℕ) := (0,cg_16_0w55) :: cg_16_0l56
def cg_16_0l54 : List (ℕ × List ℕ) := (0,cg_16_0w54) :: cg_16_0l55
def cg_16_0l53 : List (ℕ × List ℕ) := (1,cg_16_0w53) :: cg_16_0l54
def cg_16_0l52 : List (ℕ × List ℕ) := (0,cg_16_0w52) :: cg_16_0l53
def cg_16_0l51 : List (ℕ × List ℕ) := (0,cg_16_0w51) :: cg_16_0l52
def cg_16_0l50 : List (ℕ × List ℕ) := (0,cg_16_0w50) :: cg_16_0l51
def cg_16_0l49 : List (ℕ × List ℕ) := (0,cg_16_0w49) :: cg_16_0l50
def cg_16_0l48 : List (ℕ × List ℕ) := (0,cg_16_0w48) :: cg_16_0l49
def cg_16_0l47 : List (ℕ × List ℕ) := (0,cg_16_0w47) :: cg_16_0l48
def cg_16_0l46 : List (ℕ × List ℕ) := (0,cg_16_0w46) :: cg_16_0l47
def cg_16_0l45 : List (ℕ × List ℕ) := (0,cg_16_0w45) :: cg_16_0l46
def cg_16_0l44 : List (ℕ × List ℕ) := (0,cg_16_0w44) :: cg_16_0l45
def cg_16_0l43 : List (ℕ × List ℕ) := (0,cg_16_0w43) :: cg_16_0l44
def cg_16_0l42 : List (ℕ × List ℕ) := (0,cg_16_0w42) :: cg_16_0l43
def cg_16_0l41 : List (ℕ × List ℕ) := (0,cg_16_0w41) :: cg_16_0l42
def cg_16_0l40 : List (ℕ × List ℕ) := (0,cg_16_0w40) :: cg_16_0l41
def cg_16_0l39 : List (ℕ × List ℕ) := (1,cg_16_0w39) :: cg_16_0l40
def cg_16_0l38 : List (ℕ × List ℕ) := (0,cg_16_0w38) :: cg_16_0l39
def cg_16_0l37 : List (ℕ × List ℕ) := (0,cg_16_0w37) :: cg_16_0l38
def cg_16_0l36 : List (ℕ × List ℕ) := (0,cg_16_0w36) :: cg_16_0l37
def cg_16_0l35 : List (ℕ × List ℕ) := (0,cg_16_0w35) :: cg_16_0l36
def cg_16_0l34 : List (ℕ × List ℕ) := (0,cg_16_0w34) :: cg_16_0l35
def cg_16_0l33 : List (ℕ × List ℕ) := (1,cg_16_0w33) :: cg_16_0l34
def cg_16_0l32 : List (ℕ × List ℕ) := (0,cg_16_0w32) :: cg_16_0l33
def cg_16_0l31 : List (ℕ × List ℕ) := (0,cg_16_0w31) :: cg_16_0l32
def cg_16_0l30 : List (ℕ × List ℕ) := (0,cg_16_0w30) :: cg_16_0l31
def cg_16_0l29 : List (ℕ × List ℕ) := (0,cg_16_0w29) :: cg_16_0l30
def cg_16_0l28 : List (ℕ × List ℕ) := (0,cg_16_0w28) :: cg_16_0l29
def cg_16_0l27 : List (ℕ × List ℕ) := (0,cg_16_0w27) :: cg_16_0l28
def cg_16_0l26 : List (ℕ × List ℕ) := (0,cg_16_0w26) :: cg_16_0l27
def cg_16_0l25 : List (ℕ × List ℕ) := (0,cg_16_0w25) :: cg_16_0l26
def cg_16_0l24 : List (ℕ × List ℕ) := (0,cg_16_0w24) :: cg_16_0l25
def cg_16_0l23 : List (ℕ × List ℕ) := (0,cg_16_0w23) :: cg_16_0l24
def cg_16_0l22 : List (ℕ × List ℕ) := (0,cg_16_0w22) :: cg_16_0l23
def cg_16_0l21 : List (ℕ × List ℕ) := (1,cg_16_0w21) :: cg_16_0l22
def cg_16_0l20 : List (ℕ × List ℕ) := (0,cg_16_0w20) :: cg_16_0l21
def cg_16_0l19 : List (ℕ × List ℕ) := (0,cg_16_0w19) :: cg_16_0l20
def cg_16_0l18 : List (ℕ × List ℕ) := (0,cg_16_0w18) :: cg_16_0l19
def cg_16_0l17 : List (ℕ × List ℕ) := (1,cg_16_0w17) :: cg_16_0l18
def cg_16_0l16 : List (ℕ × List ℕ) := (0,cg_16_0w16) :: cg_16_0l17
def cg_16_0l15 : List (ℕ × List ℕ) := (0,cg_16_0w15) :: cg_16_0l16
def cg_16_0l14 : List (ℕ × List ℕ) := (0,cg_16_0w14) :: cg_16_0l15
def cg_16_0l13 : List (ℕ × List ℕ) := (1,cg_16_0w13) :: cg_16_0l14
def cg_16_0l12 : List (ℕ × List ℕ) := (0,cg_16_0w12) :: cg_16_0l13
def cg_16_0l11 : List (ℕ × List ℕ) := (0,cg_16_0w11) :: cg_16_0l12
def cg_16_0l10 : List (ℕ × List ℕ) := (0,cg_16_0w10) :: cg_16_0l11
def cg_16_0l9 : List (ℕ × List ℕ) := (0,cg_16_0w9) :: cg_16_0l10
def cg_16_0l8 : List (ℕ × List ℕ) := (0,cg_16_0w8) :: cg_16_0l9
def cg_16_0l7 : List (ℕ × List ℕ) := (0,cg_16_0w7) :: cg_16_0l8
def cg_16_0l6 : List (ℕ × List ℕ) := (0,cg_16_0w6) :: cg_16_0l7
def cg_16_0l5 : List (ℕ × List ℕ) := (0,cg_16_0w5) :: cg_16_0l6
def cg_16_0l4 : List (ℕ × List ℕ) := (0,cg_16_0w4) :: cg_16_0l5
def cg_16_0l3 : List (ℕ × List ℕ) := (0,cg_16_0w3) :: cg_16_0l4
def cg_16_0l2 : List (ℕ × List ℕ) := (0,cg_16_0w2) :: cg_16_0l3
def cg_16_0l1 : List (ℕ × List ℕ) := (0,cg_16_0w1) :: cg_16_0l2
def cg_16_0l0 : List (ℕ × List ℕ) := (0,cg_16_0w0) :: cg_16_0l1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0eq : kidsBinRoot true 1 ws_16 = cg_16_0l0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v0 : guarded_node 9 1 0 cg_16_0w0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v1 : guarded_node 9 1 0 cg_16_0w1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v2 : guarded_node 9 1 0 cg_16_0w2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v3 : guarded_node 9 1 0 cg_16_0w3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v4 : guarded_node 9 1 0 cg_16_0w4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v5 : guarded_node 9 1 0 cg_16_0w5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v6 : guarded_node 9 1 0 cg_16_0w6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v7 : guarded_node 9 1 0 cg_16_0w7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v8 : guarded_node 9 1 0 cg_16_0w8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v9 : guarded_node 9 1 0 cg_16_0w9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v10 : guarded_node 9 1 0 cg_16_0w10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v11 : guarded_node 9 1 0 cg_16_0w11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v12 : guarded_node 9 1 0 cg_16_0w12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v13 : guarded_node 9 1 1 cg_16_0w13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v14 : guarded_node 9 1 0 cg_16_0w14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v15 : guarded_node 9 1 0 cg_16_0w15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v16 : guarded_node 9 1 0 cg_16_0w16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v17 : guarded_node 9 1 1 cg_16_0w17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v18 : guarded_node 9 1 0 cg_16_0w18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v19 : guarded_node 9 1 0 cg_16_0w19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v20 : guarded_node 9 1 0 cg_16_0w20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v21 : guarded_node 9 1 1 cg_16_0w21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v22 : guarded_node 9 1 0 cg_16_0w22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v23 : guarded_node 9 1 0 cg_16_0w23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v24 : guarded_node 9 1 0 cg_16_0w24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v25 : guarded_node 9 1 0 cg_16_0w25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v26 : guarded_node 9 1 0 cg_16_0w26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v27 : guarded_node 9 1 0 cg_16_0w27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v28 : guarded_node 9 1 0 cg_16_0w28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v29 : guarded_node 9 1 0 cg_16_0w29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v30 : guarded_node 9 1 0 cg_16_0w30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v31 : guarded_node 9 1 0 cg_16_0w31 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v32 : guarded_node 9 1 0 cg_16_0w32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v33 : guarded_node 9 1 1 cg_16_0w33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v34 : guarded_node 9 1 0 cg_16_0w34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v35 : guarded_node 9 1 0 cg_16_0w35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v36 : guarded_node 9 1 0 cg_16_0w36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v37 : guarded_node 9 1 0 cg_16_0w37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v38 : guarded_node 9 1 0 cg_16_0w38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v39 : guarded_node 9 1 1 cg_16_0w39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v40 : guarded_node 9 1 0 cg_16_0w40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v41 : guarded_node 9 1 0 cg_16_0w41 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v42 : guarded_node 9 1 0 cg_16_0w42 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v43 : guarded_node 9 1 0 cg_16_0w43 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v44 : guarded_node 9 1 0 cg_16_0w44 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v45 : guarded_node 9 1 0 cg_16_0w45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v46 : guarded_node 9 1 0 cg_16_0w46 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v47 : guarded_node 9 1 0 cg_16_0w47 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v48 : guarded_node 9 1 0 cg_16_0w48 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v49 : guarded_node 9 1 0 cg_16_0w49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v50 : guarded_node 9 1 0 cg_16_0w50 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v51 : guarded_node 9 1 0 cg_16_0w51 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v52 : guarded_node 9 1 0 cg_16_0w52 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v53 : guarded_node 9 1 1 cg_16_0w53 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v54 : guarded_node 9 1 0 cg_16_0w54 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v55 : guarded_node 9 1 0 cg_16_0w55 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v56 : guarded_node 9 1 0 cg_16_0w56 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v57 : guarded_node 9 1 0 cg_16_0w57 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v58 : guarded_node 9 1 0 cg_16_0w58 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v59 : guarded_node 9 1 1 cg_16_0w59 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v60 : guarded_node 9 1 0 cg_16_0w60 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v61 : guarded_node 9 1 0 cg_16_0w61 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v62 : guarded_node 9 1 0 cg_16_0w62 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v63 : guarded_node 9 1 1 cg_16_0w63 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v64 : guarded_node 9 1 0 cg_16_0w64 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v65 : guarded_node 9 1 0 cg_16_0w65 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v66 : guarded_node 9 1 0 cg_16_0w66 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v67 : guarded_node 9 1 1 cg_16_0w67 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v68 : guarded_node 9 1 0 cg_16_0w68 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v69 : guarded_node 9 1 0 cg_16_0w69 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v70 : guarded_node 9 1 0 cg_16_0w70 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v71 : guarded_node 9 1 0 cg_16_0w71 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v72 : guarded_node 9 1 0 cg_16_0w72 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v73 : guarded_node 9 1 0 cg_16_0w73 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v74 : guarded_node 9 1 0 cg_16_0w74 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v75 : guarded_node 9 1 0 cg_16_0w75 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v76 : guarded_node 9 1 0 cg_16_0w76 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v77 : guarded_node 9 1 1 cg_16_0w77 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v78 : guarded_node 9 1 0 cg_16_0w78 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v79 : guarded_node 9 1 0 cg_16_0w79 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v80 : guarded_node 9 1 0 cg_16_0w80 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v81 : guarded_node 9 1 0 cg_16_0w81 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v82 : guarded_node 9 1 0 cg_16_0w82 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v83 : guarded_node 9 1 0 cg_16_0w83 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v84 : guarded_node 9 1 0 cg_16_0w84 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v85 : guarded_node 9 1 0 cg_16_0w85 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v86 : guarded_node 9 1 0 cg_16_0w86 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v87 : guarded_node 9 1 0 cg_16_0w87 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v88 : guarded_node 9 1 0 cg_16_0w88 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v89 : guarded_node 9 1 0 cg_16_0w89 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v90 : guarded_node 9 1 0 cg_16_0w90 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0v91 : guarded_node 9 1 0 cg_16_0w91 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p92 : anyK (guarded_node 9 1) cg_16_0l92 = false := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p91 : anyK (guarded_node 9 1) cg_16_0l91 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w91 cg_16_0l92 cg_16_0v91 cg_16_0p92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p90 : anyK (guarded_node 9 1) cg_16_0l90 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w90 cg_16_0l91 cg_16_0v90 cg_16_0p91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p89 : anyK (guarded_node 9 1) cg_16_0l89 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w89 cg_16_0l90 cg_16_0v89 cg_16_0p90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p88 : anyK (guarded_node 9 1) cg_16_0l88 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w88 cg_16_0l89 cg_16_0v88 cg_16_0p89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p87 : anyK (guarded_node 9 1) cg_16_0l87 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w87 cg_16_0l88 cg_16_0v87 cg_16_0p88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p86 : anyK (guarded_node 9 1) cg_16_0l86 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w86 cg_16_0l87 cg_16_0v86 cg_16_0p87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p85 : anyK (guarded_node 9 1) cg_16_0l85 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w85 cg_16_0l86 cg_16_0v85 cg_16_0p86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p84 : anyK (guarded_node 9 1) cg_16_0l84 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w84 cg_16_0l85 cg_16_0v84 cg_16_0p85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p83 : anyK (guarded_node 9 1) cg_16_0l83 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w83 cg_16_0l84 cg_16_0v83 cg_16_0p84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p82 : anyK (guarded_node 9 1) cg_16_0l82 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w82 cg_16_0l83 cg_16_0v82 cg_16_0p83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p81 : anyK (guarded_node 9 1) cg_16_0l81 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w81 cg_16_0l82 cg_16_0v81 cg_16_0p82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p80 : anyK (guarded_node 9 1) cg_16_0l80 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w80 cg_16_0l81 cg_16_0v80 cg_16_0p81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p79 : anyK (guarded_node 9 1) cg_16_0l79 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w79 cg_16_0l80 cg_16_0v79 cg_16_0p80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p78 : anyK (guarded_node 9 1) cg_16_0l78 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w78 cg_16_0l79 cg_16_0v78 cg_16_0p79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p77 : anyK (guarded_node 9 1) cg_16_0l77 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w77 cg_16_0l78 cg_16_0v77 cg_16_0p78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p76 : anyK (guarded_node 9 1) cg_16_0l76 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w76 cg_16_0l77 cg_16_0v76 cg_16_0p77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p75 : anyK (guarded_node 9 1) cg_16_0l75 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w75 cg_16_0l76 cg_16_0v75 cg_16_0p76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p74 : anyK (guarded_node 9 1) cg_16_0l74 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w74 cg_16_0l75 cg_16_0v74 cg_16_0p75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p73 : anyK (guarded_node 9 1) cg_16_0l73 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w73 cg_16_0l74 cg_16_0v73 cg_16_0p74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p72 : anyK (guarded_node 9 1) cg_16_0l72 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w72 cg_16_0l73 cg_16_0v72 cg_16_0p73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p71 : anyK (guarded_node 9 1) cg_16_0l71 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w71 cg_16_0l72 cg_16_0v71 cg_16_0p72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p70 : anyK (guarded_node 9 1) cg_16_0l70 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w70 cg_16_0l71 cg_16_0v70 cg_16_0p71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p69 : anyK (guarded_node 9 1) cg_16_0l69 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w69 cg_16_0l70 cg_16_0v69 cg_16_0p70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p68 : anyK (guarded_node 9 1) cg_16_0l68 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w68 cg_16_0l69 cg_16_0v68 cg_16_0p69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p67 : anyK (guarded_node 9 1) cg_16_0l67 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w67 cg_16_0l68 cg_16_0v67 cg_16_0p68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p66 : anyK (guarded_node 9 1) cg_16_0l66 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w66 cg_16_0l67 cg_16_0v66 cg_16_0p67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p65 : anyK (guarded_node 9 1) cg_16_0l65 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w65 cg_16_0l66 cg_16_0v65 cg_16_0p66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p64 : anyK (guarded_node 9 1) cg_16_0l64 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w64 cg_16_0l65 cg_16_0v64 cg_16_0p65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p63 : anyK (guarded_node 9 1) cg_16_0l63 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w63 cg_16_0l64 cg_16_0v63 cg_16_0p64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p62 : anyK (guarded_node 9 1) cg_16_0l62 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w62 cg_16_0l63 cg_16_0v62 cg_16_0p63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p61 : anyK (guarded_node 9 1) cg_16_0l61 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w61 cg_16_0l62 cg_16_0v61 cg_16_0p62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p60 : anyK (guarded_node 9 1) cg_16_0l60 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w60 cg_16_0l61 cg_16_0v60 cg_16_0p61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p59 : anyK (guarded_node 9 1) cg_16_0l59 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w59 cg_16_0l60 cg_16_0v59 cg_16_0p60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p58 : anyK (guarded_node 9 1) cg_16_0l58 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w58 cg_16_0l59 cg_16_0v58 cg_16_0p59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p57 : anyK (guarded_node 9 1) cg_16_0l57 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w57 cg_16_0l58 cg_16_0v57 cg_16_0p58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p56 : anyK (guarded_node 9 1) cg_16_0l56 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w56 cg_16_0l57 cg_16_0v56 cg_16_0p57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p55 : anyK (guarded_node 9 1) cg_16_0l55 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w55 cg_16_0l56 cg_16_0v55 cg_16_0p56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p54 : anyK (guarded_node 9 1) cg_16_0l54 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w54 cg_16_0l55 cg_16_0v54 cg_16_0p55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p53 : anyK (guarded_node 9 1) cg_16_0l53 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w53 cg_16_0l54 cg_16_0v53 cg_16_0p54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p52 : anyK (guarded_node 9 1) cg_16_0l52 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w52 cg_16_0l53 cg_16_0v52 cg_16_0p53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p51 : anyK (guarded_node 9 1) cg_16_0l51 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w51 cg_16_0l52 cg_16_0v51 cg_16_0p52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p50 : anyK (guarded_node 9 1) cg_16_0l50 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w50 cg_16_0l51 cg_16_0v50 cg_16_0p51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p49 : anyK (guarded_node 9 1) cg_16_0l49 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w49 cg_16_0l50 cg_16_0v49 cg_16_0p50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p48 : anyK (guarded_node 9 1) cg_16_0l48 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w48 cg_16_0l49 cg_16_0v48 cg_16_0p49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p47 : anyK (guarded_node 9 1) cg_16_0l47 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w47 cg_16_0l48 cg_16_0v47 cg_16_0p48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p46 : anyK (guarded_node 9 1) cg_16_0l46 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w46 cg_16_0l47 cg_16_0v46 cg_16_0p47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p45 : anyK (guarded_node 9 1) cg_16_0l45 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w45 cg_16_0l46 cg_16_0v45 cg_16_0p46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p44 : anyK (guarded_node 9 1) cg_16_0l44 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w44 cg_16_0l45 cg_16_0v44 cg_16_0p45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p43 : anyK (guarded_node 9 1) cg_16_0l43 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w43 cg_16_0l44 cg_16_0v43 cg_16_0p44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p42 : anyK (guarded_node 9 1) cg_16_0l42 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w42 cg_16_0l43 cg_16_0v42 cg_16_0p43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p41 : anyK (guarded_node 9 1) cg_16_0l41 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w41 cg_16_0l42 cg_16_0v41 cg_16_0p42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p40 : anyK (guarded_node 9 1) cg_16_0l40 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w40 cg_16_0l41 cg_16_0v40 cg_16_0p41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p39 : anyK (guarded_node 9 1) cg_16_0l39 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w39 cg_16_0l40 cg_16_0v39 cg_16_0p40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p38 : anyK (guarded_node 9 1) cg_16_0l38 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w38 cg_16_0l39 cg_16_0v38 cg_16_0p39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p37 : anyK (guarded_node 9 1) cg_16_0l37 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w37 cg_16_0l38 cg_16_0v37 cg_16_0p38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p36 : anyK (guarded_node 9 1) cg_16_0l36 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w36 cg_16_0l37 cg_16_0v36 cg_16_0p37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p35 : anyK (guarded_node 9 1) cg_16_0l35 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w35 cg_16_0l36 cg_16_0v35 cg_16_0p36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p34 : anyK (guarded_node 9 1) cg_16_0l34 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w34 cg_16_0l35 cg_16_0v34 cg_16_0p35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p33 : anyK (guarded_node 9 1) cg_16_0l33 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w33 cg_16_0l34 cg_16_0v33 cg_16_0p34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p32 : anyK (guarded_node 9 1) cg_16_0l32 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w32 cg_16_0l33 cg_16_0v32 cg_16_0p33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p31 : anyK (guarded_node 9 1) cg_16_0l31 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w31 cg_16_0l32 cg_16_0v31 cg_16_0p32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p30 : anyK (guarded_node 9 1) cg_16_0l30 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w30 cg_16_0l31 cg_16_0v30 cg_16_0p31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p29 : anyK (guarded_node 9 1) cg_16_0l29 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w29 cg_16_0l30 cg_16_0v29 cg_16_0p30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p28 : anyK (guarded_node 9 1) cg_16_0l28 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w28 cg_16_0l29 cg_16_0v28 cg_16_0p29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p27 : anyK (guarded_node 9 1) cg_16_0l27 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w27 cg_16_0l28 cg_16_0v27 cg_16_0p28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p26 : anyK (guarded_node 9 1) cg_16_0l26 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w26 cg_16_0l27 cg_16_0v26 cg_16_0p27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p25 : anyK (guarded_node 9 1) cg_16_0l25 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w25 cg_16_0l26 cg_16_0v25 cg_16_0p26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p24 : anyK (guarded_node 9 1) cg_16_0l24 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w24 cg_16_0l25 cg_16_0v24 cg_16_0p25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p23 : anyK (guarded_node 9 1) cg_16_0l23 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w23 cg_16_0l24 cg_16_0v23 cg_16_0p24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p22 : anyK (guarded_node 9 1) cg_16_0l22 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w22 cg_16_0l23 cg_16_0v22 cg_16_0p23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p21 : anyK (guarded_node 9 1) cg_16_0l21 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w21 cg_16_0l22 cg_16_0v21 cg_16_0p22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p20 : anyK (guarded_node 9 1) cg_16_0l20 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w20 cg_16_0l21 cg_16_0v20 cg_16_0p21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p19 : anyK (guarded_node 9 1) cg_16_0l19 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w19 cg_16_0l20 cg_16_0v19 cg_16_0p20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p18 : anyK (guarded_node 9 1) cg_16_0l18 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w18 cg_16_0l19 cg_16_0v18 cg_16_0p19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p17 : anyK (guarded_node 9 1) cg_16_0l17 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w17 cg_16_0l18 cg_16_0v17 cg_16_0p18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p16 : anyK (guarded_node 9 1) cg_16_0l16 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w16 cg_16_0l17 cg_16_0v16 cg_16_0p17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p15 : anyK (guarded_node 9 1) cg_16_0l15 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w15 cg_16_0l16 cg_16_0v15 cg_16_0p16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p14 : anyK (guarded_node 9 1) cg_16_0l14 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w14 cg_16_0l15 cg_16_0v14 cg_16_0p15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p13 : anyK (guarded_node 9 1) cg_16_0l13 = false := cons_false_guard (guarded_node 9 1) 1 cg_16_0w13 cg_16_0l14 cg_16_0v13 cg_16_0p14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p12 : anyK (guarded_node 9 1) cg_16_0l12 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w12 cg_16_0l13 cg_16_0v12 cg_16_0p13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p11 : anyK (guarded_node 9 1) cg_16_0l11 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w11 cg_16_0l12 cg_16_0v11 cg_16_0p12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p10 : anyK (guarded_node 9 1) cg_16_0l10 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w10 cg_16_0l11 cg_16_0v10 cg_16_0p11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p9 : anyK (guarded_node 9 1) cg_16_0l9 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w9 cg_16_0l10 cg_16_0v9 cg_16_0p10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p8 : anyK (guarded_node 9 1) cg_16_0l8 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w8 cg_16_0l9 cg_16_0v8 cg_16_0p9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p7 : anyK (guarded_node 9 1) cg_16_0l7 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w7 cg_16_0l8 cg_16_0v7 cg_16_0p8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p6 : anyK (guarded_node 9 1) cg_16_0l6 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w6 cg_16_0l7 cg_16_0v6 cg_16_0p7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p5 : anyK (guarded_node 9 1) cg_16_0l5 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w5 cg_16_0l6 cg_16_0v5 cg_16_0p6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p4 : anyK (guarded_node 9 1) cg_16_0l4 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w4 cg_16_0l5 cg_16_0v4 cg_16_0p5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p3 : anyK (guarded_node 9 1) cg_16_0l3 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w3 cg_16_0l4 cg_16_0v3 cg_16_0p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p2 : anyK (guarded_node 9 1) cg_16_0l2 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w2 cg_16_0l3 cg_16_0v2 cg_16_0p3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p1 : anyK (guarded_node 9 1) cg_16_0l1 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w1 cg_16_0l2 cg_16_0v1 cg_16_0p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0p0 : anyK (guarded_node 9 1) cg_16_0l0 = false := cons_false_guard (guarded_node 9 1) 0 cg_16_0w0 cg_16_0l1 cg_16_0v0 cg_16_0p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_0_false : anyK (guarded_node 9 1) (kidsBinRoot true 1 ws_16) = false := replace_false_guard (guarded_node 9 1) cg_16_0eq cg_16_0p0
def cg_16_1w0 : List ℕ := [((((((((((((0xffe <<< 48) + 0x1ffc3ff87ff0) <<< 48) + 0xffe1ffc3ff87) <<< 48) + 0xff0ffe1ffc3f) <<< 48) + 0xffffffffffff) <<< 48) + 0xffffffffffff) <<< 48) + 0xffffffff8000), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_1w1 : List ℕ := [((((((((((((0xff1 <<< 48) + 0xffe3ffc7ff8f) <<< 48) + 0xff1ffe3ffc7f) <<< 48) + 0xf8fff1ffe3ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000007fff), rw1, rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_1w2 : List ℕ := [((((((((((((0xfcf <<< 48) + 0xff9fff3ffe7f) <<< 48) + 0xfcfff9fff3ff) <<< 48) + 0xe7ffcfff9fff) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffffffff), rw2, rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_16_1w3 : List ℕ := [((((((((((((0xc3f <<< 48) + 0xf87ff0ffe1ff) <<< 48) + 0xc3ff87ff0ffe) <<< 48) + 0x1ffc3ff87fff) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffffffff), rw3, rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_16_1w4 : List ℕ := [((((((((((((0x3ff <<< 48) + 0xe7ffcfff9fff) <<< 48) + 0x3ffe7ffcfff9) <<< 48) + 0xfff3ffe7ffc0) <<< 48) + 0x1ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xffffffffffff), rw4, rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_16_1w5 : List ℕ := [((((((((((((0xfbf <<< 48) + 0xff7ffefffdff) <<< 48) + 0xfbfff7ffefff) <<< 48) + 0xdfffbfff7fff) <<< 48) + 0xffffff0001ff) <<< 48) + 0xfffffffff000) <<< 48) + 0x1fffc0000000), rw5, rw0, rw1, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_16_1w6 : List ℕ := [((((((((((((0xf7d <<< 48) + 0xdefbbdf77bee) <<< 48) + 0xf7ddefbbdf77) <<< 48) + 0xbeef7ddefbbf) <<< 48) + 0xff8000ffffff) <<< 48) + 0xfffff8000fff) <<< 48) + 0xffffffffffff), rw6, rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_16_1w7 : List ℕ := [((((((((((((0xaff <<< 48) + 0xb5ff6bfed7fd) <<< 48) + 0xaffb5ff6bfed) <<< 48) + 0x7fdaffb5ff7f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0007ffffff) <<< 48) + 0xe0003fffffff), rw7, rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_16_1w8 : List ℕ := [((((((((((((0xfeb <<< 48) + 0x7fd6ffadff5b) <<< 48) + 0xfeb7fd6ffadf) <<< 48) + 0xf5bfeb7fd6c0) <<< 48) + 0x7ffffffe00) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffffffff), rw8, rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_16_1l9 : List (ℕ × List ℕ) := []
def cg_16_1l8 : List (ℕ × List ℕ) := (0,cg_16_1w8) :: cg_16_1l9
def cg_16_1l7 : List (ℕ × List ℕ) := (0,cg_16_1w7) :: cg_16_1l8
def cg_16_1l6 : List (ℕ × List ℕ) := (0,cg_16_1w6) :: cg_16_1l7
def cg_16_1l5 : List (ℕ × List ℕ) := (0,cg_16_1w5) :: cg_16_1l6
def cg_16_1l4 : List (ℕ × List ℕ) := (0,cg_16_1w4) :: cg_16_1l5
def cg_16_1l3 : List (ℕ × List ℕ) := (0,cg_16_1w3) :: cg_16_1l4
def cg_16_1l2 : List (ℕ × List ℕ) := (0,cg_16_1w2) :: cg_16_1l3
def cg_16_1l1 : List (ℕ × List ℕ) := (0,cg_16_1w1) :: cg_16_1l2
def cg_16_1l0 : List (ℕ × List ℕ) := (0,cg_16_1w0) :: cg_16_1l1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1eq : kidsUnRoot false 1 ws_16 = cg_16_1l0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v0 : guarded_node 9 0 0 cg_16_1w0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v1 : guarded_node 9 0 0 cg_16_1w1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v2 : guarded_node 9 0 0 cg_16_1w2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v3 : guarded_node 9 0 0 cg_16_1w3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v4 : guarded_node 9 0 0 cg_16_1w4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v5 : guarded_node 9 0 0 cg_16_1w5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v6 : guarded_node 9 0 0 cg_16_1w6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v7 : guarded_node 9 0 0 cg_16_1w7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1v8 : guarded_node 9 0 0 cg_16_1w8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p9 : anyK (guarded_node 9 0) cg_16_1l9 = false := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p8 : anyK (guarded_node 9 0) cg_16_1l8 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w8 cg_16_1l9 cg_16_1v8 cg_16_1p9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p7 : anyK (guarded_node 9 0) cg_16_1l7 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w7 cg_16_1l8 cg_16_1v7 cg_16_1p8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p6 : anyK (guarded_node 9 0) cg_16_1l6 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w6 cg_16_1l7 cg_16_1v6 cg_16_1p7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p5 : anyK (guarded_node 9 0) cg_16_1l5 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w5 cg_16_1l6 cg_16_1v5 cg_16_1p6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p4 : anyK (guarded_node 9 0) cg_16_1l4 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w4 cg_16_1l5 cg_16_1v4 cg_16_1p5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p3 : anyK (guarded_node 9 0) cg_16_1l3 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w3 cg_16_1l4 cg_16_1v3 cg_16_1p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p2 : anyK (guarded_node 9 0) cg_16_1l2 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w2 cg_16_1l3 cg_16_1v2 cg_16_1p3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p1 : anyK (guarded_node 9 0) cg_16_1l1 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w1 cg_16_1l2 cg_16_1v1 cg_16_1p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1p0 : anyK (guarded_node 9 0) cg_16_1l0 = false := cons_false_guard (guarded_node 9 0) 0 cg_16_1w0 cg_16_1l1 cg_16_1v0 cg_16_1p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_16_1_false : anyK (guarded_node 9 0) (kidsUnRoot false 1 ws_16) = false := replace_false_guard (guarded_node 9 0) cg_16_1eq cg_16_1p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_16 : guarded_root 9 1 1 ws_16 = false := guardedRoot_split_pos 9 0 1 ws_16 (by decide) cg_16_0_false cg_16_1_false

def cg_96_0w0 : List ℕ := [((((((((((((0xf <<< 48) + 0xe01fc03f807f) <<< 48) + 0xfe01fc03f8) <<< 48) + 0x7f00fe01fc0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffffffff), rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def cg_96_0w1 : List ℕ := [((((((((((((0x31 <<< 48) + 0xe063c0c7818f) <<< 48) + 0x31e063c0c78) <<< 48) + 0x18f031e063c0) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000007fff), rw2, rw1, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def cg_96_0w2 : List ℕ := [((((((((((((0xc01 <<< 48) + 0xf803f007e00f) <<< 48) + 0xc01f803f007e) <<< 48) + 0xfc01f803ff) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x7fff), rw4, rw1, rw2, rw3, rw5, rw6, rw7, rw8, rw9]
def cg_96_0w3 : List ℕ := [0x7fff, rw5, rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def cg_96_0w4 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw6, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w5 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w6 : List ℕ := [((((((((((((0x83 <<< 48) + 0xe107c20f841f) <<< 48) + 0x83e107c20f8) <<< 48) + 0x41f083e107c0) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x7fff), rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w7 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw7, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def cg_96_0w8 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def cg_96_0w9 : List ℕ := [((((((((((((0x501 <<< 48) + 0xea03d407a80f) <<< 48) + 0x501ea03d407a) <<< 48) + 0x80f501ea03c0) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0007fff), rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def cg_96_0w10 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw8, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w11 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w12 : List ℕ := [((((((((((((0x15 <<< 48) + 0xe02bc05780af) <<< 48) + 0x15e02bc0578) <<< 48) + 0xaf015e02bff) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x7fff), rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w13 : List ℕ := [((((((((((((0x1 <<< 48) + 0x200040008) <<< 48) + 0x1000200040) <<< 48) + 0x8001000200) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w14 : List ℕ := [((((((((((((0xa29 <<< 48) + 0xf453e8a7d14f) <<< 48) + 0xa29f453e8a7d) <<< 48) + 0x14fa29f453c0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x7fff), rw9, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w15 : List ℕ := [((((((((((((0xa29 <<< 48) + 0xf453e8a7d14f) <<< 48) + 0xa29f453e8a7d) <<< 48) + 0x14fa29f453c0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x7fff), rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w16 : List ℕ := [((((((((((((0xa29 <<< 48) + 0xf453e8a7d14f) <<< 48) + 0xa29f453e8a7d) <<< 48) + 0x14fa29f453c0) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x7fff), rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w17 : List ℕ := [((((((((((((0x3e <<< 48) + 0x7c00f801f0) <<< 48) + 0x3e007c00f80) <<< 48) + 0x1f003e007c00) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xffffffff8000), rw2, rw0, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def cg_96_0w18 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw6, rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w19 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w20 : List ℕ := [((((((((((((0x8e <<< 48) + 0x211c42388471) <<< 48) + 0x8e211c42388) <<< 48) + 0x47108e211c40) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x1fffffff8000), rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w21 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw8, rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w22 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w23 : List ℕ := [((((((((((((0x1e <<< 48) + 0x803d007a00f4) <<< 48) + 0x1e803d007a0) <<< 48) + 0xf401e803d3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x1fffffff8000), rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w24 : List ℕ := [((((((((((((0x8 <<< 48) + 0x1000200040) <<< 48) + 0x8001000200) <<< 48) + 0x40008001000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw1, rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w25 : List ℕ := [((((((((((((0xa2f <<< 48) + 0x145e28bc5178) <<< 48) + 0xa2f145e28bc5) <<< 48) + 0x178a2f145e00) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw9, rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w26 : List ℕ := [((((((((((((0xa2f <<< 48) + 0x145e28bc5178) <<< 48) + 0xa2f145e28bc5) <<< 48) + 0x178a2f145e00) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw1, rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w27 : List ℕ := [((((((((((((0xa2f <<< 48) + 0x145e28bc5178) <<< 48) + 0xa2f145e28bc5) <<< 48) + 0x178a2f145e00) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x1fffffff8000), rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w28 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw8, rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w29 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw2, rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w30 : List ℕ := [((((((((((((0x34 <<< 48) + 0x806900d201a4) <<< 48) + 0x34806900d20) <<< 48) + 0x1a403480693f) <<< 48) + 0xff80000001ff) <<< 48) + 0xffffffffffff) <<< 48) + 0xe00000000000), rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w31 : List ℕ := [((((((((((((0x20 <<< 48) + 0x4000800100) <<< 48) + 0x20004000800) <<< 48) + 0x100020004000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw2, rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w32 : List ℕ := [((((((((((((0xa39 <<< 48) + 0x147228e451c8) <<< 48) + 0xa39147228e45) <<< 48) + 0x1c8a39147200) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw9, rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w33 : List ℕ := [((((((((((((0xa39 <<< 48) + 0x147228e451c8) <<< 48) + 0xa39147228e45) <<< 48) + 0x1c8a39147200) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw2, rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w34 : List ℕ := [((((((((((((0xa39 <<< 48) + 0x147228e451c8) <<< 48) + 0xa39147228e45) <<< 48) + 0x1c8a39147200) <<< 48) + 0x0) <<< 48) + 0x3ffffffffff) <<< 48) + 0xe00000000000), rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w35 : List ℕ := [((((((((((((0xfc0 <<< 48) + 0x1f803f007e00) <<< 48) + 0xfc01f803f007) <<< 48) + 0xe00fc01f803f) <<< 48) + 0xffffffffffff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw4, rw0, rw1, rw2, rw5, rw6, rw7, rw8, rw9]
def cg_96_0w36 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def cg_96_0w37 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw3, rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def cg_96_0w38 : List ℕ := [((((((((((((0x3c0 <<< 48) + 0x7800f001e00) <<< 48) + 0x3c007800f001) <<< 48) + 0xe003c0078000) <<< 48) + 0xffffff) <<< 48) + 0xfc0000000fff) <<< 48) + 0xe0003fffffff), rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def cg_96_0w39 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw6, rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w40 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw3, rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w41 : List ℕ := [((((((((((((0x3c2 <<< 48) + 0x27844f089e11) <<< 48) + 0x3c227844f089) <<< 48) + 0xe113c2278440) <<< 48) + 0x7fff0001ff) <<< 48) + 0xfc0007fff000) <<< 48) + 0x0), rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def cg_96_0w42 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def cg_96_0w43 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw3, rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def cg_96_0w44 : List ℕ := [((((((((((((0x7c0 <<< 48) + 0x4f809f013e02) <<< 48) + 0x7c04f809f013) <<< 48) + 0xe027c04f8080) <<< 48) + 0x1ff) <<< 48) + 0xfffff8000000) <<< 48) + 0x1fffc0000000), rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def cg_96_0w45 : List ℕ := [((((0x1ff <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw8, rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def cg_96_0w46 : List ℕ := [((((((((((((0x200 <<< 48) + 0x40008001000) <<< 48) + 0x200040008001) <<< 48) + 0x200040000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw3, rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w47 : List ℕ := [((((((((((((0xbe9 <<< 48) + 0x17d22fa45f48) <<< 48) + 0xbe917d22fa45) <<< 48) + 0xf48be917d200) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw9, rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w48 : List ℕ := [((((((((((((0xbe9 <<< 48) + 0x17d22fa45f48) <<< 48) + 0xbe917d22fa45) <<< 48) + 0xf48be917d200) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw3, rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w49 : List ℕ := [((((((((((((0xbe9 <<< 48) + 0x17d22fa45f48) <<< 48) + 0xbe917d22fa45) <<< 48) + 0xf48be917d200) <<< 48) + 0x1ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def cg_96_0w50 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def cg_96_0w51 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw4, rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def cg_96_0w52 : List ℕ := [((((((((((((0xd00 <<< 48) + 0x5a00b4016802) <<< 48) + 0xd005a00b4016) <<< 48) + 0x802d005a00bf) <<< 48) + 0xfffffffffe00) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def cg_96_0w53 : List ℕ := [((((((((((((0x800 <<< 48) + 0x100020004000) <<< 48) + 0x800100020004) <<< 48) + 0x800100000) <<< 48) + 0x0) <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_96_0w54 : List ℕ := [((((((((((((0xe29 <<< 48) + 0x1c5238a47148) <<< 48) + 0xe291c5238a47) <<< 48) + 0x148e291c523f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x0), rw9, rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_96_0w55 : List ℕ := [((((((((((((0xe29 <<< 48) + 0x1c5238a47148) <<< 48) + 0xe291c5238a47) <<< 48) + 0x148e291c523f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x0), rw4, rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_96_0w56 : List ℕ := [((((((((((((0xe29 <<< 48) + 0x1c5238a47148) <<< 48) + 0xe291c5238a47) <<< 48) + 0x148e291c523f) <<< 48) + 0xfffffffffe00) <<< 48) + 0x0) <<< 48) + 0x0), rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def cg_96_0w57 : List ℕ := [((((((((((((0xc2 <<< 48) + 0x218443088611) <<< 48) + 0xc2218443088) <<< 48) + 0x6110c2218440) <<< 48) + 0x7ffffffe00) <<< 48) + 0x7ffffff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw3, rw4, rw7, rw8, rw9]
def cg_96_0w58 : List ℕ := [((((((((((((0x540 <<< 48) + 0x4a8095012a02) <<< 48) + 0x5404a8095012) <<< 48) + 0xa025404a8080) <<< 48) + 0xfffe00) <<< 48) + 0x3fff8000fff) <<< 48) + 0xffffffffffff), rw5, rw0, rw1, rw2, rw3, rw4, rw6, rw8, rw9]
def cg_96_0w59 : List ℕ := [((((((((((((0xa69 <<< 48) + 0x14d229a45348) <<< 48) + 0xa6914d229a45) <<< 48) + 0x348a6914d200) <<< 48) + 0xfffe00) <<< 48) + 0xfff) <<< 48) + 0xe0003fffffff), rw5, rw0, rw1, rw2, rw3, rw4, rw6, rw7, rw8]
def cg_96_0w60 : List ℕ := [((((((((((((0xaab <<< 48) + 0x35566aacd559) <<< 48) + 0xaab35566aacd) <<< 48) + 0x559aab355640) <<< 48) + 0x7fff000000) <<< 48) + 0x7fff000) <<< 48) + 0x0), rw6, rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
def cg_96_0w61 : List ℕ := [((((((((((((0xf29 <<< 48) + 0x5e52bca5794a) <<< 48) + 0xf295e52bca57) <<< 48) + 0x94af295e5280) <<< 48) + 0x0) <<< 48) + 0x3fff8000000) <<< 48) + 0x1fffc0000000), rw7, rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
def cg_96_0w62 : List ℕ := [((((((((((((0xa3d <<< 48) + 0x947b28f651ec) <<< 48) + 0xa3d947b28f65) <<< 48) + 0x1eca3d947b3f) <<< 48) + 0xff80000001ff) <<< 48) + 0xfc0000000000) <<< 48) + 0x0), rw8, rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
def cg_96_0l63 : List (ℕ × List ℕ) := []
def cg_96_0l62 : List (ℕ × List ℕ) := (0,cg_96_0w62) :: cg_96_0l63
def cg_96_0l61 : List (ℕ × List ℕ) := (0,cg_96_0w61) :: cg_96_0l62
def cg_96_0l60 : List (ℕ × List ℕ) := (0,cg_96_0w60) :: cg_96_0l61
def cg_96_0l59 : List (ℕ × List ℕ) := (0,cg_96_0w59) :: cg_96_0l60
def cg_96_0l58 : List (ℕ × List ℕ) := (0,cg_96_0w58) :: cg_96_0l59
def cg_96_0l57 : List (ℕ × List ℕ) := (0,cg_96_0w57) :: cg_96_0l58
def cg_96_0l56 : List (ℕ × List ℕ) := (1,cg_96_0w56) :: cg_96_0l57
def cg_96_0l55 : List (ℕ × List ℕ) := (0,cg_96_0w55) :: cg_96_0l56
def cg_96_0l54 : List (ℕ × List ℕ) := (0,cg_96_0w54) :: cg_96_0l55
def cg_96_0l53 : List (ℕ × List ℕ) := (0,cg_96_0w53) :: cg_96_0l54
def cg_96_0l52 : List (ℕ × List ℕ) := (1,cg_96_0w52) :: cg_96_0l53
def cg_96_0l51 : List (ℕ × List ℕ) := (0,cg_96_0w51) :: cg_96_0l52
def cg_96_0l50 : List (ℕ × List ℕ) := (0,cg_96_0w50) :: cg_96_0l51
def cg_96_0l49 : List (ℕ × List ℕ) := (1,cg_96_0w49) :: cg_96_0l50
def cg_96_0l48 : List (ℕ × List ℕ) := (0,cg_96_0w48) :: cg_96_0l49
def cg_96_0l47 : List (ℕ × List ℕ) := (0,cg_96_0w47) :: cg_96_0l48
def cg_96_0l46 : List (ℕ × List ℕ) := (0,cg_96_0w46) :: cg_96_0l47
def cg_96_0l45 : List (ℕ × List ℕ) := (0,cg_96_0w45) :: cg_96_0l46
def cg_96_0l44 : List (ℕ × List ℕ) := (1,cg_96_0w44) :: cg_96_0l45
def cg_96_0l43 : List (ℕ × List ℕ) := (0,cg_96_0w43) :: cg_96_0l44
def cg_96_0l42 : List (ℕ × List ℕ) := (0,cg_96_0w42) :: cg_96_0l43
def cg_96_0l41 : List (ℕ × List ℕ) := (1,cg_96_0w41) :: cg_96_0l42
def cg_96_0l40 : List (ℕ × List ℕ) := (0,cg_96_0w40) :: cg_96_0l41
def cg_96_0l39 : List (ℕ × List ℕ) := (0,cg_96_0w39) :: cg_96_0l40
def cg_96_0l38 : List (ℕ × List ℕ) := (1,cg_96_0w38) :: cg_96_0l39
def cg_96_0l37 : List (ℕ × List ℕ) := (0,cg_96_0w37) :: cg_96_0l38
def cg_96_0l36 : List (ℕ × List ℕ) := (0,cg_96_0w36) :: cg_96_0l37
def cg_96_0l35 : List (ℕ × List ℕ) := (0,cg_96_0w35) :: cg_96_0l36
def cg_96_0l34 : List (ℕ × List ℕ) := (1,cg_96_0w34) :: cg_96_0l35
def cg_96_0l33 : List (ℕ × List ℕ) := (0,cg_96_0w33) :: cg_96_0l34
def cg_96_0l32 : List (ℕ × List ℕ) := (0,cg_96_0w32) :: cg_96_0l33
def cg_96_0l31 : List (ℕ × List ℕ) := (0,cg_96_0w31) :: cg_96_0l32
def cg_96_0l30 : List (ℕ × List ℕ) := (1,cg_96_0w30) :: cg_96_0l31
def cg_96_0l29 : List (ℕ × List ℕ) := (0,cg_96_0w29) :: cg_96_0l30
def cg_96_0l28 : List (ℕ × List ℕ) := (0,cg_96_0w28) :: cg_96_0l29
def cg_96_0l27 : List (ℕ × List ℕ) := (1,cg_96_0w27) :: cg_96_0l28
def cg_96_0l26 : List (ℕ × List ℕ) := (0,cg_96_0w26) :: cg_96_0l27
def cg_96_0l25 : List (ℕ × List ℕ) := (0,cg_96_0w25) :: cg_96_0l26
def cg_96_0l24 : List (ℕ × List ℕ) := (0,cg_96_0w24) :: cg_96_0l25
def cg_96_0l23 : List (ℕ × List ℕ) := (1,cg_96_0w23) :: cg_96_0l24
def cg_96_0l22 : List (ℕ × List ℕ) := (0,cg_96_0w22) :: cg_96_0l23
def cg_96_0l21 : List (ℕ × List ℕ) := (0,cg_96_0w21) :: cg_96_0l22
def cg_96_0l20 : List (ℕ × List ℕ) := (1,cg_96_0w20) :: cg_96_0l21
def cg_96_0l19 : List (ℕ × List ℕ) := (0,cg_96_0w19) :: cg_96_0l20
def cg_96_0l18 : List (ℕ × List ℕ) := (0,cg_96_0w18) :: cg_96_0l19
def cg_96_0l17 : List (ℕ × List ℕ) := (0,cg_96_0w17) :: cg_96_0l18
def cg_96_0l16 : List (ℕ × List ℕ) := (1,cg_96_0w16) :: cg_96_0l17
def cg_96_0l15 : List (ℕ × List ℕ) := (0,cg_96_0w15) :: cg_96_0l16
def cg_96_0l14 : List (ℕ × List ℕ) := (0,cg_96_0w14) :: cg_96_0l15
def cg_96_0l13 : List (ℕ × List ℕ) := (0,cg_96_0w13) :: cg_96_0l14
def cg_96_0l12 : List (ℕ × List ℕ) := (1,cg_96_0w12) :: cg_96_0l13
def cg_96_0l11 : List (ℕ × List ℕ) := (0,cg_96_0w11) :: cg_96_0l12
def cg_96_0l10 : List (ℕ × List ℕ) := (0,cg_96_0w10) :: cg_96_0l11
def cg_96_0l9 : List (ℕ × List ℕ) := (1,cg_96_0w9) :: cg_96_0l10
def cg_96_0l8 : List (ℕ × List ℕ) := (0,cg_96_0w8) :: cg_96_0l9
def cg_96_0l7 : List (ℕ × List ℕ) := (0,cg_96_0w7) :: cg_96_0l8
def cg_96_0l6 : List (ℕ × List ℕ) := (1,cg_96_0w6) :: cg_96_0l7
def cg_96_0l5 : List (ℕ × List ℕ) := (0,cg_96_0w5) :: cg_96_0l6
def cg_96_0l4 : List (ℕ × List ℕ) := (0,cg_96_0w4) :: cg_96_0l5
def cg_96_0l3 : List (ℕ × List ℕ) := (0,cg_96_0w3) :: cg_96_0l4
def cg_96_0l2 : List (ℕ × List ℕ) := (0,cg_96_0w2) :: cg_96_0l3
def cg_96_0l1 : List (ℕ × List ℕ) := (0,cg_96_0w1) :: cg_96_0l2
def cg_96_0l0 : List (ℕ × List ℕ) := (0,cg_96_0w0) :: cg_96_0l1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0eq : kidsBinRoot false 1 ws_96 = cg_96_0l0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v0 : guarded_node 9 0 0 cg_96_0w0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v1 : guarded_node 9 0 0 cg_96_0w1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v2 : guarded_node 9 0 0 cg_96_0w2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v3 : guarded_node 9 0 0 cg_96_0w3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v4 : guarded_node 9 0 0 cg_96_0w4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v5 : guarded_node 9 0 0 cg_96_0w5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v6 : guarded_node 9 0 1 cg_96_0w6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v7 : guarded_node 9 0 0 cg_96_0w7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v8 : guarded_node 9 0 0 cg_96_0w8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v9 : guarded_node 9 0 1 cg_96_0w9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v10 : guarded_node 9 0 0 cg_96_0w10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v11 : guarded_node 9 0 0 cg_96_0w11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v12 : guarded_node 9 0 1 cg_96_0w12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v13 : guarded_node 9 0 0 cg_96_0w13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v14 : guarded_node 9 0 0 cg_96_0w14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v15 : guarded_node 9 0 0 cg_96_0w15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v16 : guarded_node 9 0 1 cg_96_0w16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v17 : guarded_node 9 0 0 cg_96_0w17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v18 : guarded_node 9 0 0 cg_96_0w18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v19 : guarded_node 9 0 0 cg_96_0w19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v20 : guarded_node 9 0 1 cg_96_0w20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v21 : guarded_node 9 0 0 cg_96_0w21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v22 : guarded_node 9 0 0 cg_96_0w22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v23 : guarded_node 9 0 1 cg_96_0w23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v24 : guarded_node 9 0 0 cg_96_0w24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v25 : guarded_node 9 0 0 cg_96_0w25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v26 : guarded_node 9 0 0 cg_96_0w26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v27 : guarded_node 9 0 1 cg_96_0w27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v28 : guarded_node 9 0 0 cg_96_0w28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v29 : guarded_node 9 0 0 cg_96_0w29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v30 : guarded_node 9 0 1 cg_96_0w30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v31 : guarded_node 9 0 0 cg_96_0w31 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v32 : guarded_node 9 0 0 cg_96_0w32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v33 : guarded_node 9 0 0 cg_96_0w33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v34 : guarded_node 9 0 1 cg_96_0w34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v35 : guarded_node 9 0 0 cg_96_0w35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v36 : guarded_node 9 0 0 cg_96_0w36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v37 : guarded_node 9 0 0 cg_96_0w37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v38 : guarded_node 9 0 1 cg_96_0w38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v39 : guarded_node 9 0 0 cg_96_0w39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v40 : guarded_node 9 0 0 cg_96_0w40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v41 : guarded_node 9 0 1 cg_96_0w41 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v42 : guarded_node 9 0 0 cg_96_0w42 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v43 : guarded_node 9 0 0 cg_96_0w43 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v44 : guarded_node 9 0 1 cg_96_0w44 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v45 : guarded_node 9 0 0 cg_96_0w45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v46 : guarded_node 9 0 0 cg_96_0w46 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v47 : guarded_node 9 0 0 cg_96_0w47 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v48 : guarded_node 9 0 0 cg_96_0w48 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v49 : guarded_node 9 0 1 cg_96_0w49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v50 : guarded_node 9 0 0 cg_96_0w50 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v51 : guarded_node 9 0 0 cg_96_0w51 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v52 : guarded_node 9 0 1 cg_96_0w52 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v53 : guarded_node 9 0 0 cg_96_0w53 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v54 : guarded_node 9 0 0 cg_96_0w54 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v55 : guarded_node 9 0 0 cg_96_0w55 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v56 : guarded_node 9 0 1 cg_96_0w56 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v57 : guarded_node 9 0 0 cg_96_0w57 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v58 : guarded_node 9 0 0 cg_96_0w58 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v59 : guarded_node 9 0 0 cg_96_0w59 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v60 : guarded_node 9 0 0 cg_96_0w60 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v61 : guarded_node 9 0 0 cg_96_0w61 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0v62 : guarded_node 9 0 0 cg_96_0w62 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p63 : anyK (guarded_node 9 0) cg_96_0l63 = false := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p62 : anyK (guarded_node 9 0) cg_96_0l62 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w62 cg_96_0l63 cg_96_0v62 cg_96_0p63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p61 : anyK (guarded_node 9 0) cg_96_0l61 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w61 cg_96_0l62 cg_96_0v61 cg_96_0p62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p60 : anyK (guarded_node 9 0) cg_96_0l60 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w60 cg_96_0l61 cg_96_0v60 cg_96_0p61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p59 : anyK (guarded_node 9 0) cg_96_0l59 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w59 cg_96_0l60 cg_96_0v59 cg_96_0p60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p58 : anyK (guarded_node 9 0) cg_96_0l58 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w58 cg_96_0l59 cg_96_0v58 cg_96_0p59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p57 : anyK (guarded_node 9 0) cg_96_0l57 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w57 cg_96_0l58 cg_96_0v57 cg_96_0p58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p56 : anyK (guarded_node 9 0) cg_96_0l56 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w56 cg_96_0l57 cg_96_0v56 cg_96_0p57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p55 : anyK (guarded_node 9 0) cg_96_0l55 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w55 cg_96_0l56 cg_96_0v55 cg_96_0p56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p54 : anyK (guarded_node 9 0) cg_96_0l54 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w54 cg_96_0l55 cg_96_0v54 cg_96_0p55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p53 : anyK (guarded_node 9 0) cg_96_0l53 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w53 cg_96_0l54 cg_96_0v53 cg_96_0p54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p52 : anyK (guarded_node 9 0) cg_96_0l52 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w52 cg_96_0l53 cg_96_0v52 cg_96_0p53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p51 : anyK (guarded_node 9 0) cg_96_0l51 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w51 cg_96_0l52 cg_96_0v51 cg_96_0p52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p50 : anyK (guarded_node 9 0) cg_96_0l50 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w50 cg_96_0l51 cg_96_0v50 cg_96_0p51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p49 : anyK (guarded_node 9 0) cg_96_0l49 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w49 cg_96_0l50 cg_96_0v49 cg_96_0p50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p48 : anyK (guarded_node 9 0) cg_96_0l48 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w48 cg_96_0l49 cg_96_0v48 cg_96_0p49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p47 : anyK (guarded_node 9 0) cg_96_0l47 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w47 cg_96_0l48 cg_96_0v47 cg_96_0p48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p46 : anyK (guarded_node 9 0) cg_96_0l46 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w46 cg_96_0l47 cg_96_0v46 cg_96_0p47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p45 : anyK (guarded_node 9 0) cg_96_0l45 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w45 cg_96_0l46 cg_96_0v45 cg_96_0p46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p44 : anyK (guarded_node 9 0) cg_96_0l44 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w44 cg_96_0l45 cg_96_0v44 cg_96_0p45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p43 : anyK (guarded_node 9 0) cg_96_0l43 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w43 cg_96_0l44 cg_96_0v43 cg_96_0p44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p42 : anyK (guarded_node 9 0) cg_96_0l42 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w42 cg_96_0l43 cg_96_0v42 cg_96_0p43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p41 : anyK (guarded_node 9 0) cg_96_0l41 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w41 cg_96_0l42 cg_96_0v41 cg_96_0p42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p40 : anyK (guarded_node 9 0) cg_96_0l40 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w40 cg_96_0l41 cg_96_0v40 cg_96_0p41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p39 : anyK (guarded_node 9 0) cg_96_0l39 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w39 cg_96_0l40 cg_96_0v39 cg_96_0p40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p38 : anyK (guarded_node 9 0) cg_96_0l38 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w38 cg_96_0l39 cg_96_0v38 cg_96_0p39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p37 : anyK (guarded_node 9 0) cg_96_0l37 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w37 cg_96_0l38 cg_96_0v37 cg_96_0p38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p36 : anyK (guarded_node 9 0) cg_96_0l36 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w36 cg_96_0l37 cg_96_0v36 cg_96_0p37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p35 : anyK (guarded_node 9 0) cg_96_0l35 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w35 cg_96_0l36 cg_96_0v35 cg_96_0p36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p34 : anyK (guarded_node 9 0) cg_96_0l34 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w34 cg_96_0l35 cg_96_0v34 cg_96_0p35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p33 : anyK (guarded_node 9 0) cg_96_0l33 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w33 cg_96_0l34 cg_96_0v33 cg_96_0p34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p32 : anyK (guarded_node 9 0) cg_96_0l32 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w32 cg_96_0l33 cg_96_0v32 cg_96_0p33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p31 : anyK (guarded_node 9 0) cg_96_0l31 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w31 cg_96_0l32 cg_96_0v31 cg_96_0p32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p30 : anyK (guarded_node 9 0) cg_96_0l30 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w30 cg_96_0l31 cg_96_0v30 cg_96_0p31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p29 : anyK (guarded_node 9 0) cg_96_0l29 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w29 cg_96_0l30 cg_96_0v29 cg_96_0p30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p28 : anyK (guarded_node 9 0) cg_96_0l28 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w28 cg_96_0l29 cg_96_0v28 cg_96_0p29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p27 : anyK (guarded_node 9 0) cg_96_0l27 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w27 cg_96_0l28 cg_96_0v27 cg_96_0p28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p26 : anyK (guarded_node 9 0) cg_96_0l26 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w26 cg_96_0l27 cg_96_0v26 cg_96_0p27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p25 : anyK (guarded_node 9 0) cg_96_0l25 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w25 cg_96_0l26 cg_96_0v25 cg_96_0p26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p24 : anyK (guarded_node 9 0) cg_96_0l24 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w24 cg_96_0l25 cg_96_0v24 cg_96_0p25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p23 : anyK (guarded_node 9 0) cg_96_0l23 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w23 cg_96_0l24 cg_96_0v23 cg_96_0p24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p22 : anyK (guarded_node 9 0) cg_96_0l22 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w22 cg_96_0l23 cg_96_0v22 cg_96_0p23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p21 : anyK (guarded_node 9 0) cg_96_0l21 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w21 cg_96_0l22 cg_96_0v21 cg_96_0p22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p20 : anyK (guarded_node 9 0) cg_96_0l20 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w20 cg_96_0l21 cg_96_0v20 cg_96_0p21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p19 : anyK (guarded_node 9 0) cg_96_0l19 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w19 cg_96_0l20 cg_96_0v19 cg_96_0p20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p18 : anyK (guarded_node 9 0) cg_96_0l18 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w18 cg_96_0l19 cg_96_0v18 cg_96_0p19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p17 : anyK (guarded_node 9 0) cg_96_0l17 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w17 cg_96_0l18 cg_96_0v17 cg_96_0p18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p16 : anyK (guarded_node 9 0) cg_96_0l16 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w16 cg_96_0l17 cg_96_0v16 cg_96_0p17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p15 : anyK (guarded_node 9 0) cg_96_0l15 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w15 cg_96_0l16 cg_96_0v15 cg_96_0p16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p14 : anyK (guarded_node 9 0) cg_96_0l14 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w14 cg_96_0l15 cg_96_0v14 cg_96_0p15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p13 : anyK (guarded_node 9 0) cg_96_0l13 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w13 cg_96_0l14 cg_96_0v13 cg_96_0p14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p12 : anyK (guarded_node 9 0) cg_96_0l12 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w12 cg_96_0l13 cg_96_0v12 cg_96_0p13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p11 : anyK (guarded_node 9 0) cg_96_0l11 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w11 cg_96_0l12 cg_96_0v11 cg_96_0p12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p10 : anyK (guarded_node 9 0) cg_96_0l10 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w10 cg_96_0l11 cg_96_0v10 cg_96_0p11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p9 : anyK (guarded_node 9 0) cg_96_0l9 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w9 cg_96_0l10 cg_96_0v9 cg_96_0p10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p8 : anyK (guarded_node 9 0) cg_96_0l8 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w8 cg_96_0l9 cg_96_0v8 cg_96_0p9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p7 : anyK (guarded_node 9 0) cg_96_0l7 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w7 cg_96_0l8 cg_96_0v7 cg_96_0p8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p6 : anyK (guarded_node 9 0) cg_96_0l6 = false := cons_false_guard (guarded_node 9 0) 1 cg_96_0w6 cg_96_0l7 cg_96_0v6 cg_96_0p7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p5 : anyK (guarded_node 9 0) cg_96_0l5 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w5 cg_96_0l6 cg_96_0v5 cg_96_0p6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p4 : anyK (guarded_node 9 0) cg_96_0l4 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w4 cg_96_0l5 cg_96_0v4 cg_96_0p5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p3 : anyK (guarded_node 9 0) cg_96_0l3 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w3 cg_96_0l4 cg_96_0v3 cg_96_0p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p2 : anyK (guarded_node 9 0) cg_96_0l2 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w2 cg_96_0l3 cg_96_0v2 cg_96_0p3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p1 : anyK (guarded_node 9 0) cg_96_0l1 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w1 cg_96_0l2 cg_96_0v1 cg_96_0p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0p0 : anyK (guarded_node 9 0) cg_96_0l0 = false := cons_false_guard (guarded_node 9 0) 0 cg_96_0w0 cg_96_0l1 cg_96_0v0 cg_96_0p1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cg_96_0_false : anyK (guarded_node 9 0) (kidsBinRoot false 1 ws_96) = false := replace_false_guard (guarded_node 9 0) cg_96_0eq cg_96_0p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guardedCase_96 : guarded_root 9 0 1 ws_96 = false := guardedRoot_split_zero 9 1 ws_96 (by decide) cg_96_0_false

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def goodPairs : List (List ℕ × ℕ) := [(ws_0, 1), (ws_1, 2), (ws_2, 3), (ws_3, 1), (ws_4, 2), (ws_5, 3), (ws_6, 1), (ws_7, 2), (ws_8, 3), (ws_9, 1), (ws_10, 2), (ws_11, 3), (ws_12, 1), (ws_13, 2), (ws_14, 3), (ws_15, 0), (ws_16, 1), (ws_17, 2), (ws_18, 1), (ws_19, 2), (ws_20, 3), (ws_21, 1), (ws_22, 2), (ws_23, 3), (ws_24, 1), (ws_25, 2), (ws_26, 3), (ws_27, 1), (ws_28, 2), (ws_29, 3), (ws_30, 1), (ws_31, 2), (ws_32, 3), (ws_33, 1), (ws_34, 2), (ws_35, 1), (ws_36, 2), (ws_37, 3), (ws_38, 1), (ws_39, 2), (ws_40, 3), (ws_41, 1), (ws_42, 2), (ws_43, 3), (ws_44, 1), (ws_45, 2), (ws_46, 3), (ws_47, 1), (ws_48, 2), (ws_49, 3), (ws_50, 1), (ws_51, 2), (ws_52, 1), (ws_53, 2), (ws_54, 3), (ws_55, 1), (ws_56, 2), (ws_57, 3), (ws_58, 1), (ws_59, 2), (ws_60, 3), (ws_61, 1), (ws_62, 2), (ws_63, 3), (ws_64, 1), (ws_65, 2), (ws_66, 3), (ws_67, 1), (ws_68, 2), (ws_69, 1), (ws_70, 2), (ws_71, 3), (ws_72, 1), (ws_73, 2), (ws_74, 3), (ws_75, 1), (ws_76, 2), (ws_77, 3), (ws_78, 1), (ws_79, 2), (ws_80, 3), (ws_81, 1), (ws_82, 2), (ws_83, 3), (ws_84, 1), (ws_85, 2), (ws_86, 1), (ws_87, 2), (ws_88, 1), (ws_89, 2), (ws_90, 1), (ws_91, 2), (ws_92, 1), (ws_93, 2), (ws_94, 1), (ws_95, 2), (ws_96, 0), (ws_97, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem only_good : ∀ ws ∈ availInputs.sublists, ∀ t ∈ List.range 11,
    (decide (ws.length + t ≤ 11) && cutFull (Nat.ble 1 t) ws) = true → (ws, t) ∈ goodPairs := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem avail_nd : availInputs.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw_bounded : ∀ u ∈ rawInputs, Bounded u := by
  intro u hu; unfold Bounded
  have h : rawInputs.all (fun x => Nat.beq (Nat.land x allM) x) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h u hu)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem avail_bounded : ∀ u ∈ availInputs, Bounded u := by
  intro u hu; unfold Bounded
  have h : availInputs.all (fun x => Nat.beq (Nat.land x allM) x) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h u hu)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw_holds : ∀ u ∈ rawInputs, holds availInputs.toFinset u := by
  intro u hu
  have h : rawInputs.all (fun x => Nat.beq x 0 || Nat.beq x allM || memN x availInputs) = true := by decide +kernel
  have hx := List.all_eq_true.mp h u hu
  simp only [Bool.or_eq_true, Nat.beq_eq] at hx
  rcases hx with (h0 | h1) | hm
  · exact .inl h0
  · exact .inr (.inl h1)
  · right; right; rw [List.mem_toFinset]
    by_contra hnot; rw [memN_false u availInputs hnot] at hm; simp at hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_inputs : ∀ idx : Fin 300,
    rawInputs.map (fun x => x.testBit idx.val) = PEqualNP.Represents.oneEach (uOf idx) (vOf idx) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_target : ∀ idx : Fin 300, targetFn (uOf idx) (vOf idx) = fullM.testBit idx.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧
    PEqualNP.Represents.Represents targetFn C) := by
  rintro ⟨⟨gs, out⟩, hlegal, _, hsz, hrep⟩
  have hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ (true = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2 := by
    intro g hgm; obtain ⟨hop, hlen⟩ := hlegal g hgm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h
    · exact ⟨Or.inl h, hlen⟩
    · exact ⟨Or.inr (Or.inl h), hlen⟩
    · exact ⟨Or.inr (Or.inr ⟨rfl, h⟩), hlen⟩
  have hg3 : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hgm; obtain ⟨hop, hlen⟩ := hg g hgm
    rcases hop with h | h | ⟨_, h⟩
    · exact ⟨Or.inl h, hlen⟩
    · exact ⟨Or.inr (Or.inl h), hlen⟩
    · exact ⟨Or.inr (Or.inr h), hlen⟩
  have hbou : Bounded ((evalGates gs rawInputs).getD out 0) :=
    getD_mem_prop (evalGates_bounded gs rawInputs raw_bounded) bounded_zero out
  have hout : (evalGates gs rawInputs).getD out 0 = fullM := by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 300
    · rw [← getD_map_bit, evalGates_bit (by unfold nP; omega) gs rawInputs hg3]
      have h := hrep (uOf ⟨b, hb⟩) (vOf ⟨b, hb⟩)
      rw [← sample_inputs ⟨b, hb⟩, sample_target ⟨b, hb⟩] at h
      exact h
    · have h1 : allM.testBit b = false := by
        change (2 ^ (nP + nP) - 1).testBit b = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by unfold nP; omega)
      have h2 : fullM.testBit b = false := by
        change (2 ^ nP - 1).testBit b = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by unfold nP; omega)
      have h3 := congrArg (fun n => n.testBit b) hbou
      change ((evalGates gs rawInputs).getD out 0 &&& allM).testBit b = _ at h3
      simp only [Nat.testBit_and, h1, Bool.and_false] at h3
      rw [← h3, h2]
  obtain ⟨L, hl, hnot0, hrun⟩ := compile_all (by decide) true gs out rawInputs availInputs.toFinset hg raw_bounded raw_holds hout
  have hlen : L.length ≤ 9 + 1 := by change gs.length ≤ 10 at hsz; omega
  obtain ⟨ws, t, hsub, hcard, htl, hcut, hhit⟩ := extract_live 9 availInputs avail_nd avail_bounded L hrun hlen
  have htr : t ∈ List.range 11 := by
    rw [List.mem_range]
    have : notCount L ≤ L.length := by
      clear hsub hcard htl hcut hhit hrun hlen hl hnot0
      induction L with
      | nil => simp [notCount]
      | cons g L ih => cases g <;> simp [notCount, Step.isNot] <;> omega
    omega
  have hcond : (decide (ws.length + t ≤ 11) && cutFull (Nat.ble 1 t) ws) = true := by
    simp [hcard, hcut]
  have hmem := only_good ws (List.mem_sublists.mpr hsub) t htr hcond
  simp only [goodPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have he : 9 + 2 - ws_0.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_0.symm.trans hhit)
  · have he : 9 + 2 - ws_1.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_1.symm.trans hhit)
  · have he : 9 + 2 - ws_2.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_2.symm.trans hhit)
  · have he : 9 + 2 - ws_3.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_3.symm.trans hhit)
  · have he : 9 + 2 - ws_4.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_4.symm.trans hhit)
  · have he : 9 + 2 - ws_5.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_5.symm.trans hhit)
  · have he : 9 + 2 - ws_6.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_6.symm.trans hhit)
  · have he : 9 + 2 - ws_7.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_7.symm.trans hhit)
  · have he : 9 + 2 - ws_8.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_8.symm.trans hhit)
  · have he : 9 + 2 - ws_9.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_9.symm.trans hhit)
  · have he : 9 + 2 - ws_10.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_10.symm.trans hhit)
  · have he : 9 + 2 - ws_11.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_11.symm.trans hhit)
  · have he : 9 + 2 - ws_12.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_12.symm.trans hhit)
  · have he : 9 + 2 - ws_13.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_13.symm.trans hhit)
  · have he : 9 + 2 - ws_14.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_14.symm.trans hhit)
  · have he : 9 + 2 - ws_15.length - 0 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_15.symm.trans hhit)
  · have he : 9 + 2 - ws_16.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_16.symm.trans hhit)
  · have he : 9 + 2 - ws_17.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_17.symm.trans hhit)
  · have he : 9 + 2 - ws_18.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_18.symm.trans hhit)
  · have he : 9 + 2 - ws_19.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_19.symm.trans hhit)
  · have he : 9 + 2 - ws_20.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_20.symm.trans hhit)
  · have he : 9 + 2 - ws_21.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_21.symm.trans hhit)
  · have he : 9 + 2 - ws_22.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_22.symm.trans hhit)
  · have he : 9 + 2 - ws_23.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_23.symm.trans hhit)
  · have he : 9 + 2 - ws_24.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_24.symm.trans hhit)
  · have he : 9 + 2 - ws_25.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_25.symm.trans hhit)
  · have he : 9 + 2 - ws_26.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_26.symm.trans hhit)
  · have he : 9 + 2 - ws_27.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_27.symm.trans hhit)
  · have he : 9 + 2 - ws_28.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_28.symm.trans hhit)
  · have he : 9 + 2 - ws_29.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_29.symm.trans hhit)
  · have he : 9 + 2 - ws_30.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_30.symm.trans hhit)
  · have he : 9 + 2 - ws_31.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_31.symm.trans hhit)
  · have he : 9 + 2 - ws_32.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_32.symm.trans hhit)
  · have he : 9 + 2 - ws_33.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_33.symm.trans hhit)
  · have he : 9 + 2 - ws_34.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_34.symm.trans hhit)
  · have he : 9 + 2 - ws_35.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_35.symm.trans hhit)
  · have he : 9 + 2 - ws_36.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_36.symm.trans hhit)
  · have he : 9 + 2 - ws_37.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_37.symm.trans hhit)
  · have he : 9 + 2 - ws_38.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_38.symm.trans hhit)
  · have he : 9 + 2 - ws_39.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_39.symm.trans hhit)
  · have he : 9 + 2 - ws_40.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_40.symm.trans hhit)
  · have he : 9 + 2 - ws_41.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_41.symm.trans hhit)
  · have he : 9 + 2 - ws_42.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_42.symm.trans hhit)
  · have he : 9 + 2 - ws_43.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_43.symm.trans hhit)
  · have he : 9 + 2 - ws_44.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_44.symm.trans hhit)
  · have he : 9 + 2 - ws_45.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_45.symm.trans hhit)
  · have he : 9 + 2 - ws_46.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_46.symm.trans hhit)
  · have he : 9 + 2 - ws_47.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_47.symm.trans hhit)
  · have he : 9 + 2 - ws_48.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_48.symm.trans hhit)
  · have he : 9 + 2 - ws_49.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_49.symm.trans hhit)
  · have he : 9 + 2 - ws_50.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_50.symm.trans hhit)
  · have he : 9 + 2 - ws_51.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_51.symm.trans hhit)
  · have he : 9 + 2 - ws_52.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_52.symm.trans hhit)
  · have he : 9 + 2 - ws_53.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_53.symm.trans hhit)
  · have he : 9 + 2 - ws_54.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_54.symm.trans hhit)
  · have he : 9 + 2 - ws_55.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_55.symm.trans hhit)
  · have he : 9 + 2 - ws_56.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_56.symm.trans hhit)
  · have he : 9 + 2 - ws_57.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_57.symm.trans hhit)
  · have he : 9 + 2 - ws_58.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_58.symm.trans hhit)
  · have he : 9 + 2 - ws_59.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_59.symm.trans hhit)
  · have he : 9 + 2 - ws_60.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_60.symm.trans hhit)
  · have he : 9 + 2 - ws_61.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_61.symm.trans hhit)
  · have he : 9 + 2 - ws_62.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_62.symm.trans hhit)
  · have he : 9 + 2 - ws_63.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_63.symm.trans hhit)
  · have he : 9 + 2 - ws_64.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_64.symm.trans hhit)
  · have he : 9 + 2 - ws_65.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_65.symm.trans hhit)
  · have he : 9 + 2 - ws_66.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_66.symm.trans hhit)
  · have he : 9 + 2 - ws_67.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_67.symm.trans hhit)
  · have he : 9 + 2 - ws_68.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_68.symm.trans hhit)
  · have he : 9 + 2 - ws_69.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_69.symm.trans hhit)
  · have he : 9 + 2 - ws_70.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_70.symm.trans hhit)
  · have he : 9 + 2 - ws_71.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_71.symm.trans hhit)
  · have he : 9 + 2 - ws_72.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_72.symm.trans hhit)
  · have he : 9 + 2 - ws_73.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_73.symm.trans hhit)
  · have he : 9 + 2 - ws_74.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_74.symm.trans hhit)
  · have he : 9 + 2 - ws_75.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_75.symm.trans hhit)
  · have he : 9 + 2 - ws_76.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_76.symm.trans hhit)
  · have he : 9 + 2 - ws_77.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_77.symm.trans hhit)
  · have he : 9 + 2 - ws_78.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_78.symm.trans hhit)
  · have he : 9 + 2 - ws_79.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_79.symm.trans hhit)
  · have he : 9 + 2 - ws_80.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_80.symm.trans hhit)
  · have he : 9 + 2 - ws_81.length - 1 = 2 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_81.symm.trans hhit)
  · have he : 9 + 2 - ws_82.length - 2 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_82.symm.trans hhit)
  · have he : 9 + 2 - ws_83.length - 3 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_83.symm.trans hhit)
  · have he : 9 + 2 - ws_84.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_84.symm.trans hhit)
  · have he : 9 + 2 - ws_85.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_85.symm.trans hhit)
  · have he : 9 + 2 - ws_86.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_86.symm.trans hhit)
  · have he : 9 + 2 - ws_87.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_87.symm.trans hhit)
  · have he : 9 + 2 - ws_88.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_88.symm.trans hhit)
  · have he : 9 + 2 - ws_89.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_89.symm.trans hhit)
  · have he : 9 + 2 - ws_90.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_90.symm.trans hhit)
  · have he : 9 + 2 - ws_91.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_91.symm.trans hhit)
  · have he : 9 + 2 - ws_92.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_92.symm.trans hhit)
  · have he : 9 + 2 - ws_93.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_93.symm.trans hhit)
  · have he : 9 + 2 - ws_94.length - 1 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_94.symm.trans hhit)
  · have he : 9 + 2 - ws_95.length - 2 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_95.symm.trans hhit)
  · have he : 9 + 2 - ws_96.length - 0 = 1 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_96.symm.trans hhit)
  · have he : 9 + 2 - ws_97.length - 1 = 0 := by decide
    rw [he] at hhit
    exact Bool.noConfusion (guardedCase_97.symm.trans hhit)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.or, [13, 18]⟩,
    ⟨.or, [11, 19]⟩], 20⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧ Represents (fun (i j : Fin 5) => Nat.testBit 11803809 (5*i.val+j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp
  · intro j hj
    change j < 11 at hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases hj' with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> simp [NestedCover.gateAt, witness, List.getD]



end PEqualNP.Outside.V_meta_123734__k11_aux

theorem PEqualNP.Outside.V_meta_123734__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803809 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803809 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_123734__k11_aux.upper, ?_⟩
  intro C hf hb hr
  by_contra! hs
  exact PEqualNP.Outside.V_meta_123734__k11_aux.main ⟨C,hf,hb,by omega,hr⟩
