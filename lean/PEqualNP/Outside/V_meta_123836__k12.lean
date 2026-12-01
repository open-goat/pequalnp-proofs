import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.V_meta_123836__k12_aux
def wireValue0 : Nat := 0x10020040080100200400801002004008010000000000000007ffffffffff80000000000000
def wireValue1 : Nat := 0x6c280001b0a00000000d85
def wireValue2 : Nat := 0x30c30c30c30c30c30c30c30c30c30c30c30c30003f000fc003f000fc003f000fc003f000fc0
def wireValue3 : Nat := 0xc30c30c30c30c30c30c30c30c30c30c30c30c00fc003f000fc003f000fc003f000fc003f000
def wireValue4 : Nat := 0x92492492492492492492492492492492492493f000fc003f000fc003f000fc003f000fc003f
def wireValue5 : Nat := 0x28a28a28a28a28a28a28a28a28a28a28a28a280fc003f000fc003f000fc003f000fc003f000
def wireValue6 : Nat := 0x18c6318c6318c6318c6318c6318c6318c6318c1f0001f0001f0001f0001f0001f0001f0001f
def wireValue7 : Nat := 0x21084210842108421084210842108421084213e007fe007fe007fe007fe007fe007fe007fe0
def wireValue8 : Nat := 0x42108421084210842108421084210842108423ff003ff003ff003ff003ff003ff003ff003ff
def wireValue9 : Nat := 0x8c6318c6318c6318c6318c6318c6318c6318c40007c0007c0007c0007c0007c0007c0007c00
def wireValue10 : Nat := 0xc30c30c30c30c30c30c30c30c30c30c30c30ff000fc003f000fc003f000fc003f000fc003f
def wireValue11 : Nat := 0x45145145145145145145145145145145145144003f000fc003f000fc003f000fc003f000fc0
def wireValue12 : Nat := 0xcd819b0000066c00000000
def wireValue13 : Nat := 0x51451451451451451451451451451451451453f000fc003f000fc003f000fc003f000fc003f
def wireValue14 : Nat := 0x86186186186186186186186186186186186184003f000fc003f000fc003f000fc003f000fc0
def wireValue15 : Nat := 0xcc31986000000000001986
def wireValue16 : Nat := 0xcd819b033600000cd819b0000066c00000000
def wireValue17 : Nat := 0xc30c30c30c30c30c30c30c30c30c30c30c30ff00000003f00000003f00000003f00000003f
def wireValue18 : Nat := 0x30c30c30c30c30c30c30c30c30c30c30c30c300000000fc0000000fc0000000fc0000000fc0
def wireValue19 : Nat := 0xc30c30c30c30c30c30c30c30c30c30c30c30c0000003f00000003f00000003f00000003f000
def wireValue20 : Nat := 0x92492492492492492492492492492492492493f03f00003f03f00003f03f00003f03f00003f
def wireValue21 : Nat := 0x803803803803803803803803803803803803800fff000000000000000000000fff000000000
def wireValue22 : Nat := 0x1c01c01c01c01c01c01c01c01c01c01c01c03f000000000000000000000fff000000000000
def wireValue23 : Nat := 0x20020020020020020020020020020020020000000000000000fffffffff000000000000000
def wireValue24 : Nat := 0x44044044044044044044044044044044044040fff000fff000000000fff000fff000fff000
def wireValue25 : Nat := 0x808808808808808808808808808808808808800000fff000fff000fff000000000fff000fff
def wireValue26 : Nat := 0x81e103c207840f081e103c207840f081e103c00000000001fffc0000000fffe0003fffffff
def wireValue27 : Nat := 0x203e407c80f901f203e407c80f901f203e407c0007fff000000000007fff000000000007fff
def wireValue28 : Nat := 0x25e04bc097812f025e04bc097812f025e04bffff800000000003fff8000000000000007fff
def wireValue29 : Nat := 0x20e441c8839107220e441c8839107220e441c80007fff000000000007fff0001fffffff8000
def wireValue30 : Nat := 0x2e805d00ba017402e805d00ba017402e805d3fff800000000003fff80000001fffffff8000
def wireValue31 : Nat := 0x17002e005c00b8017002e005c00b8017002e000000000fffe00000007ffffffffffc0007fff
def wireValue32 : Nat := 0x7480e901d203a407480e901d203a407480e93fff800000000003ffffffffffe00000000000
def wireValue33 : Nat := 0xfe01fc03f807f00fe01fc03f807f00fe01fc00000000000000000000000001fffffffffff
def wireValue34 : Nat := 0x7802f005e00bc017802f005e00bc017802f00400000000001fffffff8000fffe0003fff8000
def wireValue35 : Nat := 0x7900f201e403c807900f201e403c807900f2000000000fffe0003fff80000001fffc0007fff
def wireValue36 : Nat := 0x7824f049e093c127824f049e093c127824f0480007fff00000003fffffff000000000000000

namespace Table
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [16, 8]⟩,
    ⟨.or, [17, 14]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [19, 15]⟩,
    ⟨.or, [20, 18]⟩], 21⟩

theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧
    C.size ≤ 12 ∧ Represents (fun (i j : Fin 5) => Nat.testBit 15996002 (5*i.val+j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp [witness] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp
  · intro j hj
    change j < 12 at hj
    interval_cases j <;> simp [NestedCover.gateAt, witness, List.getD]

end Table

namespace Core.Live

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

end Core.Live

namespace Core.Live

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

end Core.Live

namespace Core.Live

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

end Core.Live

namespace Core.Live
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

end Core.Live

open Core.Live
namespace Table.Live
def rw0 : ℕ := 0x1e003c007800f001e003c007800f001e003c0000000000000000000000000000000007fff
def rw1 : ℕ := 0xe001c0038007000e001c0038007000e001c000000000000000000000000001fffffff8000
def rw2 : ℕ := 0x7000e001c0038007000e001c0038007000e000000000000000000007ffffffe00000000000
def rw3 : ℕ := 0x7800f001e003c007800f001e003c007800f000000000000000003fff8000000000000000000
def rw4 : ℕ := 0x80010002000400080010002000400080010003ffffffffffffffc0000000000000000000000
def rw5 : ℕ := 0x802100420084010802100420084010802100400000000001fffc0000000fffe0003fff8000
def rw6 : ℕ := 0x110022004400880110022004400880110022000000000fffe000000000000001fffc0007fff
def rw7 : ℕ := 0x202440488091012202440488091012202440480007fff000000000007fff000000000000000
def rw8 : ℕ := 0x2480490092012402480490092012402480493fff800000000003fff8000000000000000000
def rw9 : ℕ := 0xc49189231246248c49189231246248c49189200000000000000000000000000000000000000
def ws_0 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_1 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_2 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_3 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
def ws_4 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_5 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_6 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_7 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
def ws_8 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_9 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_10 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_11 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_12 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_13 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_14 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_15 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_16 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_17 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_18 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_19 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_20 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_21 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_22 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_23 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def ws_24 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_25 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_26 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_27 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw9]
def ws_28 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_29 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_30 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_31 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw9]
def ws_32 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_33 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_34 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_35 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_36 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_37 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_38 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_39 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_40 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_41 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_42 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_43 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_44 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_45 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_46 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def ws_47 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_48 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_49 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_50 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw8, rw9]
def ws_51 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_52 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_53 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_54 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
def ws_55 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_56 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_57 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_58 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_59 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_60 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_61 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_62 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_63 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_64 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_65 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_66 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_67 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_68 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_69 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def ws_70 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_71 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_72 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_73 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
def ws_74 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_75 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_76 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_77 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw7, rw8, rw9]
def ws_78 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_79 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_80 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_81 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_82 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_83 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_84 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_85 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_86 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_87 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_88 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_89 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_90 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_91 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_92 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def ws_93 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_94 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_95 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_96 : List ℕ := [rw0, rw1, rw2, rw3, rw6, rw7, rw8, rw9]
def ws_97 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_98 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_99 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_100 : List ℕ := [rw0, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
def ws_101 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_102 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_103 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_104 : List ℕ := [rw0, rw1, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_105 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_106 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_107 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_108 : List ℕ := [rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_109 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_110 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_111 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_112 : List ℕ := [rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_113 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_114 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_115 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
def ws_116 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8, rw9]
def ws_117 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8, rw9]
def ws_118 : List ℕ := [rw0, rw1, rw2, rw3, rw5, rw6, rw7, rw8, rw9]
def ws_119 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_120 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_121 : List ℕ := [rw0, rw1, rw2, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_122 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_123 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_124 : List ℕ := [rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_125 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_126 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_127 : List ℕ := [rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_128 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_129 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_130 : List ℕ := [rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_131 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_132 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def ws_133 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
end Table.Live

namespace Table.Live
open Core.Live
def inputs836 : List Nat := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def allFrontiers : List (List Nat × Nat) := [(ws_0,1), (ws_1,2), (ws_2,3), (ws_3,4), (ws_4,1), (ws_5,2), (ws_6,3), (ws_7,4), (ws_8,1), (ws_9,2), (ws_10,3), (ws_11,4), (ws_12,1), (ws_13,2), (ws_14,3), (ws_15,4), (ws_16,1), (ws_17,2), (ws_18,3), (ws_19,4), (ws_20,0), (ws_21,1), (ws_22,2), (ws_23,3), (ws_24,1), (ws_25,2), (ws_26,3), (ws_27,4), (ws_28,1), (ws_29,2), (ws_30,3), (ws_31,4), (ws_32,1), (ws_33,2), (ws_34,3), (ws_35,4), (ws_36,1), (ws_37,2), (ws_38,3), (ws_39,4), (ws_40,1), (ws_41,2), (ws_42,3), (ws_43,4), (ws_44,1), (ws_45,2), (ws_46,3), (ws_47,1), (ws_48,2), (ws_49,3), (ws_50,4), (ws_51,1), (ws_52,2), (ws_53,3), (ws_54,4), (ws_55,1), (ws_56,2), (ws_57,3), (ws_58,4), (ws_59,1), (ws_60,2), (ws_61,3), (ws_62,4), (ws_63,1), (ws_64,2), (ws_65,3), (ws_66,4), (ws_67,1), (ws_68,2), (ws_69,3), (ws_70,1), (ws_71,2), (ws_72,3), (ws_73,4), (ws_74,1), (ws_75,2), (ws_76,3), (ws_77,4), (ws_78,1), (ws_79,2), (ws_80,3), (ws_81,4), (ws_82,1), (ws_83,2), (ws_84,3), (ws_85,4), (ws_86,1), (ws_87,2), (ws_88,3), (ws_89,4), (ws_90,1), (ws_91,2), (ws_92,3), (ws_93,1), (ws_94,2), (ws_95,3), (ws_96,4), (ws_97,1), (ws_98,2), (ws_99,3), (ws_100,4), (ws_101,1), (ws_102,2), (ws_103,3), (ws_104,4), (ws_105,1), (ws_106,2), (ws_107,3), (ws_108,4), (ws_109,1), (ws_110,2), (ws_111,3), (ws_112,4), (ws_113,1), (ws_114,2), (ws_115,3), (ws_116,1), (ws_117,2), (ws_118,3), (ws_119,1), (ws_120,2), (ws_121,3), (ws_122,1), (ws_123,2), (ws_124,3), (ws_125,1), (ws_126,2), (ws_127,3), (ws_128,1), (ws_129,2), (ws_130,3), (ws_131,0), (ws_132,1), (ws_133,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frontiers_cover : ∀ w∈inputs836.sublists, ∀ t∈List.range 12,
    (decide (w.length + t ≤ 12) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈allFrontiers := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inputs_bounded : ∀ w∈inputs836, Bounded w := by
  intro w hw
  simp only [inputs836,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Bounded <;> decide +kernel

end Table.Live

namespace Table.Semantic
open Table.Live Core.Live PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rawInputs : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
def availInputs : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4]
def cellV : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4, 0, 2, 3, 4, 2, 3, 4, 1, 3, 4, 0, 1, 2, 4, 4]
def uOf (idx : Fin 300) : Fin 5 := Fin.ofNat 5 (cellU.getD idx.val 0)
def vOf (idx : Fin 300) : Fin 5 := Fin.ofNat 5 (cellV.getD idx.val 0)
def targetFn (i j : Fin 5) : Bool := Nat.testBit 15996002 (5 * i.val + j.val)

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
theorem circuit_run (C : Circuit) (hf : FanInTwo C) (hr : PEqualNP.Represents.Represents targetFn C) :
    ∃ L, run fullM inputs836.toFinset L ∧ L.length≤C.size := by
  obtain ⟨gs,out⟩ := C
  have hlegal := hf
  have hrep := hr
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

  exact ⟨L,hrun,hl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_of_run_lower (lower : ∀ L, run fullM inputs836.toFinset L → L.length≤11 → False) :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size≤12 ∧ PEqualNP.Represents.Represents targetFn C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 10 C → PEqualNP.Represents.Represents targetFn C → 12≤C.size) := by
  refine ⟨Table.upper,?_⟩
  intro C hf _ hr
  obtain ⟨L,h,len⟩ := circuit_run C hf hr
  by_contra! small
  exact lower L h (by omega)
end Table.Semantic

namespace Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extractWithNormal (k : ℕ) (inp : List ℕ) (hnd : inp.Nodup) (hinpB : ∀ u ∈ inp, Bounded u)
    (L : List Step) (hrun : run fullM inp.toFinset L) (hlen : L.length ≤ k + 1) :
    ∃ (ws : List ℕ) (t : ℕ),
      ws.Sublist inp ∧ ws.length + t ≤ k + 2 ∧ t ≤ notCount L ∧
      (∃ T, tight fullM inp.toFinset T ∧ normal inp.toFinset T ∧ T.length ≤ k+1 ∧ notCount T=t ∧
         ∀ w, w∈ws ↔ w∈inp.toFinset ∧ used fullM T w) ∧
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
  refine ⟨ws, notCount L2, hsub, by omega, by omega, ⟨L2,ht2,hno2,by omega,rfl,hwsmem⟩, hcut, ?_⟩
  exact guardedRoot_complete k L2 inp.toFinset ws (k + 2 - ws.length - notCount L2) havB ht2 hno2
    (by omega) hwsnd hwsmem (by omega)

end Core.Live

namespace Table.Live
open Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem candidatesNormal (L : List Step) (hr : run fullM inputs836.toFinset L) (hlen : L.length ≤ 11) :
    ∃ w t T, (w,t)∈allFrontiers ∧ tight fullM inputs836.toFinset T ∧ normal inputs836.toFinset T ∧ T.length ≤ 11 ∧ notCount T=t ∧
      (∀ x, x∈w ↔ x∈inputs836.toFinset ∧ used fullM T x) ∧ guarded_root 10 t (12-w.length-t) w=true := by
  obtain ⟨w,t,sub,card,nt,⟨T,ht,hnorm,hl,hn,hw⟩,cut,hit⟩ := extractWithNormal 10 inputs836 (by decide) inputs_bounded L hr hlen
  have bound : notCount L ≤ L.length := by
    clear hr hlen sub card nt ht hnorm hl hn hw cut hit
    induction L with
    | nil => simp [notCount]
    | cons g l ih => cases g <;> simp [notCount,Step.isNot] <;> omega
  exact ⟨w,t,T,frontiers_cover _ (List.mem_sublists.mpr sub) _ (List.mem_range.mpr (by omega))
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true card,cut⟩),ht,hnorm,hl,hn,hw,hit⟩

end Table.Live

namespace Core.Live

structure PreservesOps (q : Nat → Nat) : Prop where
  neg : ∀ a, q (negN a) = negN (q a)
  bin : ∀ a b z, z ∈ opsN a b → q z ∈ opsN (q a) (q b)

def mappedStep (q : Nat → Nat) : Step → Step
  | .bi a b z => .bi (q a) (q b) (q z)
  | .un a z => .un (q a) (q z)

def projectedLength (q : Nat → Nat) (B : Finset Nat) : List Step → Nat
  | [] => 0
  | g :: gs => (if q g.out ∈ B then 0 else 1) + projectedLength q (insert (q g.out) B) gs

theorem mapped_out (q : Nat → Nat) (g : Step) : (mappedStep q g).out = q g.out := by cases g <;> rfl

theorem mapped_ok {q} (op : PreservesOps q) {A B : Finset Nat} {g : Step}
    (ok : g.ok A) (inc : ∀ a∈A, q a∈B) (zero : 0∈B) (one : allM∈B)
    (fresh : q g.out ∉ B) : (mappedStep q g).ok B := by
  have nz : q g.out ≠ 0 := fun h => fresh (h ▸ zero)
  have no : q g.out ≠ allM := fun h => fresh (h ▸ one)
  cases g with
  | un a z => exact ⟨inc a ok.1, by rw [ok.2.1,op.neg],nz,no⟩
  | bi a b z =>
    have hz := op.bin a b z ok.2.2.2.1
    refine ⟨inc a ok.1,inc b ok.2.1,?_,hz,nz,no⟩
    intro h
    rw [← h] at hz
    change q z ∈ [q a &&& q a,q a ||| q a] at hz
    simp at hz
    exact fresh (hz ▸ inc a ok.1)

theorem project_run {q} (op : PreservesOps q) {target} (L : List Step) (A B : Finset Nat)
    (hr : run target A L) (inc : ∀ a∈A, q a∈B) (zero : 0∈B) (one : allM∈B) :
    ∃ P : List Step, P.length = projectedLength q B L ∧ run (q target) B P := by
  induction L generalizing A B with
  | nil => exact ⟨[],rfl,inc target hr⟩
  | cons g gs ih =>
    have inc' : ∀ a ∈ insert g.out A, q a ∈ insert (q g.out) B := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (inc a ha)
    obtain ⟨P,hp,hr'⟩ := ih _ _ hr.2 inc' (Finset.mem_insert_of_mem zero) (Finset.mem_insert_of_mem one)
    by_cases old : q g.out ∈ B
    · exact ⟨P,by simpa [projectedLength,old] using hp,by simpa [Finset.insert_eq_of_mem old] using hr'⟩
    · refine ⟨mappedStep q g :: P,?_,mapped_ok op hr.1 inc zero one old,?_⟩
      · simp [projectedLength,old,hp,Nat.add_comm]
      · simpa only [mapped_out] using hr'

end Core.Live

namespace Core.Live

theorem binary_constant_left {a b z} (hb : Bounded b) (op : z ∈ opsN a b)
    (h : a = 0 ∨ a = allM) : z = 0 ∨ z = allM ∨ z = b := by
  rcases h with rfl|rfl <;> simp only [opsN,List.mem_cons,List.not_mem_nil,or_false] at op
  · change z = 0 &&& b ∨ z = 0 ||| b at op
    simp only [Nat.zero_and,Nat.zero_or] at op
    exact op.elim Or.inl (fun h => Or.inr (Or.inr h))
  · rcases op with h|h
    · exact Or.inr (Or.inr (h.trans (allM_and_of hb)))
    · exact Or.inr (Or.inl (h.trans (allM_or_of hb)))

theorem tightUnusedConstants {t : Nat} (ht0 : t ≠ 0) (ht1 : t ≠ allM) (L : List Step) (A : Finset Nat)
    (bd : ∀ a∈A, Bounded a) (ht : tight t A L) : ¬used t L 0 ∧ ¬used t L allM := by
  induction L generalizing A with
  | nil => exact ⟨Ne.symm ht0,Ne.symm ht1⟩
  | cons g gs ih =>
    have bound := run_bounded t (g::gs) A bd (run_of_tight t _ _ ht) g (by simp)
    have bnext : ∀ a ∈ insert g.out A, Bounded a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact bound
      · exact bd a h
    obtain ⟨ih0,ih1⟩ := ih _ bnext ht.2.2.2
    have head (v : Nat) (hc : v = 0 ∨ v = allM) : ¬g.uses v := by
      cases g with
      | un a z =>
        rintro rfl
        have he : z = negN v := ht.1.2.1
        rcases hc with rfl|rfl
        · exact ht.1.2.2.2 (he.trans negN_zero)
        · exact ht.1.2.2.1 (he.trans negN_allM)
      | bi a b z =>
        have forbid (w) (hw : w∈A) : ¬(z=0 ∨ z=allM ∨ z=w) := by
          rintro (h|h|rfl)
          · exact ht.1.2.2.2.2.1 h
          · exact ht.1.2.2.2.2.2 h
          · exact ht.2.1 hw
        have op := ht.1.2.2.2.1
        rintro (rfl|rfl)
        · exact forbid b ht.1.2.1 (binary_constant_left (bd _ ht.1.2.1) op hc)
        · have op' : z ∈ opsN v a := by
            change z ∈ [a &&& v,a ||| v] at op
            change z ∈ [v &&& a,v ||| a]
            rwa [Nat.and_comm v a,Nat.or_comm v a]
          exact forbid a ht.1.1 (binary_constant_left (bd _ ht.1.1) op' hc)
    exact ⟨fun h => h.elim (head 0 (Or.inl rfl)) ih0,
           fun h => h.elim (head allM (Or.inr rfl)) ih1⟩

theorem stripConstants {t A L} (ht0 : t ≠ 0) (ht1 : t ≠ allM) (bd : ∀ a∈A, Bounded a)
    (h : run t (insert 0 (insert allM A)) L) : ∃ P, P.length ≤ L.length ∧ run t A P := by
  obtain ⟨P,hlen,_,ht⟩ := tighten t L _ h
  have wide : ∀ a ∈ insert 0 (insert allM A), Bounded a := by
    intro a ha
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact bounded_zero
    · exact bounded_allM
    · exact bd a ha
  obtain ⟨h0,h1⟩ := tightUnusedConstants ht0 ht1 P _ wide ht
  exact ⟨P,hlen,run_used_drop t P A allM h1 (run_used_drop t P _ 0 h0 (run_of_tight t _ _ ht))⟩

end Core.Live

namespace Core.Live

def coordinates : List Nat → Nat → Nat
  | [], _ => 0
  | i :: is, w => Nat.bit (w.testBit i) (coordinates is w)

theorem coordinates_bit (is : List Nat) (w k : Nat) :
    (coordinates is w).testBit k = (is[k]?).any (fun i => w.testBit i) := by
  induction is generalizing k with
  | nil => simp [coordinates]
  | cons i is ih =>
    cases k with
    | zero => simp [coordinates,Nat.testBit_bit_zero]
    | succ k => simpa [coordinates,Nat.testBit_bit_succ] using ih k

theorem coordinates_and (is : List Nat) (u v : Nat) :
    coordinates is (u &&& v) = coordinates is u &&& coordinates is v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,coordinates_bit,coordinates_bit,coordinates_bit]
  cases hk : is[k]? <;> simp [Nat.testBit_and]

theorem coordinates_or (is : List Nat) (u v : Nat) :
    coordinates is (u ||| v) = coordinates is u ||| coordinates is v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or,coordinates_bit,coordinates_bit,coordinates_bit]
  cases hk : is[k]? <;> simp [Nat.testBit_or]

theorem coordinates_xor (is : List Nat) (u v : Nat) :
    coordinates is (u ^^^ v) = coordinates is u ^^^ coordinates is v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor,coordinates_bit,coordinates_bit,coordinates_bit]
  cases hk : is[k]? <;> simp [Nat.testBit_xor]

theorem coordinates_ops (is : List Nat) (hall : coordinates is allM = allM) :
    PreservesOps (coordinates is) := by
  constructor
  · intro a
    change coordinates is (a ^^^ allM) = coordinates is a ^^^ allM
    rw [coordinates_xor,hall]
  · intro a b z hz
    change z ∈ [a &&& b,a ||| b] at hz
    change coordinates is z ∈ [coordinates is a &&& coordinates is b,coordinates is a ||| coordinates is b]
    rcases List.mem_cons.mp hz with rfl|h
    · simp [coordinates_and]
    · obtain rfl := List.mem_singleton.mp h
      simp [coordinates_or]
end Core.Live

namespace Core.Live

def imageAfter (q : Nat → Nat) (B : Finset Nat) : List Step → Finset Nat
  | [] => B
  | g :: gs => imageAfter q (insert (q g.out) B) gs

theorem projected_le (q : Nat → Nat) (B : Finset Nat) (L : List Step) :
    projectedLength q B L ≤ L.length := by
  induction L generalizing B with
  | nil => rfl
  | cons g gs ih =>
    have h := ih (insert (q g.out) B)
    simp only [projectedLength,List.length_cons]
    split <;> omega

theorem projected_append (q : Nat → Nat) (B : Finset Nat) (pre post : List Step) :
    projectedLength q B (pre++post) =
      projectedLength q B pre + projectedLength q (imageAfter q B pre) post := by
  induction pre generalizing B with
  | nil => simp [projectedLength,imageAfter]
  | cons g gs ih => simp [projectedLength,imageAfter,ih,Nat.add_assoc]

theorem prefixGateBudget {q B pre post lower cap}
    (lb : lower ≤ projectedLength q B (pre++post))
    (limit : (pre++post : List Step).length ≤ cap) :
    lower + (pre.length - projectedLength q B pre) ≤ cap := by
  rw [projected_append] at lb
  have tail := projected_le q (imageAfter q B pre) post
  have head := projected_le q B pre
  simp only [List.length_append] at limit
  omega

theorem const_consumed {q : Nat → Nat} (op : PreservesOps q)
    (bound : ∀ a, Bounded (q a)) {A B : Finset Nat} {g : Step} {w : Nat}
    (inc : ∀ a∈A, q a∈B) (zero : 0∈B) (one : allM∈B) (ok : g.ok A)
    (use : g.uses w) (hc : q w=0 ∨ q w=allM) : q g.out ∈ B := by
  cases g with
  | un a z =>
    obtain rfl : w = a := use
    change q z ∈ B
    rw [ok.2.1,op.neg]
    rcases hc with h|h
    · rwa [h,negN_zero]
    · rwa [h,negN_allM]
  | bi a b z =>
    have hz := op.bin a b z ok.2.2.2.1
    have included (v : Nat) (hv : v∈A) : q z=0 ∨ q z=allM ∨ q z=q v → q z∈B := by
      rintro (h|h|h)
      · exact h ▸ zero
      · exact h ▸ one
      · exact h ▸ inc v hv
    rcases use with rfl|rfl
    · exact included b ok.2.1 (binary_constant_left (bound b) hz hc)
    · have rev : q z∈opsN (q w) (q a) := by
        change q z ∈ [q a &&& q w, q a ||| q w] at hz
        change q z ∈ [q w &&& q a, q w ||| q a]
        rwa [Nat.and_comm (q w) (q a),Nat.or_comm (q w) (q a)]
      exact included a ok.1 (binary_constant_left (bound a) rev hc)

theorem pendingConstant {q : Nat → Nat} (op : PreservesOps q) (bd : ∀ a, Bounded (q a))
    {target w : Nat} (proper : q target ≠ 0 ∧ q target ≠ allM) (hc : q w=0 ∨ q w=allM)
    (L : List Step) (A B : Finset Nat) (ok : run target A L) (use : used target L w)
    (inc : ∀ a∈A, q a∈B) (zero : 0∈B) (one : allM∈B) :
    projectedLength q B L < L.length := by
  induction L generalizing A B with
  | nil =>
    obtain rfl : w=target := use
    exact (hc.elim proper.1 proper.2).elim
  | cons g gs ih =>
    rcases use with now|later
    · have old := const_consumed op bd inc zero one ok.1 now hc
      have tail := projected_le q (insert (q g.out) B) gs
      simp only [projectedLength,if_pos old,Nat.zero_add,List.length_cons]
      omega
    · have inc' : ∀ a∈insert g.out A, q a∈insert (q g.out) B := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl|h
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (inc _ h)
      have tail := ih _ _ ok.2 later inc' (Finset.mem_insert_of_mem zero) (Finset.mem_insert_of_mem one)
      simp only [projectedLength,List.length_cons]
      split <;> omega
end Core.Live

namespace Core.Live

theorem mapped_not (q : Nat → Nat) (g : Step) : (mappedStep q g).isNot = g.isNot := by
  cases g <;> rfl

theorem project_run_not {q} (op : PreservesOps q) {target} (L : List Step) (A B : Finset Nat)
    (hr : run target A L) (inc : ∀ a∈A, q a∈B) (zero : 0∈B) (one : allM∈B) :
    ∃ P : List Step, P.length = projectedLength q B L ∧ notCount P ≤ notCount L ∧ run (q target) B P := by
  induction L generalizing A B with
  | nil => exact ⟨[],rfl,le_rfl,inc target hr⟩
  | cons g gs ih =>
    have inc' : ∀ a ∈ insert g.out A, q a ∈ insert (q g.out) B := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (inc a ha)
    obtain ⟨P,hp,hn,hr'⟩ := ih _ _ hr.2 inc' (Finset.mem_insert_of_mem zero) (Finset.mem_insert_of_mem one)
    by_cases old : q g.out ∈ B
    · refine ⟨P,by simpa [projectedLength,old] using hp,?_,by simpa [Finset.insert_eq_of_mem old] using hr'⟩
      change notCount P ≤ g.isNot + notCount gs
      omega
    · refine ⟨mappedStep q g :: P,?_,?_,mapped_ok op hr.1 inc zero one old,?_⟩
      · simp [projectedLength,old,hp,Nat.add_comm]
      · simpa only [notCount,mapped_not] using Nat.add_le_add_left hn g.isNot
      · simpa only [mapped_out] using hr'

theorem run_from_used {target : Nat} (L : List Step) (A A' : Finset Nat)
    (hr : run target A L) (inc : ∀ a∈A, used target L a → a∈A') :
    run target A' L := by
  induction L generalizing A A' with
  | nil => exact inc target hr rfl
  | cons g gs ih =>
    have next : ∀ a ∈ insert g.out A, used target gs a → a ∈ insert g.out A' := by
      intro a ha hu
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (inc a h (Or.inr hu))
    refine ⟨?_,ih _ _ hr.2 next⟩
    cases g with
    | un a z => exact ⟨inc a hr.1.1 (Or.inl rfl),hr.1.2⟩
    | bi a b z => exact ⟨inc a hr.1.1 (Or.inl (Or.inl rfl)),inc b hr.1.2.1 (Or.inl (Or.inr rfl)),hr.1.2.2⟩

theorem restrict_frontier {q : Nat → Nat} (op : PreservesOps q) (bd : ∀ a, Bounded (q a))
    {target : Nat} (proper : q target ≠ 0 ∧ q target ≠ allM) (L : List Step) (A S B : Finset Nat)
    (hr : run target A L) (front : ∀ a∈A, used target L a → a∈S)
    (inc : ∀ w∈S, q w∈insert 0 (insert allM B)) (bounded : ∀ w∈B, Bounded w)
    (w : Nat) (constant : q w=0 ∨ q w=allM) (hu : used target L w) :
    ∃ P, P.length < L.length ∧ notCount P ≤ notCount L ∧ run (q target) B P := by
  have runS := run_from_used L A S hr front
  let B' := insert 0 (insert allM B)
  have z : 0∈B' := Finset.mem_insert_self ..
  have o : allM∈B' := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have short := pendingConstant op bd proper constant L S B' runS hu inc z o
  obtain ⟨P,hp,nt,hP⟩ := project_run_not op L S B' runS inc z o
  obtain ⟨T,ht,nT,tightT⟩ := tighten (q target) P B' hP
  have wide : ∀ a∈B', Bounded a := by
    intro a ha
    change a∈insert 0 (insert allM B) at ha
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact bounded_zero
    · exact bounded_allM
    · exact bounded a ha
  obtain ⟨u,v⟩ := tightUnusedConstants proper.1 proper.2 T B' wide tightT
  exact ⟨T,by omega,nT.trans nt,run_used_drop _ _ B allM v (run_used_drop _ _ _ 0 u (run_of_tight _ _ _ tightT))⟩
end Core.Live

namespace Core.Live

theorem constants_binary {a b z : Nat} (op : z ∈ opsN a b) (ca : a=0 ∨ a=allM)
    (cb : b=0 ∨ b=allM) : z=0 ∨ z=allM := by
  have bd : Bounded b := cb.elim (fun h => h ▸ bounded_zero) (fun h => h ▸ bounded_allM)
  rcases binary_constant_left bd op ca with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact h ▸ cb

theorem pending_count {q : Nat → Nat} (op : PreservesOps q) (bd : ∀ w, Bounded (q w))
    {target : Nat} (proper : q target ≠ 0 ∧ q target ≠ allM)
    (L : List Step) (A B S : Finset Nat) (ht : tight target A L)
    (active : ∀ w∈S, w∈A ∧ used target L w ∧ (q w=0 ∨ q w=allM))
    (inc : ∀ w∈A, q w∈B) (zero : 0∈B) (one : allM∈B) :
    projectedLength q B L + S.card ≤ L.length := by
  classical
  induction L generalizing A B S with
  | nil =>
    have emp : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨_,h,hc⟩ := active w hw
      obtain rfl : w=target := h
      exact hc.elim proper.1 proper.2
    simp [emp,projectedLength]
  | cons g gs ih =>
    let B' := insert (q g.out) B
    let A' := insert g.out A
    have tinc : ∀ w∈A', q w∈B' := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|h
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (inc _ h)
    have tail (D : Finset Nat) (hD : ∀ w∈D, w∈A' ∧ used target gs w ∧ (q w=0 ∨ q w=allM)) :
        projectedLength q B' gs + D.card ≤ gs.length :=
      ih A' B' D ht.2.2.2 hD tinc (Finset.mem_insert_of_mem zero) (Finset.mem_insert_of_mem one)
    have keep (w) (hw : w∈S) (unused : ¬g.uses w) :
        w∈A' ∧ used target gs w ∧ (q w=0 ∨ q w=allM) := by
      obtain ⟨av,hu,c⟩ := active w hw
      exact ⟨Finset.mem_insert_of_mem av,hu.resolve_left unused,c⟩
    have charge (w) (hw : w∈S) (usedNow : g.uses w) : q g.out ∈ B :=
      const_consumed op bd inc zero one ht.1 usedNow (active w hw).2.2
    change (if q g.out ∈ B then 0 else 1) + projectedLength q B' gs + S.card ≤ gs.length+1
    cases g with
    | un a z =>
      have bound := tail (S.erase a) (by
        intro w hw
        exact keep w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw))
      by_cases ha : a∈S
      · rw [if_pos (charge a ha rfl)]
        have hc := Finset.card_erase_add_one ha
        omega
      · rw [Finset.erase_eq_of_notMem ha] at bound
        split <;> omega
    | bi a b z =>
      let R := (S.erase a).erase b
      have rest : ∀ w∈R, w∈A' ∧ used target gs w ∧ (q w=0 ∨ q w=allM) := by
        intro w hw
        obtain ⟨hb,hw⟩ := Finset.mem_erase.mp hw
        obtain ⟨ha,hw⟩ := Finset.mem_erase.mp hw
        exact keep w hw (fun use => use.elim ha hb)
      have bound := tail R rest
      have ne : a≠b := ht.1.2.2.1
      by_cases ha : a∈S
      · rw [if_pos (charge a ha (Or.inl rfl))]
        have c1 := Finset.card_erase_add_one ha
        by_cases hb : b∈S
        · have c2 : R.card + 1 = (S.erase a).card :=
            Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm ne,hb⟩)
          have hc := constants_binary (op.bin a b z ht.1.2.2.2.1) (active a ha).2.2 (active b hb).2.2
          have fresh : z∉R := fun hz => ht.2.1 (active _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).1
          have both := tail (insert z R) (by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl|x
            · exact ⟨Finset.mem_insert_self ..,ht.2.2.1,hc⟩
            · exact rest w x)
          rw [Finset.card_insert_of_notMem fresh] at both
          omega
        · have e : R=S.erase a := Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h))
          rw [e] at bound
          omega
      · have e : R=S.erase b := by simp [R,Finset.erase_eq_of_notMem ha]
        rw [e] at bound
        by_cases hb : b∈S
        · rw [if_pos (charge b hb (Or.inr rfl))]
          have hc := Finset.card_erase_add_one hb
          omega
        · rw [Finset.erase_eq_of_notMem hb] at bound
          split <;> omega
end Core.Live

namespace Core.Live
theorem tight_from_used {target : Nat} (L : List Step) (A S : Finset Nat)
    (ht : tight target A L) (sub : S ⊆ A) (front : ∀ w∈A, used target L w → w∈S) :
    tight target S L := by
  induction L generalizing A S with
  | nil => exact front target ht rfl
  | cons g gs ih =>
    have hr := run_from_used (g::gs) A S (run_of_tight _ _ _ ht) front
    refine ⟨hr.1, fun h => ht.2.1 (sub h), ht.2.2.1,
      ih _ _ ht.2.2.2 (Finset.insert_subset_insert _ sub) ?_⟩
    intro w hw use
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (front _ hw (Or.inr use))

theorem restrict_many_frontier {q : Nat → Nat} (op : PreservesOps q) (bd : ∀ a, Bounded (q a))
    {target : Nat} (proper : q target ≠ 0 ∧ q target ≠ allM) (L : List Step) (A S B : Finset Nat)
    (tightA : tight target A L) (sub : S ⊆ A) (front : ∀ a∈A, used target L a → a∈S)
    (inc : ∀ w∈S, q w∈insert 0 (insert allM B)) (bounded : ∀ w∈B, Bounded w)
    (D : Finset Nat) (active : ∀ w∈D, w∈S ∧ used target L w ∧ (q w=0 ∨ q w=allM))
    :
    ∃ P, P.length + D.card ≤ L.length ∧ notCount P ≤ notCount L ∧ run (q target) B P := by
  have ht := tight_from_used L A S tightA sub front
  have runS := run_of_tight _ _ _ ht
  let B' := insert 0 (insert allM B)
  have z : 0∈B' := Finset.mem_insert_self ..
  have o : allM∈B' := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have short := pending_count op bd proper L S B' D ht active inc z o
  obtain ⟨P,hp,nt,hP⟩ := project_run_not op L S B' runS inc z o
  obtain ⟨T,ht,nT,tightT⟩ := tighten (q target) P B' hP
  have wide : ∀ a∈B', Bounded a := by
    intro a ha
    change a∈insert 0 (insert allM B) at ha
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact bounded_zero
    · exact bounded_allM
    · exact bounded a ha
  obtain ⟨u,v⟩ := tightUnusedConstants proper.1 proper.2 T B' wide tightT
  exact ⟨T,by omega,nT.trans nt,run_used_drop _ _ B allM v (run_used_drop _ _ _ 0 u (run_of_tight _ _ _ tightT))⟩
end Core.Live

namespace Core.Live

theorem coord_bounded (is : List Nat) (hl : is.length ≤ nP+nP) (w : Nat) :
    Bounded (coordinates is w) := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (coordinates is w &&& (2^(nP+nP)-1)).testBit k = _
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hk : k<nP+nP
  · simp [hk]
  · have e : is[k]? = none := List.getElem?_eq_none (by omega)
    simp [hk,coordinates_bit,e]

end Core.Live

namespace Core.Live
theorem extractForGateBound (k : ℕ) (inp : List ℕ) (hnd : inp.Nodup) (hinpB : ∀ u ∈ inp, Bounded u)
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

end Core.Live

namespace Table.Rect
open Core.Live Table.Live

def passes (cap t : Nat) (w : List Nat) : Bool :=
  decide (w.length+t≤cap+1) && cutFull (Nat.ble 1 t) w &&
  guarded_root (cap-1) t (cap+1-w.length-t) w

def excludes (cap nt : Nat) (basis : List Nat) : Bool :=
  basis.sublists.all fun w => (List.range (nt+1)).all fun t => !passes cap t w

theorem no_restricted {cap nt : Nat} {basis : List Nat} (pos : 0<cap) (distinct : basis.Nodup)
    (bnd : ∀ x∈basis, Bounded x) (miss : excludes cap nt basis = true)
    (P : List Step) (hr : run fullM basis.toFinset P) (hlen : P.length ≤ cap) (hn : notCount P ≤ nt) : False := by
  have hcap : cap-1+1=cap := by omega
  obtain ⟨w,t,hsub,card,count,cut,hit⟩ := extractForGateBound (cap-1) basis distinct bnd P hr (by omega)
  have e : cap-1+2=cap+1 := by omega
  rw [e] at card hit
  have h := List.all_eq_true.mp (List.all_eq_true.mp miss w (List.mem_sublists.mpr hsub)) t (List.mem_range.mpr (by omega))
  simp [passes,card,cut,hit] at h

end Table.Rect

namespace Table.FirstGate
open Core.Live

def possible (k t e : Nat) (ws : List Nat) : Prop :=
  guarded_node k t e ws=true ∧ ∃ A L, tight fullM A L ∧ L.length≤k ∧ notCount L=t ∧
    (∀ w, w∈ws ↔ w∈A ∧ used fullM L w)

theorem split (k e : Nat) (L : List Step) (av : Finset Nat) (ws : List Nat)
    (hav : ∀ w∈av, Bounded w) (ht : tight fullM av L) (hnorm : normal av L)
    (len : L.length≤k+1) (nd : ws.Nodup)
    (hm : ∀ v, v∈ws ↔ v∈av ∧ used fullM L v) (slack : e+ws.length+notCount L=k+2)
    (nogoal : isGoal ws=false) :
    (∃ v∈kidsBinRoot (Nat.ble 1 (notCount L)) e ws, possible k (notCount L) v.1 v.2) ∨
    (0<notCount L ∧ ∃ v∈kidsUnRoot (Nat.ble 1 (notCount L-1)) e ws, possible k (notCount L-1) v.1 v.2) := by
  have hwB : ∀ u∈ws, Bounded u := fun u hu => hav u ((hm u).mp hu).1
  cases L with
  | nil =>
    have eq := single_of nd ((hm fullM).mpr ⟨ht,rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [eq,isGoal_single] at nogoal
    contradiction
  | cons g gs =>
    have boundedG := run_bounded fullM (g::gs) av hav (run_of_tight _ _ _ ht) g (by simp)
    have next : ∀ w∈insert g.out av, Bounded w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact boundedG
      · exact hav w hw
    have tail (tl : List Nat) (cost : Nat) (hnd : (g.out::tl).Nodup)
        (mem : ∀ w,w∈g.out::tl ↔ w∈insert g.out av ∧ used fullM gs w)
        (fuel : cost+(g.out::tl).length+notCount gs=k+1) : possible k (notCount gs) cost (g.out::tl) := by
      have hl : gs.length≤k := by simpa using len
      refine ⟨guarded_node_complete k gs _ _ _ _ next ht.2.2.2 hnorm.2 hl hnd mem fuel (normal_head_ord hnorm.1 ht.2.2.2),insert g.out av,gs,ht.2.2.2,hl,rfl,mem⟩
    cases g with
    | bi a b z =>
      obtain ⟨ka,kb,hs,ha,hb,hz,keep⟩ := step_child_bi av a b z gs ws e k hav ht (by simpa using len) nd hm slack
      obtain ⟨c,⟨tl,rfl,hkn,hkm,hkl⟩,hc⟩ := kidsBinRoot_hit (Nat.ble 1 (notCount gs)) e ws a b z ka kb hwB
        boundedG nd ha hb ht.1.2.2.1 ht.1.2.2.2.1 ht.1.2.2.2.2 hz hs (fun tl h => (keep tl h).1)
      obtain ⟨_,hnd,hmem⟩ := keep tl hkm
      left
      simp only [notCount,Step.isNot,Nat.zero_add]
      exact ⟨_,hc,tail tl _ (hnd hkn) hmem (by simp only [List.length_cons,notCount,Step.isNot] at hkl slack ⊢; omega)⟩
    | un a z =>
      obtain ⟨ka,hs,ha,hz,keep⟩ := step_child_un av a z gs ws e k hav ht (by simpa using len) nd hm slack
      have hz' : z=negN a := ht.1.2.1
      subst z
      obtain ⟨c,⟨tl,rfl,hkn,hkm,hkl⟩,hc⟩ := kidsUnRoot_hit (Nat.ble 1 (notCount gs)) e ws a ka hwB nd ha
        ht.1.2.2 hz hs (fun tl h => (keep tl h).1)
      obtain ⟨_,hnd,hmem⟩ := keep tl hkm
      right
      have count : notCount (Step.un a (negN a)::gs)=notCount gs+1 := by simp [notCount,Step.isNot];omega
      rw [count]
      refine ⟨by omega,?_⟩
      simp only [Nat.add_sub_cancel]
      exact ⟨_,hc,tail tl _ (hnd hkn) hmem (by simp only [List.length_cons,notCount,Step.isNot] at hkl slack ⊢; omega)⟩

end Table.FirstGate

namespace Table.Rect
open Core.Live

def liveBasis (q : Nat → Nat) (ws : List Nat) : List Nat :=
  ((ws.map q).filter (fun x => decide (x≠0 ∧ x≠allM))).dedup

def flatSet (q : Nat → Nat) (ws : List Nat) : Finset Nat :=
  ws.toFinset.filter (fun w => q w=0 ∨ q w=allM)

def rectReject (ss : List Nat) (k nt : Nat) (ws : List Nat) : Bool :=
  let q := coordinates ss
  excludes (max 1 (k-(flatSet q ws).card)) nt (liveBasis q ws)

theorem rectReject_impossible (ss : List Nat) (sz : ss.length ≤ nP+nP)
    (all : coordinates ss allM=allM) (target : coordinates ss fullM=fullM)
    (k nt : Nat) (ws : List Nat) (neg : rectReject ss k nt ws=true)
    (A : Finset Nat) (L : List Step) (ht : tight fullM A L) (len : L.length≤k)
    (nts : notCount L≤nt) (hw : ∀ w, w∈ws ↔ w∈A ∧ used fullM L w) : False := by
  let q := coordinates ss
  let B := liveBasis q ws
  let D := flatSet q ws
  have proper : q fullM≠0 ∧ q fullM≠allM := by change coordinates ss fullM≠0 ∧ coordinates ss fullM≠allM; rw [target]; decide +kernel
  have bmem (u : Nat) : u∈B ↔ (∃ a∈ws, q a=u) ∧ u≠0 ∧ u≠allM := by simp [B,liveBasis]
  have inc : ∀ w∈ws.toFinset, q w∈insert 0 (insert allM B.toFinset) := by
    intro w h
    by_cases z : q w=0; exact z ▸ Finset.mem_insert_self ..
    by_cases o : q w=allM; exact o ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ((bmem _).mpr ⟨⟨w,List.mem_toFinset.mp h,rfl⟩,z,o⟩)))
  have bound : ∀ u∈B, Bounded u := by
    intro u h
    obtain ⟨v,_,rfl⟩ := ((bmem _).mp h).1
    exact coord_bounded _ sz _
  have act : ∀ w∈D, w∈ws.toFinset ∧ used fullM L w ∧ (q w=0 ∨ q w=allM) := by
    intro w h
    obtain ⟨mem,c⟩ := Finset.mem_filter.mp h
    exact ⟨mem,((hw _).mp (List.mem_toFinset.mp mem)).2,c⟩
  obtain ⟨P,hp,hn,hP⟩ := restrict_many_frontier (coordinates_ops _ all) (coord_bounded _ sz) proper
    L A ws.toFinset B.toFinset ht (fun w h => ((hw _).mp (List.mem_toFinset.mp h)).1)
    (fun w h hu => List.mem_toFinset.mpr ((hw _).mpr ⟨h,hu⟩)) inc (fun w h => bound w (List.mem_toFinset.mp h)) D act
  change run (coordinates ss fullM) B.toFinset P at hP
  rw [target] at hP
  have nodup : B.Nodup := List.nodup_dedup _
  exact no_restricted (cap:=max 1 (k-D.card)) (by omega) nodup bound neg P hP (by omega) (by omega)
end Table.Rect

namespace Table.FirstGate
open Core.Live Table.Rect

structure Selection where
  samples : List Nat
  sizeOK : samples.length≤nP+nP
  allOK : coordinates samples allM=allM
  targetOK : coordinates samples fullM=fullM

def rejectAt (rects : List Selection) (index k t : Nat) (v : Nat × List Nat) : Bool :=
  match index with
  | 0 => !guarded_node k t v.1 v.2
  | i+1 => match rects[i]? with
    | some r => rectReject r.samples k t v.2
    | none => false

theorem rejectAt_sound {rects i k t v} (h : rejectAt rects i k t v=true) : ¬possible k t v.1 v.2 := by
  obtain _|i := i
  · intro p
    simp [rejectAt,p.1] at h
  · unfold rejectAt at h
    cases g : rects[i]? with
    | none => simp [g] at h
    | some r =>
      simp [g] at h
      rintro ⟨_,A,L,ht,len,nt,act⟩
      exact rectReject_impossible _ r.sizeOK r.allOK r.targetOK k t _ h A L ht len (Nat.le_of_eq nt) act

def verifies (rects : List Selection) (k t : Nat) : List Nat → List (Nat × List Nat) → Bool
  | [], [] => true
  | i::is, v::vs => rejectAt rects i k t v && verifies rects k t is vs
  | _,_ => false

theorem verifies_sound {rects k t plan vs} (ok : verifies rects k t plan vs=true) :
    ∀ v∈vs, ¬possible k t v.1 v.2 := by
  induction vs generalizing plan with
  | nil => simp
  | cons v vs ih =>
    cases plan with
    | nil => contradiction
    | cons i is =>
      obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp ok
      intro w hw
      rcases List.mem_cons.mp hw with rfl|m
      · exact rejectAt_sound h
      · exact ih ok w m

theorem excludeFirst {k e t : Nat} {ws : List Nat} (rects : List Selection) (bin un : List Nat)
    (nog : isGoal ws=false) (nd : ws.Nodup) (slack : e+ws.length+t=k+2)
    (b : verifies rects k t bin (kidsBinRoot (Nat.ble 1 t) e ws)=true)
    (u : 0<t → verifies rects k (t-1) un (kidsUnRoot (Nat.ble 1 (t-1)) e ws)=true)
    (av : Finset Nat) (L : List Step) (hav : ∀ w∈av, Bounded w) (ht : tight fullM av L) (hn : normal av L)
    (hl : L.length ≤ k+1) (notEq : notCount L=t) (mem : ∀ v, v∈ws ↔ v∈av ∧ used fullM L v) : False := by
  subst t
  rcases split k e L av ws hav ht hn hl nd mem slack nog with ⟨v,hv,h⟩|⟨nz,v,hv,h⟩
  · exact verifies_sound b v hv h
  · exact verifies_sound (u nz) v hv h
end Table.FirstGate

namespace Table.FirstGate
open Core.Live

theorem verifies_append {r k t p q a b} (x : verifies r k t p a=true) (y : verifies r k t q b=true) :
    verifies r k t (p++q) (a++b)=true := by
  induction a generalizing p with
  | nil =>
    cases p with
    | nil => exact y
    | cons => contradiction
  | cons v vs ih =>
    cases p with
    | nil => contradiction
    | cons i is =>
      obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp x
      exact Bool.and_eq_true_iff.mpr ⟨h,ih rest⟩

theorem chain {r k t} (p : List Nat) (vs : List (Nat × List Nat)) (off n off' : Nat)
    (eq : off+n=off')
    (head : verifies r k t ((p.drop off).take n) ((vs.drop off).take n)=true)
    (tail : verifies r k t (p.drop off') (vs.drop off')=true) :
    verifies r k t (p.drop off) (vs.drop off)=true := by
  subst off'
  rw [← List.drop_drop, ← List.drop_drop] at tail
  simpa only [List.take_append_drop] using verifies_append head tail
def sampleCode (mask : Nat) : List Nat :=
  let indices := (List.range nP).filter mask.testBit
  let cycle := ((List.replicate nP indices).flatten).take nP
  cycle ++ cycle.map (nP+·)

end Table.FirstGate

namespace Table.FirstGate
open Core.Live

theorem guarded_rest_zero (k e : Nat) (ws : List Nat) (hg : isGoal ws=false)
    (hb : anyK (guarded_node k 0) (kidsBin false e ws)=false) :
    guarded_node (k+1) 0 e ws=false := by
  rw [guarded_node]
  split
  · change Bool.rec _ true (isGoal ws)=false
    rw [hg]
    exact hb
  · rfl

theorem guarded_rest_pos (k t e : Nat) (ws : List Nat) (hg : isGoal ws=false)
    (hb : anyK (guarded_node k (t+1)) (kidsBin true e ws)=false)
    (hu : anyK (guarded_node k t) (kidsUn (Nat.ble 1 t) e ws)=false) :
    guarded_node (k+1) (t+1) e ws=false := by
  rw [guarded_node]
  split
  · change Bool.rec _ true (isGoal ws)=false
    rw [hg]
    dsimp only
    have on : Nat.ble 1 (t+1)=true := Nat.ble_eq_true_of_le (by omega)
    rw [on,hb]
    exact hu
  · rfl

theorem verify_one {r k t p vs j e ws}
    (i : (List.drop j p).take 1=[0]) (v : (List.drop j vs).take 1=[(e,ws)])
    (h : guarded_node k t e ws=false) :
    verifies r k t ((List.drop j p).take 1) ((List.drop j vs).take 1)=true := by
  simp [i,v,verifies,rejectAt,h]
end Table.FirstGate

namespace Table.FirstGate
open Core.Live

def negativeRanges (f : Nat → List Nat → Bool) (xs : List (Nat × List Nat)) : List Nat → Nat → Prop
  | [],s => anyK f (xs.drop s)=false
  | n::ns,s => anyK f ((xs.drop s).take n)=false ∧ negativeRanges f xs ns (s+n)

theorem closeRanges (f : Nat → List Nat → Bool) (xs : List (Nat × List Nat)) (ns : List Nat) (s : Nat)
    (h : negativeRanges f xs ns s) : anyK f (xs.drop s)=false := by
  induction ns generalizing s with
  | nil => exact h
  | cons n ns ih => exact chainK f xs s n (s+n) rfl h.1 (ih _ h.2)

def positiveRanges (r : List Selection) (k t : Nat) (p : List Nat) (xs : List (Nat × List Nat)) : List Nat → Nat → Prop
  | [],s => verifies r k t (p.drop s) (xs.drop s)=true
  | n::ns,s => verifies r k t ((p.drop s).take n) ((xs.drop s).take n)=true ∧ positiveRanges r k t p xs ns (s+n)

theorem closePlan (r : List Selection) (k t : Nat) (p : List Nat) (xs : List (Nat × List Nat)) (ns : List Nat) (s : Nat)
    (h : positiveRanges r k t p xs ns s) : verifies r k t (p.drop s) (xs.drop s)=true := by
  induction ns generalizing s with
  | nil => exact h
  | cons n ns ih => exact chain p xs s n (s+n) rfl h.1 (ih _ h.2)

theorem oneNegative {f : Nat → List Nat → Bool} {xs : List (Nat × List Nat)} {j e ws}
    (h : (xs.drop j).take 1=[(e,ws)]) (v : f e ws=false) : anyK f ((xs.drop j).take 1)=false := by
  simp [h,anyK,v]
end Table.FirstGate

namespace Core.Live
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

end Core.Live

namespace Table.FirstGate
open Core.Live

theorem rootZero (k e : Nat) (ws : List Nat) (b : List Nat) (hg : isGoal ws=false)
    (hb : negativeRanges (guarded_node k 0) (kidsBinRoot false e ws) b 0) :
    guarded_root k 0 e ws=false :=
  guardedRoot_split_zero k e ws hg (closeRanges _ _ b 0 hb)

theorem rootSucc (k t e : Nat) (ws : List Nat) (b u : List Nat) (hg : isGoal ws=false)
    (hb : negativeRanges (guarded_node k (t+1)) (kidsBinRoot true e ws) b 0)
    (hu : negativeRanges (guarded_node k t) (kidsUnRoot (Nat.ble 1 t) e ws) u 0) :
    guarded_root k (t+1) e ws=false :=
  guardedRoot_split_pos k t e ws hg (closeRanges _ _ b 0 hb) (closeRanges _ _ u 0 hu)

end Table.FirstGate

namespace Table.FirstGate
open Core.Live

theorem nodeZero (k e : Nat) (ws : List Nat) (b : List Nat) (hg : isGoal ws=false)
    (hb : negativeRanges (guarded_node k 0) (kidsBin false e ws) b 0) : guarded_node (k+1) 0 e ws=false :=
  guarded_rest_zero k e ws hg (closeRanges _ _ b 0 hb)

theorem nodeSucc (k t e : Nat) (ws : List Nat) (b u : List Nat) (hg : isGoal ws=false)
    (hb : negativeRanges (guarded_node k (t+1)) (kidsBin true e ws) b 0)
    (hu : negativeRanges (guarded_node k t) (kidsUn (Nat.ble 1 t) e ws) u 0) :
    guarded_node (k+1) (t+1) e ws=false :=
  guarded_rest_pos k t e ws hg (closeRanges _ _ b 0 hb) (closeRanges _ _ u 0 hu)

theorem firstSucc (k t e : Nat) (ws : List Nat) (r : List Selection)
    (b u bWidths uWidths : List Nat) (hg : isGoal ws=false) (nd : ws.Nodup) (hs : e+ws.length+(t+1)=k+2)
    (hb : positiveRanges r k (t+1) b (kidsBinRoot true e ws) bWidths 0)
    (hu : positiveRanges r k t u (kidsUnRoot (Nat.ble 1 t) e ws) uWidths 0)
    (A : Finset Nat) (L : List Step) (hav : ∀ w∈A, Bounded w)
    (ht : tight fullM A L) (hn : normal A L) (hl : L.length≤k+1) (nt : notCount L=t+1)
    (hw : ∀ w,w∈ws ↔ w∈A ∧ used fullM L w) : False := by
  apply excludeFirst (t:=t+1) r b u hg nd hs _ _ A L hav ht hn hl nt hw
  · have on : Nat.ble 1 (t+1)=true := Nat.ble_eq_true_of_le (by omega)
    rw [on]
    exact closePlan _ _ _ _ _ _ 0 hb
  · intro _
    simp only [Nat.add_sub_cancel]
    exact closePlan _ _ _ _ _ _ 0 hu

theorem firstZero (k e : Nat) (ws : List Nat) (r : List Selection) (b widths : List Nat)
    (hg : isGoal ws=false) (nd : ws.Nodup) (hs : e+ws.length+0=k+2)
    (hb : positiveRanges r k 0 b (kidsBinRoot false e ws) widths 0)
    (A : Finset Nat) (L : List Step) (hav : ∀ w∈A, Bounded w)
    (ht : tight fullM A L) (hn : normal A L) (hl : L.length≤k+1) (nt : notCount L=0)
    (hw : ∀ w,w∈ws ↔ w∈A ∧ used fullM L w) : False :=
  excludeFirst (t:=0) r b [] hg nd hs (closePlan _ _ _ _ _ _ 0 hb) (by omega) A L hav ht hn hl nt hw
end Table.FirstGate

namespace Table.FirstGate
theorem checkedFalse {b : Bool} (proof : b=false := by decide +kernel) : b=false := proof
theorem checkedTrue {b : Bool} (proof : b=true := by decide +kernel) : b=true := proof
end Table.FirstGate

namespace Table.FirstGate
open Core.Live

def positiveIndices (mask : Nat) : List Nat :=
  let period := (List.range nP).filter mask.testBit
  let repeated := (List.replicate nP period).flatten
  (repeated ++ List.replicate nP 0).take nP

theorem positive_count (mask : Nat) : (positiveIndices mask).length=nP := by
  simp [positiveIndices,List.length_take]

theorem positive_index (mask i : Nat) (h : i∈positiveIndices mask) : i<nP := by
  have h' := List.mem_of_mem_take h
  rcases List.mem_append.mp h' with lhs|rhs
  · obtain ⟨l,hl,hi⟩ := List.mem_flatten.mp lhs
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp rhs
    decide

theorem coord_ones (is : List Nat) (w : Nat) (bw : ∀ i∈is,w.testBit i=true) :
    coordinates is w = 2^is.length-1 := by
  induction is with
  | nil => rfl
  | cons a as ih =>
    have first := bw a (by simp)
    have rest := ih (fun i h => bw i (by simp [h]))
    simp only [coordinates,first,rest,Nat.bit,List.length_cons,Nat.pow_succ]
    have pos : 0<2^as.length := Nat.two_pow_pos _
    change 2 * (2^as.length - 1) + 1 = 2^as.length * 2 - 1
    omega

theorem coord_target_tail (is : List Nat) (h : ∀ j : Nat, j ∈ is → nP ≤ j) : coordinates is fullM=0 := by
  induction is with
  | nil => rfl
  | cons a as ih =>
    have first : fullM.testBit a=false := by simp [fullM,Nat.testBit_two_pow_sub_one,Nat.not_lt.mpr (h a (by simp))]
    have rest := ih (fun i hi => h i (by simp [hi]))
    simp [coordinates,first,rest,Nat.bit]

theorem coord_append_zero (a b : List Nat) (w : Nat) (zero : coordinates b w=0) :
    coordinates (a++b) w=coordinates a w := by
  induction a with
  | nil => simpa [coordinates]
  | cons i is ih => simp only [List.cons_append,coordinates,ih]

def gridSelection (mask : Nat) : Selection :=
  let ix := positiveIndices mask
  let ss := ix ++ ix.map (nP+·)
  have length : ss.length=nP+nP := by simp [ss,ix,positive_count]
  have low : ∀ j∈ix, j<nP := fun j h => positive_index mask j h
  have high : ∀ j∈ix.map (nP+·), nP≤j ∧ j<nP+nP := by
    intro j h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have b := low v hv
    omega
  have ones : coordinates ss allM=allM := by
    rw [coord_ones, length]
    · rfl
    · intro j hj
      have b : j<nP+nP := by
        rcases List.mem_append.mp hj with h|h
        · have h1 := low j h; omega
        · exact (high _ h).2
      simp [allM,Nat.testBit_two_pow_sub_one,b]
  have goal : coordinates ss fullM=fullM := by
    change coordinates (ix++ix.map (nP+·)) fullM=fullM
    rw [coord_append_zero _ _ _ (coord_target_tail _ (fun j h => (high j h).1)),coord_ones]
    · change 2^(positiveIndices mask).length-1=fullM
      rw [positive_count]; rfl
    · intro j hj
      simp [fullM,Nat.testBit_two_pow_sub_one,low j hj]
  ⟨ss,Nat.le_of_eq length,ones,goal⟩
end Table.FirstGate

namespace Table.Words
open Core.Live Table.Live
def collectWords (xs : List Nat) := xs.foldl (fun n w => (n <<< 48) + w) 0
def gw0 : Nat := rw6 &&& rw0
def gw1 : Nat := rw5 &&& rw1
def gw2 : Nat := rw6 &&& rw1
def gw3 : Nat := rw5 &&& rw2
def gw4 : Nat := rw7 &&& rw2
def gw5 : Nat := rw8 &&& rw3
def gw6 : Nat := rw6 &&& rw4
def gw7 : Nat := rw5 &&& rw0
def gw8 : Nat := rw7 &&& rw1
def gw9 : Nat := rw1 ||| rw0
def gw10 : Nat := rw8 ||| rw0
def gw11 : Nat := rw8 ||| rw1
def gw12 : Nat := rw2 ||| rw0
def gw13 : Nat := rw8 ||| rw2
def gw14 : Nat := rw2 ||| rw1
def gw15 : Nat := rw5 ||| rw0
def gw16 : Nat := rw5 ||| rw1
def gw17 : Nat := rw5 ||| rw2
def gw18 : Nat := rw6 ||| rw0
def gw19 : Nat := rw6 ||| rw1
def gw20 : Nat := rw6 ||| rw2
def gw21 : Nat := rw6 ||| rw5
def gw22 : Nat := rw7 ||| rw0
def gw23 : Nat := rw7 ||| rw1
def gw24 : Nat := rw8 ||| rw7
def gw25 : Nat := rw7 ||| rw2
def gw26 : Nat := rw7 ||| rw5
def gw27 : Nat := rw7 ||| rw6
def gw28 : Nat := allM ^^^ rw9
def gw29 : Nat := rw5 ||| rw3
def gw30 : Nat := rw3 ||| rw0
def gw31 : Nat := rw7 ||| rw3
def gw32 : Nat := rw6 ||| rw3
def gw33 : Nat := rw8 ||| rw3
def gw34 : Nat := rw4 ||| rw0
def gw35 : Nat := rw4 ||| rw1
def gw36 : Nat := rw8 ||| rw4
def gw37 : Nat := rw4 ||| rw2
def gw38 : Nat := rw5 ||| rw4
def gw39 : Nat := rw6 ||| rw4
def gw40 : Nat := rw7 ||| rw4
def gw41 : Nat := rw9 ||| rw0
def gw42 : Nat := rw9 ||| rw1
def gw43 : Nat := rw9 ||| rw2
def gw44 : Nat := rw9 ||| rw6
def gw45 : Nat := allM ^^^ rw5
def gw46 : Nat := rw4 ||| rw3
def gw47 : Nat := rw9 ||| rw3
def gw48 : Nat := allM ^^^ rw1
def gw49 : Nat := allM ^^^ rw0
def gw50 : Nat := gw39 &&& gw9
def gw51 : Nat := gw42 &&& gw21
def gw52 : Nat := gw43 &&& gw26
def gw53 : Nat := gw35 &&& gw29
def gw54 : Nat := gw34 &&& gw32
def gw55 : Nat := gw37 &&& gw31
def gw56 : Nat := gw46 &&& gw13
def gw57 : Nat := gw38 &&& gw12
def gw58 : Nat := gw41 &&& gw27
def gw59 : Nat := gw44 &&& gw22
def gw60 : Nat := gw42 &&& gw27
def gw61 : Nat := gw45 &&& gw16
def gw62 : Nat := gw11 ||| gw10
def gw63 : Nat := allM ^^^ gw47
def gw64 : Nat := gw13 ||| gw12
def gw65 : Nat := gw14 ||| gw13
def gw66 : Nat := gw48 &&& gw16
def gw67 : Nat := gw15 ||| gw10
def gw68 : Nat := gw16 ||| gw11
def gw69 : Nat := gw17 ||| gw13
def gw70 : Nat := gw19 ||| gw11
def gw71 : Nat := gw21 ||| gw20
def gw72 : Nat := gw23 ||| gw22
def gw73 : Nat := gw24 ||| gw22
def gw74 : Nat := gw26 ||| gw22
def gw75 : Nat := gw31 ||| gw29
def gw76 : Nat := gw32 ||| gw31
def gw77 : Nat := gw36 ||| gw34
def gw78 : Nat := gw36 ||| gw35
def gw79 : Nat := gw37 ||| gw36
def gm0 : Nat := collectWords [20401717267]
def gm1 : Nat := collectWords [78385545289]
def gm2 : Nat := collectWords [3299709324289]
def gm3 : Nat := collectWords [16,35184372088961]
def gm4 : Nat := collectWords [16,35322889011329]
def gm5 : Nat := collectWords [48,175921860444549]
def gm6 : Nat := collectWords [52,446690230272]
def gm7 : Nat := collectWords [52,176373919547813]
def gm8 : Nat := collectWords [81,35184372089481]
def gm9 : Nat := collectWords [81,35881251799689]
def gm10 : Nat := collectWords [88,755937312768]
def gm11 : Nat := collectWords [89,35949973373641]
def gm12 : Nat := collectWords [400,3436078694400]
def gm13 : Nat := collectWords [400,35184372092033]
def gm14 : Nat := collectWords [77826,105553116889088]
def gm15 : Nat := collectWords [532480,130]
def gm16 : Nat := collectWords [536592,105553116266627]
def gm17 : Nat := collectWords [589824,154618822656]
def gm18 : Nat := collectWords [589842,154623541248]
def gm19 : Nat := collectWords [598016,156766306450]
def gm20 : Nat := collectWords [602130,105710961131667]
def gm21 : Nat := collectWords [1245222,9961472]
def gm22 : Nat := collectWords [1597440,390]
def gm23 : Nat := collectWords [1769472,463856467968]
def gm24 : Nat := collectWords [1798198,246761991668151]
def gm25 : Nat := collectWords [2424906,19398656]
def gm26 : Nat := collectWords [2662400,650]
def gm27 : Nat := collectWords [2666577,105553116267147]
def gm28 : Nat := collectWords [2949120,773094113280]
def gm29 : Nat := collectWords [2961498,106329455297235]
def gm30 : Nat := collectWords [2986075,35967153767129]
def gm31 : Nat := collectWords [2990080,783831532250]
def gm32 : Nat := collectWords [2994267,106338045493979]
def gm33 : Nat := collectWords [21037698,168296448]
def gm34 : Nat := collectWords [25698304,6274]
def gm35 : Nat := collectWords [25755648,6751688589312]
def gm36 : Nat := collectWords [29950866,7851439816704]
def gm37 : Nat := collectWords [29963154,113407777414291]
def gm38 : Nat := collectWords [56624832,0]
def gm39 : Nat := collectWords [141733920768,34603008]
def gm40 : Nat := collectWords [142405009408,34766848]
def gm41 : Nat := collectWords [171798692000,0]
def gm42 : Nat := collectWords [172469780640,175921860444160]
def gm43 : Nat := collectWords [176093659300,42991616]
def gm44 : Nat := collectWords [176764747940,175921903599616]
def gm45 : Nat := collectWords [275414777856,2052]
def gm46 : Nat := collectWords [279172874240,2233382993920]
def gm47 : Nat := collectWords [279709745152,2237677963300]
def gm48 : Nat := collectWords [326954385408,2436]
def gm49 : Nat := collectWords [330712481792,2645699854336]
def gm50 : Nat := collectWords [412987949056,3077]
def gm51 : Nat := collectWords [416611827712,3332996333568]
def gm52 : Nat := collectWords [417282916352,3338365209637]
def gm53 : Nat := collectWords [463856468400,0]
def gm54 : Nat := collectWords [464527557040,175921860447621]
def gm55 : Nat := collectWords [468151435700,3745211482112]
def gm56 : Nat := collectWords [468151435700,3745325776896]
def gm57 : Nat := collectWords [468822524340,179672555097509]
def gm58 : Nat := collectWords [584133378048,0]
def gm59 : Nat := collectWords [584938708992,0]
def gm60 : Nat := collectWords [590576025600,0]
def gm61 : Nat := collectWords [693637218304,169345024]
def gm62 : Nat := collectWords [721576526496,0]
def gm63 : Nat := collectWords [728019174054,177733632]
def gm64 : Nat := collectWords [728958726822,246290782584832]
def gm65 : Nat := collectWords [825439027200,6150]
def gm66 : Nat := collectWords [831076171776,6648609374208]
def gm67 : Nat := collectWords [876200067072,0]
def gm68 : Nat := collectWords [877005398016,6534]
def gm69 : Nat := collectWords [882642714624,7060926234624]
def gm70 : Nat := collectWords [968515125248,7748357455872]
def gm71 : Nat := collectWords [969454649344,7755873885239]
def gm72 : Nat := collectWords [1014551806896,246290604629383]
def gm73 : Nat := collectWords [1020085863350,8160686899200]
def gm74 : Nat := collectWords [1020994257846,254458807950775]
def gm75 : Nat := collectWords [1021025416118,254458807950775]
def gm76 : Nat := collectWords [1249835483136,305135616]
def gm77 : Nat := collectWords [1340029797600,0]
def gm78 : Nat := collectWords [1376000147456,10252]
def gm79 : Nat := collectWords [1387274436608,11098195492864]
def gm80 : Nat := collectWords [1388885049344,11111080405100]
def gm81 : Nat := collectWords [1524713390080,12198079365120]
def gm82 : Nat := collectWords [1526458220544,12212038446189]
def gm83 : Nat := collectWords [1633832404465,175921860456333]
def gm84 : Nat := collectWords [1644972475900,13160181399552]
def gm85 : Nat := collectWords [1646717306365,189096000925677]
def gm86 : Nat := collectWords [1752400134144,0]
def gm87 : Nat := collectWords [1904876127982,465043456]
def gm88 : Nat := collectWords [2046345928704,15246]
def gm89 : Nat := collectWords [2059499667456,16475494547456]
def gm90 : Nat := collectWords [264,39582418602049,35184372088832]
def gm91 : Nat := collectWords [408,3264,0]
def gm92 : Nat := collectWords [66050,4398046511120,35184372088961]
def gm93 : Nat := collectWords [1638450,400,0]
def gm94 : Nat := collectWords [8393472,39582418599936,16393]
def gm95 : Nat := collectWords [8716554,2128,0]
def gm96 : Nat := collectWords [8720384,0,17032]
def gm97 : Nat := collectWords [8721162,39582418602065,35184372105865]
def gm98 : Nat := collectWords [8749056,0,18348100288512]
def gm99 : Nat := collectWords [13635584,0,26632]
def gm100 : Nat := collectWords [13664256,0,28656021798912]
def gm101 : Nat := collectWords [2415992832,589824,154618822656]
def gm102 : Nat := collectWords [2466326018,83562884313106,105710961131667]
def gm103 : Nat := collectWords [103115916288,0,6146]
def gm104 : Nat := collectWords [103350804480,0,6614249635840]
def gm105 : Nat := collectWords [105229910016,25690112,0]
def gm106 : Nat := collectWords [120581531248,83562883710976,7717217999891]
def gm107 : Nat := collectWords [275054072832,0,16394]
def gm108 : Nat := collectWords [276228513792,0,17678085390336]
def gm109 : Nat := collectWords [276413069057,118747255799808,17690436419675]
def gm110 : Nat := collectWords [278560618243,118747323807771,123380995834075]
def gm111 : Nat := collectWords [283635613696,69246976,0]
def gm112 : Nat := collectWords [284810018816,69533696,0]
def gm113 : Nat := collectWords [285624041472,69730304,0]
def gm114 : Nat := collectWords [285791818752,69771264,17034]
def gm115 : Nat := collectWords [286966259712,70057984,18365280157696]
def gm116 : Nat := collectWords [287150814987,118747325904987,123930768408576]
def gm117 : Nat := collectWords [287150814987,118747325904987,123930768425691]
def gm118 : Nat := collectWords [489626271744,119537664,0]
def gm119 : Nat := collectWords [527491768320,128778240,33758442946560]
def gm120 : Nat := collectWords [19791209318400,0,38654705700]
def gm121 : Nat := collectWords [143486267424772,21990232555552,175921860444160]
def gm122 : Nat := collectWords [144040418869248,1073152,0]
def gm123 : Nat := collectWords [158329674399748,140737488355364,9437184]
def gm124 : Nat := collectWords [167130867695616,1245184,0]
def gm125 : Nat := collectWords [213305255987200,0,388]
def gm126 : Nat := collectWords [213855011801606,21990232555568,175921860444549]
def gm127 : Nat := collectWords [214411310730240,1597440,390]
def gm128 : Nat := collectWords [228698418790400,0,446676598784]
def gm129 : Nat := collectWords [231447197862406,162727720910900,176373919547813]
def gm130 : Nat := collectWords [237494511820800,1769472,463856467968]
def gm131 : Nat := collectWords [237501759578112,1769472,463856467968]
def gm132 : Nat := collectWords [241350167719430,241892559908918,246761991668151]
def gm133 : Nat := collectWords [2,17592186044432,140879222276096,34603008]
def gm134 : Nat := collectWords [2,20340965113872,162870125920256,34766848]
def gm135 : Nat := collectWords [2,140737488355348,171798692000,0]
def gm136 : Nat := collectWords [2,143486267424788,22162702336160,175921860444160]
def gm137 : Nat := collectWords [2,158329674399764,140913582014628,42991616]
def gm138 : Nat := collectWords [4,2199024306176,275414777856,2052]
def gm139 : Nat := collectWords [4,17592187109376,279172874240,2233382993920]
def gm140 : Nat := collectWords [4,19791210366976,279709745152,2237677963300]
def gm141 : Nat := collectWords [4,213305257035776,326954385408,2436]
def gm142 : Nat := collectWords [4,228698419838976,330712481792,2645699854336]
def gm143 : Nat := collectWords [6,2748780644912,22403220504576,3077]
def gm144 : Nat := collectWords [6,20340966705712,163145003827200,3338365209637]
def gm145 : Nat := collectWords [6,211106234302464,463856468400,0]
def gm146 : Nat := collectWords [6,211106234302518,463856468400,0]
def gm147 : Nat := collectWords [6,213855013374518,22454760112560,175921860447621]
def gm148 : Nat := collectWords [8,140810502799360,584133378048,0]
def gm149 : Nat := collectWords [8,144109138345984,584938708992,0]
def gm150 : Nat := collectWords [8,167199587172352,590576025600,0]
def gm151 : Nat := collectWords [10,26474983718992,211799869751296,169345024]
def gm152 : Nat := collectWords [10,167216767041620,211834251707046,177733632]
def gm153 : Nat := collectWords [12,3401714761728,825439027200,6150]
def gm154 : Nat := collectWords [12,3401717910528,825439027200,6150]
def gm155 : Nat := collectWords [12,26492166758400,831076171776,6648609374208]
def gm156 : Nat := collectWords [12,211215757541376,876200067072,0]
def gm157 : Nat := collectWords [12,214514393091072,877005398016,6534]
def gm158 : Nat := collectWords [12,237604841938944,882642714624,7060926234624]
def gm159 : Nat := collectWords [14,30357755293296,242862012760064,7755873885239]
def gm160 : Nat := collectWords [14,237622022332534,212126318396342,8160686899200]
def gm161 : Nat := collectWords [32,6597078161408,0,16396]
def gm162 : Nat := collectWords [32,52776566571008,0,17695265259520]
def gm163 : Nat := collectWords [32,59923392158465,197912092999680,17709764362349]
def gm164 : Nat := collectWords [33,140737488355596,2144,0]
def gm165 : Nat := collectWords [33,141025251164160,70254592,0]
def gm166 : Nat := collectWords [33,214694787222528,70803456,17286]
def gm167 : Nat := collectWords [33,218253066967822,57174604646513,175921860461453]
def gm168 : Nat := collectWords [33,219092967955456,70836224,17294]
def gm169 : Nat := collectWords [33,272970681933824,71237632,18674517803008]
def gm170 : Nat := collectWords [33,281217270808335,277077001500799,264981798944768]
def gm171 : Nat := collectWords [33,281217270808335,277077001500799,264981798962175]
def gm172 : Nat := collectWords [50,52776558133649,144186347094016,842006528]
def gm173 : Nat := collectWords [52,6597083404288,3575023403008,26636]
def gm174 : Nat := collectWords [52,52776571813888,3586297692160,28690381537280]
def gm175 : Nat := collectWords [54,7146839743408,60887201218560,27661]
def gm176 : Nat := collectWords [54,59923397925809,201637574475776,29803851836525]
def gm177 : Nat := collectWords [55,211106247147966,3831110831600,0]
def gm178 : Nat := collectWords [55,218253072735166,61007460306417,175921860472717]
def gm179 : Nat := collectWords [55,271029630917567,201757833563645,206687784955885]
def gm180 : Nat := collectWords [55,271029630917567,201757833563645,206688723857389]
def gm181 : Nat := collectWords [57,141231409594368,3951490498560,0]
def gm182 : Nat := collectWords [57,148928225869824,3953369604096,0]
def gm183 : Nat := collectWords [58,62072746410449,215106994569216,976748544]
def gm184 : Nat := collectWords [60,8212228086784,4125047652352,30734]
def gm185 : Nat := collectWords [60,62089942065152,4138200989696,33105607917568]
def gm186 : Nat := collectWords [60,69786758347776,4140080037888,33120640333950]
def gm187 : Nat := collectWords [61,211636677181440,4243557187584,0]
def gm188 : Nat := collectWords [61,219333493464064,4245436293120,31630]
def gm189 : Nat := collectWords [61,273211207442432,4258590031872,34067680591872]
def gm190 : Nat := collectWords [62,70353711333361,281354583408640,34222270053503]
def gm191 : Nat := collectWords [63,211653857575422,4381000339440,0]
def gm192 : Nat := collectWords [63,273228387836415,211106366689278,35168265437184]
def gm193 : Nat := collectWords [63,273228387836415,215502265716734,35168265437184]
def gm194 : Nat := collectWords [63,281474976710655,277077064417279,281474976710655]
end Table.Words

namespace Table.FirstGate
open Core.Live Table.Rect

theorem verifies_projected {r : List Selection} {k t i j e : Nat} {p : List Nat} {vs : List (Nat × List Nat)}
    {ws bs : List Nat} {sel : Selection} {cap : Nat}
    (pm : (p.drop j).take 1=[i+1]) (vm : (vs.drop j).take 1=[(e,ws)]) (pick : r[i]?=some sel)
    (basis : liveBasis (coordinates sel.samples) ws=bs)
    (budget : max 1 (k-(flatSet (coordinates sel.samples) ws).card)=cap)
    (ex : excludes cap t bs=true) :
    verifies r k t ((p.drop j).take 1) ((vs.drop j).take 1)=true := by
  rw [pm,vm]
  simpa [verifies,rejectAt,pick,rectReject,basis,budget] using ex

theorem rectangle_lower (r : Selection) {k t cap : Nat} {ws bs : List Nat}
    (basis : liveBasis (coordinates r.samples) ws=bs)
    (budget : max 1 (k-(flatSet (coordinates r.samples) ws).card)=cap)
    (ex : excludes cap t bs=true) (A : Finset Nat) (L : List Step)
    (ht : tight fullM A L) (len : L.length≤k) (nt : notCount L≤t)
    (hw : ∀ w,w∈ws ↔ w∈A ∧ used fullM L w) : False := by
  apply rectReject_impossible r.samples r.sizeOK r.allOK r.targetOK k t ws _ A L ht len nt hw
  simpa [rectReject,basis,budget] using ex

theorem excludes_by_roots (cap nt : Nat) (basis : List Nat) (cases : List (List Nat × Nat))
    (cover : ∀ w∈basis.sublists, ∀ t∈List.range (nt+1),
      (decide (w.length+t≤cap+1) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈cases)
    (reject : ∀ x∈cases, guarded_root (cap-1) x.2 (cap+1-x.1.length-x.2) x.1=false) :
    excludes cap nt basis=true := by
  apply List.all_eq_true.mpr
  intro w hw
  apply List.all_eq_true.mpr
  intro t ht
  cases test : passes cap t w with
  | false => rfl
  | true =>
    obtain ⟨c,h⟩ := Bool.and_eq_true_iff.mp test
    have nh := reject (w,t) (cover w hw t ht c)
    change guarded_root (cap-1) t (cap+1-w.length-t) w=false at nh
    rw [nh] at h
    contradiction

end Table.FirstGate

namespace Restrict0
open Core.Live
def v1 : ℕ := 0xe01c0380700e01c0380700e01c0380700e01c0000001fffff80000000000000000003fffff
def v2 : ℕ := 0x700e01c0380700e01c0380700e01c0380700e007ffffe0000000000000000000fffffc00000
def v3 : ℕ := 0x80f01e03c0780f01e03c0780f01e03c0780f03f80000000000000000000007ff00000000000
def v4 : ℕ := wireValue0
def v5 : ℕ := 0x801002004008010020040080100200400801000000ffe003ff800000003ff800001ffc007ff
def v6 : ℕ := 0x102204408811022044088110220440881102200000001ffc00000001ffc00000000003ff800
def v7 : ℕ := 0x240480901202404809012024048090120240407ff00000000000ffe00000000ffe00000000
def v8 : ℕ := 0x2404809012024048090120240480901202404bf800000000007ff000000007ff00000000000
def v9 : ℕ := 0x4989312624c4989312624c4989312624c498900000000000000000000000000000000000000
def basis : List ℕ := [v1, v2, v3, v4, v5, v6, v7, v8, v9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bd : ∀ w ∈ basis, Bounded w := by
  intro w hw
  simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Bounded <;> decide +kernel
end Restrict0

namespace Bridge0
open Core.Live
def samples : List Nat := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 79, 80, 81, 82, 83, 84, 85, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 229, 230, 231, 232, 233, 234, 235]
def project := coordinates samples
def inputs : List Nat := [Table.Live.rw0, Table.Live.rw1, Table.Live.rw2, Table.Live.rw3, Table.Live.rw4, Table.Live.rw5, Table.Live.rw6, Table.Live.rw7, Table.Live.rw8, Table.Live.rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask_all : project allM=allM := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask_target : project fullM=fullM := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_0 : project Table.Live.rw0=0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_1 : project Table.Live.rw1=Restrict0.v1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_2 : project Table.Live.rw2=Restrict0.v2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_3 : project Table.Live.rw3=Restrict0.v3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_4 : project Table.Live.rw4=Restrict0.v4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_5 : project Table.Live.rw5=Restrict0.v5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_6 : project Table.Live.rw6=Restrict0.v6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_7 : project Table.Live.rw7=Restrict0.v7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_8 : project Table.Live.rw8=Restrict0.v8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coord_9 : project Table.Live.rw9=Restrict0.v9 := by decide +kernel
end Bridge0

namespace Table.FirstGate
open Core.Live
theorem negativeEnd {f : Nat → List Nat → Bool} {xs : List (Nat × List Nat)} {s : Nat} (h : anyK f (xs.drop s)=false := by decide +kernel) : negativeRanges f xs [] s := h
theorem negativeBlock2 {f : Nat → List Nat → Bool} {xs : List (Nat × List Nat)} {s : Nat} {w1 w2 : Nat} {tail : List Nat}
    (rest : negativeRanges f xs tail ((s+w1)+w2))
    (h0 : anyK f ((xs.drop s).take w1)=false := by decide +kernel)
    (h1 : anyK f ((xs.drop (s+w1)).take w2)=false := by decide +kernel)
    : negativeRanges f xs (w1::w2::tail) s :=
  ⟨h0,h1,rest⟩
theorem negativeBlock4 {f : Nat → List Nat → Bool} {xs : List (Nat × List Nat)} {s : Nat} {w1 w2 w3 w4 : Nat} {tail : List Nat}
    (rest : negativeRanges f xs tail ((((s+w1)+w2)+w3)+w4))
    (h0 : anyK f ((xs.drop s).take w1)=false := by decide +kernel)
    (h1 : anyK f ((xs.drop (s+w1)).take w2)=false := by decide +kernel)
    (h2 : anyK f ((xs.drop ((s+w1)+w2)).take w3)=false := by decide +kernel)
    (h3 : anyK f ((xs.drop (((s+w1)+w2)+w3)).take w4)=false := by decide +kernel)
    : negativeRanges f xs (w1::w2::w3::w4::tail) s :=
  ⟨h0,h1,h2,h3,rest⟩
theorem negativeBlock8 {f : Nat → List Nat → Bool} {xs : List (Nat × List Nat)} {s : Nat} {w1 w2 w3 w4 w5 w6 w7 w8 : Nat} {tail : List Nat}
    (rest : negativeRanges f xs tail ((((((((s+w1)+w2)+w3)+w4)+w5)+w6)+w7)+w8))
    (h0 : anyK f ((xs.drop s).take w1)=false := by decide +kernel)
    (h1 : anyK f ((xs.drop (s+w1)).take w2)=false := by decide +kernel)
    (h2 : anyK f ((xs.drop ((s+w1)+w2)).take w3)=false := by decide +kernel)
    (h3 : anyK f ((xs.drop (((s+w1)+w2)+w3)).take w4)=false := by decide +kernel)
    (h4 : anyK f ((xs.drop ((((s+w1)+w2)+w3)+w4)).take w5)=false := by decide +kernel)
    (h5 : anyK f ((xs.drop (((((s+w1)+w2)+w3)+w4)+w5)).take w6)=false := by decide +kernel)
    (h6 : anyK f ((xs.drop ((((((s+w1)+w2)+w3)+w4)+w5)+w6)).take w7)=false := by decide +kernel)
    (h7 : anyK f ((xs.drop (((((((s+w1)+w2)+w3)+w4)+w5)+w6)+w7)).take w8)=false := by decide +kernel)
    : negativeRanges f xs (w1::w2::w3::w4::w5::w6::w7::w8::tail) s :=
  ⟨h0,h1,h2,h3,h4,h5,h6,h7,rest⟩
theorem positiveEnd {r : List Selection} {k t : Nat} {plan : List Nat} {xs : List (Nat × List Nat)} {s : Nat} (h : verifies r k t (plan.drop s) (xs.drop s)=true := by decide +kernel) : positiveRanges r k t plan xs [] s := h
theorem positiveBlock2 {r : List Selection} {k t : Nat} {plan : List Nat} {xs : List (Nat × List Nat)} {s : Nat} {w1 w2 : Nat} {tail : List Nat}
    (rest : positiveRanges r k t plan xs tail ((s+w1)+w2))
    (h0 : verifies r k t ((plan.drop s).take w1) ((xs.drop s).take w1)=true := by decide +kernel)
    (h1 : verifies r k t ((plan.drop (s+w1)).take w2) ((xs.drop (s+w1)).take w2)=true := by decide +kernel)
    : positiveRanges r k t plan xs (w1::w2::tail) s :=
  ⟨h0,h1,rest⟩
theorem positiveBlock4 {r : List Selection} {k t : Nat} {plan : List Nat} {xs : List (Nat × List Nat)} {s : Nat} {w1 w2 w3 w4 : Nat} {tail : List Nat}
    (rest : positiveRanges r k t plan xs tail ((((s+w1)+w2)+w3)+w4))
    (h0 : verifies r k t ((plan.drop s).take w1) ((xs.drop s).take w1)=true := by decide +kernel)
    (h1 : verifies r k t ((plan.drop (s+w1)).take w2) ((xs.drop (s+w1)).take w2)=true := by decide +kernel)
    (h2 : verifies r k t ((plan.drop ((s+w1)+w2)).take w3) ((xs.drop ((s+w1)+w2)).take w3)=true := by decide +kernel)
    (h3 : verifies r k t ((plan.drop (((s+w1)+w2)+w3)).take w4) ((xs.drop (((s+w1)+w2)+w3)).take w4)=true := by decide +kernel)
    : positiveRanges r k t plan xs (w1::w2::w3::w4::tail) s :=
  ⟨h0,h1,h2,h3,rest⟩
theorem positiveBlock8 {r : List Selection} {k t : Nat} {plan : List Nat} {xs : List (Nat × List Nat)} {s : Nat} {w1 w2 w3 w4 w5 w6 w7 w8 : Nat} {tail : List Nat}
    (rest : positiveRanges r k t plan xs tail ((((((((s+w1)+w2)+w3)+w4)+w5)+w6)+w7)+w8))
    (h0 : verifies r k t ((plan.drop s).take w1) ((xs.drop s).take w1)=true := by decide +kernel)
    (h1 : verifies r k t ((plan.drop (s+w1)).take w2) ((xs.drop (s+w1)).take w2)=true := by decide +kernel)
    (h2 : verifies r k t ((plan.drop ((s+w1)+w2)).take w3) ((xs.drop ((s+w1)+w2)).take w3)=true := by decide +kernel)
    (h3 : verifies r k t ((plan.drop (((s+w1)+w2)+w3)).take w4) ((xs.drop (((s+w1)+w2)+w3)).take w4)=true := by decide +kernel)
    (h4 : verifies r k t ((plan.drop ((((s+w1)+w2)+w3)+w4)).take w5) ((xs.drop ((((s+w1)+w2)+w3)+w4)).take w5)=true := by decide +kernel)
    (h5 : verifies r k t ((plan.drop (((((s+w1)+w2)+w3)+w4)+w5)).take w6) ((xs.drop (((((s+w1)+w2)+w3)+w4)+w5)).take w6)=true := by decide +kernel)
    (h6 : verifies r k t ((plan.drop ((((((s+w1)+w2)+w3)+w4)+w5)+w6)).take w7) ((xs.drop ((((((s+w1)+w2)+w3)+w4)+w5)+w6)).take w7)=true := by decide +kernel)
    (h7 : verifies r k t ((plan.drop (((((((s+w1)+w2)+w3)+w4)+w5)+w6)+w7)).take w8) ((xs.drop (((((((s+w1)+w2)+w3)+w4)+w5)+w6)+w7)).take w8)=true := by decide +kernel)
    : positiveRanges r k t plan xs (w1::w2::w3::w4::w5::w6::w7::w8::tail) s :=
  ⟨h0,h1,h2,h3,h4,h5,h6,h7,rest⟩
end Table.FirstGate

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_1 : guarded_root 10 2 2 ws_1 = false := rootSucc 10 1 2 ws_1 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4] [4,4,4,4] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd)))⟩)
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Projection0
open Table.FirstGate Core.Live Table.Live
def avail : List Nat := [Restrict0.v1, Restrict0.v2, Restrict0.v3, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v8]
def w0 : List Nat := [Restrict0.v1, Restrict0.v2, Restrict0.v3, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss0 : guarded_root 9 1 3 w0=false := rootSucc 9 0 3 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1] [] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeEnd)
def allowed : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ w ∈ avail.sublists, ∀ t ∈ List.range 2, (decide (w.length+t≤11) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈allowed := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bd : ∀ w ∈ avail, Bounded w := by
  intro w h
  apply Restrict0.bd
  exact (show avail.Sublist Restrict0.basis by decide).subset h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude (P : List Step) (hr : run fullM avail.toFinset P) (len : P.length≤10) (hn : notCount P≤1) : False := by
  obtain ⟨w,t,sub,num,ct,cut,hit⟩ := extractForGateBound 9 avail (by decide) bd P hr len
  have h := cover w (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega)) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true num,cut⟩)
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  · have eq : 9+2-w0.length-1=3 := by decide
    rw [eq,miss0] at hit
    contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (hr : tight fullM Bridge0.inputs.toFinset L) (lim : L.length≤11) (nt : notCount L≤1)
    (hw : ∀ w, w∈ws_0 ↔ w∈Bridge0.inputs.toFinset ∧ used fullM L w) : False := by
  have proper : Bridge0.project fullM≠0 ∧ Bridge0.project fullM≠allM := by rw [Bridge0.mask_target]; decide +kernel
  have incl : ∀ a∈ws_0.toFinset, Bridge0.project a ∈ insert 0 (insert allM avail.toFinset) := by
    intro a ha
    simp only [List.mem_toFinset,ws_0,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [avail,Bridge0.coord_0, Bridge0.coord_1, Bridge0.coord_2, Bridge0.coord_3, Bridge0.coord_5, Bridge0.coord_6, Bridge0.coord_7, Bridge0.coord_8]
  have act : ∀ w∈({rw0} : Finset Nat), w∈ws_0.toFinset ∧ used fullM L w ∧ (Bridge0.project w=0 ∨ Bridge0.project w=allM) := by
    intro w h
    obtain rfl := Finset.mem_singleton.mp h
    have mem : rw0∈ws_0 := by decide
    exact ⟨List.mem_toFinset.mpr mem,((hw _).mp mem).2,Or.inl Bridge0.coord_0⟩
  obtain ⟨P,hp,hnot,hP⟩ := restrict_many_frontier (coordinates_ops _ Bridge0.mask_all) (coord_bounded _ (by decide +kernel)) proper L _ ws_0.toFinset avail.toFinset hr
    (fun w h => ((hw _).mp (List.mem_toFinset.mp h)).1) (fun w h hu => List.mem_toFinset.mpr ((hw w).mpr ⟨h,hu⟩)) incl
    (fun w h => bd w (List.mem_toFinset.mp h)) ({rw0} : Finset Nat) act
  change run (Bridge0.project fullM) avail.toFinset P at hP
  rw [Bridge0.mask_target] at hP
  have hcard : ({rw0} : Finset Nat).card=1 := by decide
  rw [hcard] at hp
  exact exclude P hP (by omega) (by omega)
end Table.Projection0

namespace Table.CompactRect109
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue1
def basis : List Nat := [wireValue2,wireValue3,wireValue4,wireValue5]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_109 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect109

namespace Table.CompactRect110
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue1
def basis : List Nat := [wireValue2,wireValue3,wireValue4,wireValue5]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_110 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect110

namespace Table.CompactRect119
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection 0x6d280001b4a36946d28da5
def basis : List Nat := [0x60c183060c183060c183060c183060c183060c7f0000000fe0000001fc0000003f80000007f,0x81020408102040810204081020408102040813800003fff000007ffe00000fffc00001fff80,0x60c183060c183060c183060c183060c1830600001fc0000003f80000007f0000000fe00000,0x2850a142850a142850a142850a142850a142878001fc07f0003f80fe0007f01fc000fe03f80,0x122448912244891224489122448912244891207f0003f80fe0007f01fc000fe03f8001fc07f,0xc58b162c58b162c58b162c58b162c58b162c5800fe0000001fc0000003f80000007f0000000]
theorem miss : excludes 8 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_119 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect119

namespace Table.CompactRect28
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection 0xa9815302a600000a980000
def basis : List Nat := [wireValue6,wireValue7,wireValue8,wireValue9]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_28 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect28

namespace Table.CompactRect29
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection 0xa9815302a600000a980000
def basis : List Nat := [wireValue6,wireValue7,wireValue8,wireValue9]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_29 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect29

namespace Table.CompactRect32
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue1
def basis : List Nat := [wireValue10,wireValue3,wireValue11,wireValue4]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_32 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect32

namespace Table.CompactRect33
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue1
def basis : List Nat := [wireValue10,wireValue3,wireValue11,wireValue4]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_33 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect33

namespace Table.CompactRect36
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue12
def basis : List Nat := [wireValue2,wireValue3,wireValue13,wireValue14]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_36 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect36

namespace Table.CompactRect37
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue12
def basis : List Nat := [wireValue2,wireValue3,wireValue13,wireValue14]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_37 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect37

namespace Table.CompactRect40
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue15
def basis : List Nat := [wireValue2,wireValue3,wireValue13,wireValue14]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_40 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect40

namespace Table.CompactRect41
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue15
def basis : List Nat := [wireValue2,wireValue3,wireValue13,wireValue14]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_41 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect41

namespace Table.CompactRect44
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection 0xed81db03b6076c0ed80000
def basis : List Nat := [0x60c183060c183060c183060c183060c183060fff000007ffe00000fffc00001fff800003fff,0x83060c183060c183060c183060c183060c18300001fff800003fff000007ffe00000fffc000,0x1c3870e1c3870e1c3870e1c3870e1c3870e1c000fe0000001fc0000003f80000007f0000000,0x40810204081020408102040810204081020407f0003f80fe0007f01fc000fe03f8001fc07f,0x8912244891224489122448912244891224489380000007f0000000fe0000001fc0000003f80,0x3060c183060c183060c183060c183060c183040001fc0000003f80000007f0000000fe00000]
theorem miss : excludes 8 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_44 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect44

namespace Table.CompactRect47
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue16
def basis : List Nat := [wireValue17,wireValue18,wireValue19,wireValue13,wireValue5]
theorem miss : excludes 8 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_47 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect47

namespace Table.CompactRect48
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue16
def basis : List Nat := [wireValue17,wireValue18,wireValue19,wireValue13,wireValue5]
theorem miss : excludes 8 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_48 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect48

namespace Table.CompactRect51
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue12
def basis : List Nat := [wireValue10,wireValue2,wireValue13,wireValue5]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_51 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect51

namespace Table.CompactRect52
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue12
def basis : List Nat := [wireValue10,wireValue2,wireValue13,wireValue5]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_52 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect52

namespace Table.CompactRect60
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue12
def basis : List Nat := [wireValue2,wireValue3,wireValue13,wireValue5]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_60 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect60

namespace Table.CompactRect63
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue15
def basis : List Nat := [wireValue2,wireValue3,wireValue13,wireValue5]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_63 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect63

namespace Table.CompactRect64
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue15
def basis : List Nat := [wireValue2,wireValue3,wireValue13,wireValue5]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_64 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect64

namespace Table.CompactRect70
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue16
def basis : List Nat := [wireValue17,wireValue18,wireValue19,wireValue14,wireValue5]
theorem miss : excludes 8 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_70 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect70

namespace Table.CompactRect74
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue12
def basis : List Nat := [wireValue10,wireValue2,wireValue14,wireValue5]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_74 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect74

namespace Table.CompactRect78
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue12
def basis : List Nat := [wireValue10,wireValue3,wireValue14,wireValue5]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_78 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect78

namespace Table.CompactRect79
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue1
def basis : List Nat := [wireValue10,wireValue3,wireValue11,wireValue5]
theorem miss : excludes 7 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_79 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect79

namespace Table.CompactRect93
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection 0x6c280001b0a36146c280001b0a00000000d85
def basis : List Nat := [wireValue17,wireValue18,wireValue19,wireValue20,wireValue5]
theorem miss : excludes 8 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_93 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect93

namespace Table.CompactRect94
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection 0x6c280001b0a36146c280001b0a00000000d85
def basis : List Nat := [wireValue17,wireValue18,wireValue19,wireValue20,wireValue5]
theorem miss : excludes 8 2 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=2) (hw : ∀ v,v∈ws_94 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect94

namespace Table.CompactRect97
open Core.Live Table.Live Table.FirstGate Table.Rect
def selected := gridSelection wireValue1
def basis : List Nat := [wireValue10,wireValue2,wireValue4,wireValue5]
theorem miss : excludes 7 1 basis=true := by decide +kernel
theorem original (T : List Step) (ht : tight fullM inputs836.toFinset T) (hl : T.length≤11)
    (nt : notCount T=1) (hw : ∀ v,v∈ws_97 ↔ v∈inputs836.toFinset ∧ used fullM T v) : False :=
  rectangle_lower selected (bs:=basis) (by decide +kernel) (by decide +kernel) miss _ T ht hl (Nat.le_of_eq nt) hw
end Table.CompactRect97

namespace Table.CompactStart101
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm3,gm14,gm16,gm18,gm20,gm5,gm8,gm25,gm13,gm12,gm41,gm42,gm43,gm53,gm62,gm73,gm77,gm83,gm93,gm102,gm121,gm123,gm90,gm91,gm95,gm164,gm167,gm177,gm187,gm193].map gridSelection
def actions0 : List Nat := [11, 2, 16, 4, 9, 12, 11, 23, 21, 11, 11, 11, 11, 16, 11, 4, 5, 16, 0, 11, 11, 5, 16, 18, 1, 10, 13, 11, 5, 22, 11, 11, 4, 11, 29, 11, 11, 1, 5, 11, 11, 5, 1, 24, 19, 11, 5, 0, 5, 0, 11, 1, 5, 1, 1, 11, 1, 5, 5, 18, 11, 11, 25, 11, 11, 28, 5, 20, 11, 1, 26, 11, 11, 5, 11, 3, 30, 5, 6, 14, 11, 7, 27, 1, 5, 15, 11, 5, 8, 1, 17, 5]
def node0_w : List Nat := [gw10, rw1, rw3, rw4, rw6, rw7, rw9]
def node1_w : List Nat := [gw62, gw10, rw3, rw4, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 9 1 2 node1_w=false := nodeSucc 8 0 2 node1_w [21,2,7,8,21,1] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node2_w : List Nat := [gw73, gw10, rw1, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 9 1 2 node2_w=false := nodeSucc 8 0 2 node2_w [25,12,13] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node3_w : List Nat := [gw19, rw1, gw10, rw3, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 9 1 2 node3_w=false := nodeSucc 8 0 2 node3_w [11,14,30] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node4_w : List Nat := [gw42, rw9, gw10, rw3, rw4, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 9 1 2 node4_w=false := nodeSucc 8 0 2 node4_w [19,16] [] (by decide)
  (negativeBlock2 (negativeEnd))
  (negativeEnd)
def node5_w : List Nat := [gw32, gw10, rw1, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 9 1 3 node5_w=false := nodeSucc 8 0 3 node5_w [4,4,2,1,7,4,2,3,5,2] [] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeEnd)))
  (negativeEnd)
def node6_w : List Nat := [gw31, rw3, gw10, rw1, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 9 1 2 node6_w=false := nodeSucc 8 0 2 node6_w [22,7,16,7] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node7_w : List Nat := [gw27, rw6, gw10, rw1, rw3, rw4, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 9 1 2 node7_w=false := nodeSucc 8 0 2 node7_w [6,1,13,17,14] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 3 node0_w=false := nodeSucc 9 0 3 node0_w [2,1,2,2,1,2,2,1,2,2,1,1,1,1,1,1,1,1,2,1,4,1,1,1,1,2,1,4,1,1,2,1,2,1,1,1,1,2,2,2] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node1_false,⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node2_false,⟨checkedFalse,negativeBlock8 (⟨oneNegative (by decide +kernel) node3_false,⟨checkedFalse,⟨oneNegative (by decide +kernel) node4_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node5_false,⟨checkedFalse,⟨oneNegative (by decide +kernel) node6_false,⟨checkedFalse,negativeBlock8 (⟨oneNegative (by decide +kernel) node7_false,⟨checkedFalse,negativeBlock2 (negativeEnd)⟩⟩)⟩⟩⟩⟩)⟩⟩⟩)⟩⟩)⟩⟩⟩)
  (negativeEnd)
def node8_w : List Nat := [gw32, rw6, rw0, rw1, rw4, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 10 1 2 node8_w=false := nodeSucc 9 0 2 node8_w [20,7,9,4,4,8] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node9_w : List Nat := [gw32, rw0, rw1, rw4, rw7, rw8, rw9]
def node10_w : List Nat := [gw2, gw32, rw1, rw0, rw4, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 9 1 1 node10_w=false := nodeSucc 8 0 1 node10_w [27,1,20] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node11_w : List Nat := [gw76, gw32, rw0, rw1, rw4, rw8, rw9]
def node12_w : List Nat := [gw60, gw32, rw0, rw4, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node12_false : guarded_node 8 1 2 node12_w=false := nodeSucc 7 0 2 node12_w [12,18,12] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 9 1 2 node11_w=false := nodeSucc 8 0 2 node11_w [6,1,27,12] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node12_false,negativeBlock2 (negativeEnd)⟩⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 10 1 3 node9_w=false := nodeSucc 9 0 3 node9_w [2,1,1,1,2,2,1,1,2,4,1,1,2,1,2,1,1,1,1,2,1,1,1,2,1,4,2] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node10_false,⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node11_false,⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeBlock8 (negativeEnd)))⟩⟩)⟩⟩⟩)
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_101 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 3 ws_101 choices actions0 actions1 [13,4,1,1,4,11,10,3,1,1,1,9,6,2,9,1,14,1] [] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=3) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock4 (⟨verify_one (e:=2) (ws:=node8_w) (by decide +kernel) (by decide +kernel) node8_false,⟨checkedTrue,⟨verify_one (e:=3) (ws:=node9_w) (by decide +kernel) (by decide +kernel) node9_false,⟨checkedTrue,positiveBlock2 (positiveBlock4 (positiveEnd))⟩⟩⟩⟩)⟩)⟩)
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart101

namespace Table.CompactStart102
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm3,gm16,gm20,gm5,gm8,gm25,gm27,gm13,gm33,gm41,gm42,gm43,gm44,gm53,gm54,gm56,gm62,gm73,gm77,gm83,gm102,gm136,gm137,gm191].map gridSelection
def actions0 : List Nat := [0, 13, 18, 0, 8, 11, 0, 3, 22, 0, 0, 0, 0, 18, 0, 0, 3, 18, 0, 0, 0, 3, 18, 20, 0, 3, 12, 0, 3, 23, 0, 0, 16, 0, 24, 0, 0, 0, 3, 0, 0, 3, 0, 3, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 3, 20, 0, 0, 3, 0, 0, 0, 3, 21, 0, 0, 3, 0, 0, 3, 0, 2, 0, 0, 4, 14, 0, 5, 0, 0, 3, 17, 0, 3, 7, 0, 19, 3]
def node0_w : List Nat := [gw10, rw1, rw3, rw4, rw6, rw7, rw9]
def node1_w : List Nat := [gw32, gw10, rw1, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 9 2 2 node1_w=false := nodeSucc 8 1 2 node1_w [18,12,4] [7,3] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 2 2 node0_w=false := nodeSucc 9 1 2 node0_w [7,8,4,2,3,3,6,2,1,8,6,3,2,5] [5,2,4,1,1,1] (by decide)
  (negativeBlock8 (⟨oneNegative (by decide +kernel) node1_false,⟨checkedFalse,negativeBlock4 (negativeEnd)⟩⟩))
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
def node2_w : List Nat := [gw32, rw0, rw1, rw4, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 2 2 node2_w=false := nodeSucc 9 1 2 node2_w [10,6,5,4,7,5,5] [3,4,2,3] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeBlock4 (negativeEnd))
def node3_w : List Nat := [gw27, rw6, rw0, rw1, rw3, rw4, rw8, rw9]
def node4_w : List Nat := [gw60, rw6, rw0, rw3, rw4, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 9 2 1 node4_w=false := nodeSucc 8 1 1 node4_w [9,18,13] [14] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 2 1 node3_w=false := nodeSucc 9 1 1 node3_w [3,1,34] [16] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node4_false,⟨checkedFalse,negativeEnd⟩⟩⟩)
  (⟨checkedFalse,negativeEnd⟩)
def actions1 : List Nat := [10, 3, 10, 9, 1, 15, 10, 3, 10, 3, 10, 6, 1, 15, 10, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=2) (hw : ∀ w,w∈ws_102 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 1 2 ws_102 choices actions0 actions1 [7,6,4,1,1,4,1,10,4,9,1,1,1,9,1,7,1,8,1,11,4] [16] (by decide) (by decide) (by decide)
  (positiveBlock4 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨checkedTrue,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=2) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=1) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,positiveBlock2 (positiveEnd)⟩)⟩⟩))⟩⟩))
  (⟨checkedTrue,positiveEnd⟩)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart102

namespace Table.CompactStart106
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm4,gm18,gm20,gm10,gm12,gm39,gm40,gm43,gm51,gm52,gm57,gm61,gm63,gm73,gm75,gm76,gm81,gm134,gm137,gm160,gm172,gm183].map gridSelection
def actions0 : List Nat := [0, 1, 3, 0, 10, 7, 0, 3, 18, 0, 0, 10, 0, 0, 11, 14, 15, 0, 0, 3, 14, 15, 0, 0, 3, 14, 0, 0, 13, 8, 0, 3, 19, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 3, 0, 21, 3, 0, 0, 3, 0, 0, 11, 3, 15, 0, 0, 0, 0, 3, 3, 0, 0, 0, 22, 3, 20, 0, 0, 3, 0, 0, 21, 0, 0, 3, 0, 3, 2, 0, 10, 9, 0, 3, 17, 0, 13, 12, 0, 3, 0, 0, 16, 3]
def node0_w : List Nat := [gw41, rw2, rw3, rw4, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 2 2 node0_w=false := nodeSucc 9 1 2 node0_w [15,7,2] [1,1,7,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeBlock4 (negativeEnd))
def node1_w : List Nat := [gw47, rw0, rw2, rw4, rw6, rw7, rw8]
def node2_w : List Nat := [gw63, rw0, rw2, rw4, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 9 1 2 node2_w=false := nodeSucc 8 0 2 node2_w [28,21,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 2 2 node1_w=false := nodeSucc 9 1 2 node1_w [9,6,4] [1,1,4] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node2_false,⟨checkedFalse,negativeEnd⟩⟩⟩)
def actions1 : List Nat := [6, 3, 6, 5, 2, 13, 6, 3, 6, 4, 6, 3, 2, 10, 6, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=2) (hw : ∀ w,w∈ws_106 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 1 2 ws_106 choices actions0 actions1 [11,4,1,1,4,1,4,1,13,6,6,2,1,6,1,3,1,1,10,9,4,3,1] [16] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=2) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,positiveBlock8 (positiveEnd)⟩))⟩))⟩)
  (⟨checkedTrue,positiveEnd⟩)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart106

namespace Table.CompactStart113
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm3,gm16,gm18,gm20,gm36,gm39,gm41,gm51,gm54,gm57,gm62,gm64,gm73,gm75,gm83,gm92,gm135,gm129,gm147,gm159,gm177,gm183].map gridSelection
def actions0 : List Nat := [0, 10, 13, 0, 1, 1, 0, 9, 9, 0, 0, 0, 0, 12, 0, 9, 0, 1, 0, 0, 13, 14, 0, 1, 0, 0, 13, 0, 0, 1, 0, 0, 0, 15, 0, 3, 3, 0, 6, 6, 0, 22, 0, 0, 6, 0, 10, 0, 10, 0, 6, 0, 10, 0, 4, 0, 3, 0, 22, 0, 6, 0, 13, 0, 7, 7, 0, 0, 0, 0, 7, 0, 13, 0, 7, 0, 0, 0, 14, 0, 1, 0, 21, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 9, 0, 7, 0, 0, 0, 15, 0, 17, 0, 0, 0, 19, 0, 17, 0, 0, 0, 20, 0, 16, 0, 0, 0, 18, 0, 17, 0, 0, 0, 2, 0, 0, 9, 8, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw10, rw8, rw1, rw2, rw3, rw4, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 1 node0_w=false := nodeSucc 9 0 1 node0_w [29,7,22,27] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node1_w : List Nat := [gw10, rw1, rw2, rw3, rw4, rw6, rw7, rw9]
def node2_w : List Nat := [gw25, gw10, rw1, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 9 1 2 node2_w=false := nodeSucc 8 0 2 node2_w [27,19,8] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 2 node1_w=false := nodeSucc 9 0 2 node1_w [3,2,7,8,7,3,6,3,5,8,1,1,10,1,1,10,1,1,8,5,2] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (⟨oneNegative (by decide +kernel) node2_false,⟨checkedFalse,negativeBlock8 (negativeEnd)⟩⟩))⟩)
  (negativeEnd)
def node3_w : List Nat := [gw8, rw1, rw0, rw2, rw3, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 1 1 node3_w=false := nodeSucc 9 0 1 node3_w [11,33,27,12] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node4_w : List Nat := [gw32, rw0, rw1, rw2, rw4, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 1 2 node4_w=false := nodeSucc 9 0 2 node4_w [10,8,12,17,8,3] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node5_w : List Nat := [gw31, rw3, rw0, rw1, rw2, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 10 1 1 node5_w=false := nodeSucc 9 0 1 node5_w [6,5,23,24] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node6_w : List Nat := [gw31, rw0, rw1, rw2, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 10 1 2 node6_w=false := nodeSucc 9 0 2 node6_w [6,5,13,11,7,10,2,8] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node7_w : List Nat := [gw27, rw6, rw0, rw1, rw2, rw3, rw4, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 10 1 1 node7_w=false := nodeSucc 9 0 1 node7_w [6,5,15,38] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node8_w : List Nat := [gw24, rw8, rw0, rw1, rw2, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 10 1 1 node8_w=false := nodeSucc 9 0 1 node8_w [6,5,48,5] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_113 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 2 ws_113 choices actions0 actions1 [1,1,1,7,1,8,1,1,1,3,1,1,1,3,1,1,1,7,1,4,1,1,1,2,1,6,1,3,1,9,1,4,1,1,3,1,10,1,1,1,4,1,1,9,1,4,1,1,4,1,1,4,1,4,3,1,4,3,1,2,1,4] [] (by decide) (by decide) (by decide)
  (positiveBlock2 (positiveBlock8 (⟨verify_one (e:=1) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,⟨checkedTrue,positiveBlock2 (positiveBlock8 (⟨verify_one (e:=1) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,positiveBlock2 (positiveBlock4 (positiveBlock8 (⟨verify_one (e:=2) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,⟨checkedTrue,⟨verify_one (e:=1) (ws:=node5_w) (by decide +kernel) (by decide +kernel) node5_false,⟨verify_one (e:=2) (ws:=node6_w) (by decide +kernel) (by decide +kernel) node6_false,positiveBlock4 (positiveBlock8 (⟨verify_one (e:=1) (ws:=node7_w) (by decide +kernel) (by decide +kernel) node7_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node8_w) (by decide +kernel) (by decide +kernel) node8_false,⟨checkedTrue,positiveBlock2 (positiveEnd)⟩⟩)⟩))⟩⟩⟩⟩)))⟩))⟩⟩⟩⟩)))
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart113

namespace Table.CompactStart116
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm92,gm101,gm102,gm133,gm135,gm138,gm139,gm126,gm129,gm143,gm144,gm146,gm147,gm148,gm151,gm152,gm127,gm131,gm154,gm155,gm156,gm157,gm158,gm132,gm159,gm160,gm115,gm174,gm181].map gridSelection
def actions0 : List Nat := [21, 13, 23, 20, 13, 23, 18, 22, 0, 21, 5, 21, 13, 21, 7, 15, 16, 23, 25, 21, 14, 12, 22, 21, 14, 0, 22, 21, 29, 21, 23, 0, 0, 19, 23, 13, 17, 0, 0, 21, 5, 21, 23, 13, 9, 21, 6, 0, 16, 13, 9, 21, 14, 12, 23, 21, 14, 0, 11, 21, 29, 21, 22, 0, 0, 0, 0, 0, 21, 4, 20, 23, 11, 26, 20, 7, 15, 3, 20, 20, 10, 13, 0, 24, 20, 7, 0, 16, 21, 28, 20, 0, 0, 0, 21, 1, 18, 13, 18, 2, 0, 23, 18, 2, 8, 23, 18, 18, 0, 0, 0, 25, 21, 27, 0, 0, 0, 0, 0, 1, 1, 0, 13, 23, 0, 5, 5, 21, 0, 0, 0, 2, 2, 0, 7, 7, 0, 0, 0, 0, 14, 14, 0, 0, 0, 0, 13, 0]
def node0_w : List Nat := [gw41, rw1, rw2, rw3, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 2 node0_w=false := nodeSucc 9 0 2 node0_w [13,8,6,1] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node1_w : List Nat := [gw42, rw0, rw2, rw3, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 2 node1_w=false := nodeSucc 9 0 2 node1_w [13,11,4] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node2_w : List Nat := [gw43, rw0, rw1, rw3, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 1 2 node2_w=false := nodeSucc 9 0 2 node2_w [17,10,1] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node3_w : List Nat := [gw47, rw0, rw1, rw2, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 1 2 node3_w=false := nodeSucc 9 0 2 node3_w [13,2,6,7] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_116 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 2 ws_116 choices actions0 actions1 [1,1,1,1,1,1,1,1,4,3,1,1,1,1,3,3,1,2,2,1,1,1,1,1,1,2,4,1,1,1,3,1,1,1,3,3,1,4,1,1,1,2,4,1,1,1,6,1,1,1,1,4,3,1,1,1,3,3,1,3,2,4,1,1,5,1,4,1,1,4,2,8,1,4,3,1,1] [] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock4 (positiveBlock8 (positiveBlock8 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock2 (positiveBlock8 (positiveBlock8 (⟨verify_one (e:=2) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,positiveBlock2 (positiveBlock4 (positiveBlock8 (⟨verify_one (e:=2) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,⟨checkedTrue,positiveBlock8 (⟨verify_one (e:=2) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,⟨checkedTrue,positiveBlock2 (positiveBlock8 (positiveEnd))⟩⟩)⟩⟩)))⟩)))⟩)))⟩)
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart116

namespace Table.CompactStart117
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm106,gm129,gm146,gm147,gm151,gm131,gm155,gm156,gm158,gm159,gm169,gm184,gm185].map gridSelection
def actions0 : List Nat := [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw16, rw0, rw2, rw3, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 2 1 node0_w=false := nodeSucc 9 1 1 node0_w [31,14,2] [16] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def node1_w : List Nat := [gw19, rw0, rw2, rw3, rw5, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 2 1 node1_w=false := nodeSucc 9 1 1 node1_w [20,1,7,5,9] [11,5] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def node2_w : List Nat := [gw17, rw0, rw1, rw3, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 2 1 node2_w=false := nodeSucc 9 1 1 node2_w [15,1,16,8,8] [15,1] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def node3_w : List Nat := [gw25, rw0, rw1, rw3, rw5, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 2 1 node3_w=false := nodeSucc 9 1 1 node3_w [17,7,1,9] [9,7] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeBlock2 (negativeEnd))
def node4_w : List Nat := [gw33, rw0, rw1, rw2, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 2 1 node4_w=false := nodeSucc 9 1 1 node4_w [14,9] [14] (by decide)
  (negativeBlock2 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
def actions1 : List Nat := [8, 0, 8, 0, 7, 0, 6, 9, 8, 4, 5, 0, 3, 0, 0, 0, 8, 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=2) (hw : ∀ w,w∈ws_117 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 1 1 ws_117 choices actions0 actions1 [1,6,2,2,1,5,1,1,1,6,1,1,2,1,1,5,2,1,4,1,1,3,2,1,4,1,1,5,4,1,3,1,3,3,6,5,3] [5,2,2,1,3,2,2,1] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock2 (positiveBlock8 (⟨verify_one (e:=1) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=1) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=1) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,⟨checkedTrue,positiveBlock2 (positiveBlock4 (positiveEnd))⟩⟩)⟩⟩)⟩)⟩⟩)⟩))⟩)
  (positiveBlock8 (positiveEnd))
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart117

namespace Table.CompactStart122
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm3,gm15,gm17,gm20,gm24,gm32,gm41,gm43,gm54,gm57,gm58,gm68,gm69,gm87,gm102,gm137,gm187].map gridSelection
def actions0 : List Nat := [0, 10, 0, 0, 9, 12, 0, 4, 0, 0, 7, 0, 4, 0, 3, 0, 12, 0, 11, 0, 0, 0, 11, 0, 4, 0, 0, 0, 14, 0, 4, 0, 0, 0, 13, 8, 0, 4, 16, 0, 7, 0, 4, 4, 4, 0, 2, 0, 13, 0, 11, 0, 4, 0, 11, 0, 4, 0, 0, 0, 17, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 3, 0, 0, 4, 0, 0, 3, 0, 4, 0, 5, 0, 13, 0, 6, 0, 0, 0, 0, 0, 7, 0, 0, 4, 15, 0, 3, 0, 0, 0, 11, 0, 0, 0, 15, 0, 11, 0, 4, 0, 6, 0, 4, 0, 0, 0, 1, 1, 0, 4, 4, 0, 7, 7, 0, 0, 0, 0, 3, 3, 0, 13, 13, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw9, rw0, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 1 node0_w=false := nodeSucc 9 0 1 node0_w [25,10,30,21] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node1_w : List Nat := [gw10, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 2 node1_w=false := nodeSucc 9 0 2 node1_w [9,6,7,8,4,1,1,5,7,7,1,5,15,7,8,5] [] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeEnd)))
  (negativeEnd)
def node2_w : List Nat := [gw41, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 1 2 node2_w=false := nodeSucc 9 0 2 node2_w [15,5,4,7] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node3_w : List Nat := [gw11, rw0, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 1 2 node3_w=false := nodeSucc 9 0 2 node3_w [6,5,2,5,2,4,9,6,8,5,1,3,9,1,12,6,10] [] (by decide)
  (⟨checkedFalse,negativeBlock8 (negativeBlock8 (negativeEnd))⟩)
  (negativeEnd)
def node4_w : List Nat := [gw42, rw0, rw3, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 1 2 node4_w=false := nodeSucc 9 0 2 node4_w [20,4,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node5_w : List Nat := [gw32, rw0, rw1, rw4, rw5, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 10 1 2 node5_w=false := nodeSucc 9 0 2 node5_w [18,14,14,13] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node6_w : List Nat := [gw47, rw0, rw1, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 10 1 2 node6_w=false := nodeSucc 9 0 2 node6_w [15,7,6] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_122 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 2 ws_122 choices actions0 actions1 [1,1,1,5,8,4,1,4,1,1,5,1,5,5,7,7,1,1,5,1,10,2,1,13,1,5,1,9,1,9,1,16,12,2] [] (by decide) (by decide) (by decide)
  (positiveBlock2 (⟨verify_one (e:=1) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=2) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=2) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,positiveBlock2 (⟨verify_one (e:=2) (ws:=node5_w) (by decide +kernel) (by decide +kernel) node5_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node6_w) (by decide +kernel) (by decide +kernel) node6_false,⟨checkedTrue,positiveBlock8 (positiveEnd)⟩⟩⟩⟩)⟩⟩⟩)⟩⟩⟩⟩))⟩))
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart122

namespace Table.CompactStart125
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm4,gm17,gm19,gm18,gm20,gm7,gm11,gm39,gm43,gm46,gm47,gm57,gm69,gm71,gm73,gm75,gm82,gm84,gm137,gm140,gm189].map gridSelection
def actions0 : List Nat := [0, 0, 3, 0, 0, 11, 0, 0, 20, 0, 0, 8, 15, 0, 5, 0, 10, 0, 0, 0, 16, 0, 2, 0, 12, 0, 16, 0, 10, 0, 0, 0, 16, 0, 18, 0, 0, 0, 0, 0, 13, 9, 0, 0, 19, 0, 8, 0, 15, 15, 15, 0, 10, 0, 12, 0, 14, 0, 13, 0, 10, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 6, 0, 13, 0, 7, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 2, 0, 0, 0, 10, 0, 0, 0, 7, 0, 0, 0, 21, 0, 1, 1, 0, 0, 15, 0, 8, 8, 0, 0, 0, 0, 2, 2, 0, 10, 10, 0, 0, 0, 0, 13, 13, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw12, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 1 node0_w=false := nodeSucc 9 0 1 node0_w [11,15,22,38] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node1_w : List Nat := [gw30, rw3, rw2, rw4, rw5, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 1 node1_w=false := nodeSucc 9 0 1 node1_w [19,23,21] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node2_w : List Nat := [gw7, rw5, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 1 1 node2_w=false := nodeSucc 9 0 1 node2_w [15,30,28,11] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node3_w : List Nat := [gw10, rw8, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 1 1 node3_w=false := nodeSucc 9 0 1 node3_w [15,12,5,11,43] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeEnd)
def node4_w : List Nat := [gw10, rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 1 1 node4_w=false := nodeSucc 9 0 1 node4_w [36,35,18] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node5_w : List Nat := [gw41, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 10 1 2 node5_w=false := nodeSucc 9 0 2 node5_w [14,8,5,7] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node6_w : List Nat := [gw13, rw8, rw0, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 10 1 1 node6_w=false := nodeSucc 9 0 1 node6_w [27,34,18] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node7_w : List Nat := [gw13, rw2, rw0, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 10 1 1 node7_w=false := nodeSucc 9 0 1 node7_w [41,14,28] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node8_w : List Nat := [gw13, rw0, rw3, rw4, rw5, rw6, rw7, rw9]
def node9_w : List Nat := [gw18, gw13, rw3, rw4, rw5, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 9 1 2 node9_w=false := nodeSucc 8 0 2 node9_w [19,18,21,2] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node10_w : List Nat := [gw31, gw13, rw0, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 9 1 2 node10_w=false := nodeSucc 8 0 2 node10_w [22,16,12] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 10 1 2 node8_w=false := nodeSucc 9 0 2 node8_w [6,7,4,2,8,4,5,1,1,4,4,6,5,2,1,8,1,11,3,6,8] [] (by decide)
  (negativeBlock8 (⟨oneNegative (by decide +kernel) node9_false,⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node10_false,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)⟩⟩))
  (negativeEnd)
def node11_w : List Nat := [gw43, rw0, rw3, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 10 1 2 node11_w=false := nodeSucc 9 0 2 node11_w [17,7,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node12_w : List Nat := [gw29, rw3, rw0, rw2, rw4, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node12_false : guarded_node 10 1 1 node12_w=false := nodeSucc 9 0 1 node12_w [29,10,30] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node13_w : List Nat := [gw31, rw0, rw2, rw4, rw5, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node13_false : guarded_node 10 1 2 node13_w=false := nodeSucc 9 0 2 node13_w [13,6,11,2,2,10,10,7] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node14_w : List Nat := [gw47, rw0, rw2, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node14_false : guarded_node 10 1 2 node14_w=false := nodeSucc 9 0 2 node14_w [13,2,6,7] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node15_w : List Nat := [gw38, rw0, rw2, rw3, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node15_false : guarded_node 10 1 2 node15_w=false := nodeSucc 9 0 2 node15_w [12,5,6,8,3,10,4] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeEnd)
def node16_w : List Nat := [gw39, rw0, rw2, rw3, rw5, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node16_false : guarded_node 10 1 2 node16_w=false := nodeSucc 9 0 2 node16_w [11,3,4,6,9,4,2,8] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_125 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 2 ws_125 choices actions0 actions1 [1,1,2,1,2,1,2,1,7,1,1,1,3,1,1,1,3,1,1,1,3,1,1,1,4,1,4,1,1,1,3,1,7,1,1,1,5,1,6,1,3,1,4,1,1,9,1,4,1,1,5,1,7,1,5,1,4,1,1,4,1,11,6,2] [] (by decide) (by decide) (by decide)
  (⟨checkedTrue,⟨verify_one (e:=1) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨checkedTrue,⟨verify_one (e:=1) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,⟨checkedTrue,positiveBlock8 (⟨verify_one (e:=1) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,⟨verify_one (e:=1) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,positiveBlock4 (⟨verify_one (e:=2) (ws:=node5_w) (by decide +kernel) (by decide +kernel) node5_false,⟨checkedTrue,positiveBlock8 (⟨verify_one (e:=1) (ws:=node6_w) (by decide +kernel) (by decide +kernel) node6_false,⟨verify_one (e:=1) (ws:=node7_w) (by decide +kernel) (by decide +kernel) node7_false,⟨verify_one (e:=2) (ws:=node8_w) (by decide +kernel) (by decide +kernel) node8_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node11_w) (by decide +kernel) (by decide +kernel) node11_false,⟨checkedTrue,⟨verify_one (e:=1) (ws:=node12_w) (by decide +kernel) (by decide +kernel) node12_false,positiveBlock4 (⟨verify_one (e:=2) (ws:=node13_w) (by decide +kernel) (by decide +kernel) node13_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node14_w) (by decide +kernel) (by decide +kernel) node14_false,positiveBlock2 (⟨verify_one (e:=2) (ws:=node15_w) (by decide +kernel) (by decide +kernel) node15_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node16_w) (by decide +kernel) (by decide +kernel) node16_false,positiveBlock4 (positiveBlock8 (positiveEnd))⟩⟩⟩)⟩⟩⟩)⟩⟩⟩⟩⟩⟩⟩)⟩⟩)⟩⟩)⟩⟩)⟩⟩⟩⟩⟩)
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart125

namespace Table.CompactStart128
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm3,gm15,gm19,gm24,gm32,gm45,gm47,gm52,gm54,gm57,gm68,gm72,gm75,gm178,gm168,gm184].map gridSelection
def actions0 : List Nat := [0, 0, 3, 0, 10, 7, 0, 0, 0, 0, 0, 1, 9, 0, 10, 0, 6, 0, 0, 0, 0, 0, 2, 0, 0, 0, 13, 0, 6, 0, 0, 0, 13, 0, 16, 0, 0, 0, 0, 0, 11, 9, 0, 0, 0, 0, 8, 0, 9, 0, 6, 0, 0, 0, 12, 0, 11, 0, 6, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 9, 0, 15, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0, 0, 0, 5, 0, 0, 0, 14, 0, 1, 1, 0, 0, 0, 0, 9, 9, 0, 0, 0, 0, 2, 2, 0, 6, 6, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw14, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 1 node0_w=false := nodeSucc 9 0 1 node0_w [15,17,26,27] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node1_w : List Nat := [gw35, rw4, rw2, rw3, rw5, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 1 node1_w=false := nodeSucc 9 0 1 node1_w [15,17,23] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node2_w : List Nat := [gw1, rw5, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 1 1 node2_w=false := nodeSucc 9 0 1 node2_w [7,6,3,9,23,1,42] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeEnd)
def node3_w : List Nat := [gw19, rw6, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 1 1 node3_w=false := nodeSucc 9 0 1 node3_w [11,16,46] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node4_w : List Nat := [gw19, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
def node5_w : List Nat := [gw1, rw5, rw2, rw3, rw4, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 9 1 1 node5_w=false := nodeSucc 8 0 1 node5_w [16,26,13] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 1 2 node4_w=false := nodeSucc 9 0 2 node4_w [11,1,6,6,7,7,11,1,12,9,11] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node5_false,⟨checkedFalse,negativeBlock8 (negativeEnd)⟩⟩⟩)
  (negativeEnd)
def node6_w : List Nat := [gw23, rw7, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 10 1 1 node6_w=false := nodeSucc 9 0 1 node6_w [15,38,15] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node7_w : List Nat := [gw11, rw8, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 10 1 1 node7_w=false := nodeSucc 9 0 1 node7_w [15,16,52] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node8_w : List Nat := [gw42, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 10 1 2 node8_w=false := nodeSucc 9 0 2 node8_w [13,1,12,7] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node9_w : List Nat := [gw13, rw8, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 10 1 1 node9_w=false := nodeSucc 9 0 1 node9_w [33,3,15,26] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node10_w : List Nat := [gw13, rw2, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 10 1 1 node10_w=false := nodeSucc 9 0 1 node10_w [32,17,37] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node11_w : List Nat := [gw13, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
def node12_w : List Nat := [gw19, gw13, rw3, rw4, rw5, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node12_false : guarded_node 9 1 2 node12_w=false := nodeSucc 8 0 2 node12_w [18,21,17,5] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node13_w : List Nat := [gw31, gw13, rw1, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node13_false : guarded_node 9 1 2 node13_w=false := nodeSucc 8 0 2 node13_w [23,15,12] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 10 1 2 node11_w=false := nodeSucc 9 0 2 node11_w [9,5,4,8,6,4,1,6,6,2,1,7,1,1,13,6,2,4,5,5] [] (by decide)
  (negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node12_false,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node13_false,negativeBlock2 (negativeBlock4 (negativeEnd))⟩))⟩)))
  (negativeEnd)
def node14_w : List Nat := [gw43, rw1, rw3, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node14_false : guarded_node 10 1 2 node14_w=false := nodeSucc 9 0 2 node14_w [16,9,5] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node15_w : List Nat := [gw29, rw1, rw2, rw4, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node15_false : guarded_node 10 1 2 node15_w=false := nodeSucc 9 0 2 node15_w [6,12,8,8,13,13] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node16_w : List Nat := [gw31, rw1, rw2, rw4, rw5, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node16_false : guarded_node 10 1 2 node16_w=false := nodeSucc 9 0 2 node16_w [13,7,11,2,2,9,10,7] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node17_w : List Nat := [gw47, rw1, rw2, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node17_false : guarded_node 10 1 2 node17_w=false := nodeSucc 9 0 2 node17_w [13,5,4,5,2] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeEnd)
def node18_w : List Nat := [gw39, rw1, rw2, rw3, rw5, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node18_false : guarded_node 10 1 2 node18_w=false := nodeSucc 9 0 2 node18_w [11,4,4,8,5,4,1,9] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node19_w : List Nat := [gw26, rw5, rw1, rw2, rw3, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node19_false : guarded_node 10 1 1 node19_w=false := nodeSucc 9 0 1 node19_w [20,29,10] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_128 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 2 ws_128 choices actions0 actions1 [1,1,2,1,2,1,2,1,3,1,3,1,1,1,3,1,1,1,3,1,1,1,3,1,1,1,1,3,1,8,1,7,1,1,1,5,1,6,1,1,1,3,1,4,1,1,9,1,3,1,5,1,7,1,5,1,4,1,1,4,1,1,13,3,2] [] (by decide) (by decide) (by decide)
  (⟨checkedTrue,⟨verify_one (e:=1) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,⟨checkedTrue,⟨verify_one (e:=1) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,⟨checkedTrue,⟨verify_one (e:=1) (ws:=node6_w) (by decide +kernel) (by decide +kernel) node6_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node7_w) (by decide +kernel) (by decide +kernel) node7_false,⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=2) (ws:=node8_w) (by decide +kernel) (by decide +kernel) node8_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=1) (ws:=node9_w) (by decide +kernel) (by decide +kernel) node9_false,⟨verify_one (e:=1) (ws:=node10_w) (by decide +kernel) (by decide +kernel) node10_false,⟨verify_one (e:=2) (ws:=node11_w) (by decide +kernel) (by decide +kernel) node11_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node14_w) (by decide +kernel) (by decide +kernel) node14_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=2) (ws:=node15_w) (by decide +kernel) (by decide +kernel) node15_false,positiveBlock4 (⟨verify_one (e:=2) (ws:=node16_w) (by decide +kernel) (by decide +kernel) node16_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node17_w) (by decide +kernel) (by decide +kernel) node17_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=2) (ws:=node18_w) (by decide +kernel) (by decide +kernel) node18_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=1) (ws:=node19_w) (by decide +kernel) (by decide +kernel) node19_false,positiveBlock2 (positiveBlock4 (positiveEnd))⟩))⟩)⟩⟩⟩⟩)⟩)⟩⟩⟩⟩⟩⟩))⟩)⟩⟩)⟩⟩⟩⟩⟩⟩)⟩⟩⟩⟩)⟩⟩⟩)
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart128

namespace Table.CompactStart132
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm20,gm24,gm9,gm29,gm37,gm52,gm54,gm55,gm56,gm63,gm68,gm69,gm74,gm102,gm130,gm145,gm146,gm153,gm151,gm156,gm110,gm116,gm166,gm184,gm194].map gridSelection
def actions0 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 4, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 24, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 10, 0, 0, 0, 5, 2, 25, 0, 0, 6, 0, 0, 9, 0, 0, 0, 20, 0, 16, 0, 0, 0, 19, 0, 18, 0, 0, 0, 17, 0, 15, 0, 0, 0, 14, 0, 9, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw15, rw1, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 1 node0_w=false := nodeSucc 9 0 1 node0_w [35,11,1,20,26] [9,1] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def node1_w : List Nat := [gw0, rw6, rw1, rw2, rw3, rw4, rw5, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 0 node1_w=false := nodeSucc 9 0 0 node1_w [13,8] [1] (by decide)
  (negativeBlock2 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
def node2_w : List Nat := [gw22, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
def node3_w : List Nat := [gw28, gw22, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 9 0 1 node3_w=false := nodeZero 8 1 node3_w [17,11,3] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 1 1 node2_w=false := nodeSucc 9 0 1 node2_w [45,12,17] [9,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node3_false,negativeEnd⟩⟩)
def node4_w : List Nat := [gw10, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 1 1 node4_w=false := nodeSucc 9 0 1 node4_w [40,2,1,17,11,20,9] [9,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeBlock2 (negativeEnd))
def node5_w : List Nat := [gw16, rw0, rw2, rw3, rw4, rw6, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 10 1 1 node5_w=false := nodeSucc 9 0 1 node5_w [21,12,32,23] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node6_w : List Nat := [gw23, rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 10 1 1 node6_w=false := nodeSucc 9 0 1 node6_w [28,27,19] [9,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def node7_w : List Nat := [gw11, rw0, rw2, rw3, rw4, rw5, rw6, rw7, rw9]
def node8_w : List Nat := [gw28, gw11, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 9 0 1 node8_w=false := nodeZero 8 1 node8_w [16,9,9] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 10 1 1 node7_w=false := nodeSucc 9 0 1 node7_w [39,1,1,16,8,3,15,15] [9,1] (by decide)
  (negativeBlock8 (negativeEnd))
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node8_false,negativeEnd⟩⟩)
def node9_w : List Nat := [gw20, rw0, rw1, rw3, rw4, rw5, rw7, rw8, rw9]
def node10_w : List Nat := [gw28, gw20, rw0, rw1, rw3, rw4, rw5, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 9 0 1 node10_w=false := nodeZero 8 1 node10_w [16,7,6] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 10 1 1 node9_w=false := nodeSucc 9 0 1 node9_w [29,4,1,8,1,17,22] [9,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node10_false,negativeEnd⟩⟩)
def node11_w : List Nat := [gw13, rw0, rw1, rw3, rw4, rw5, rw6, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 10 1 1 node11_w=false := nodeSucc 9 0 1 node11_w [38,20,8,6,21] [9,1] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def actions1 : List Nat := [10, 0, 6, 1, 1, 0, 10, 9, 1, 1, 1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_132 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 1 ws_132 choices actions0 actions1 [1,5,5,1,1,1,1,4,1,4,1,1,4,1,1,4,1,5,7,1,5,1,4,1,1,4,1,1,5,7,3,1,3,1,1,1,1,1,3,1,4,1,1,5,5,3,1,5,1,5,1,2,1,6,2,5,7,6,3,3,4,5,1,3,13,1] [11] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=1) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨verify_one (e:=0) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,positiveBlock4 (⟨verify_one (e:=1) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,positiveBlock4 (⟨verify_one (e:=1) (ws:=node5_w) (by decide +kernel) (by decide +kernel) node5_false,positiveBlock4 (⟨verify_one (e:=1) (ws:=node6_w) (by decide +kernel) (by decide +kernel) node6_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node7_w) (by decide +kernel) (by decide +kernel) node7_false,⟨checkedTrue,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=1) (ws:=node9_w) (by decide +kernel) (by decide +kernel) node9_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=1) (ws:=node11_w) (by decide +kernel) (by decide +kernel) node11_false,⟨checkedTrue,positiveBlock2 (positiveBlock4 (positiveBlock8 (positiveBlock8 (positiveEnd))))⟩⟩))⟩))⟩⟩)⟩)⟩)⟩)⟩)⟩⟩)⟩)
  (⟨checkedTrue,positiveEnd⟩)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart132

namespace Table.Projected16g0p41
open Table.FirstGate Core.Live Table.Rect Table.FirstGate
def v0 : Nat := 0x900900900900900900900900900900900900900fff000000000fff000000000fff000000000
def v1 : Nat := 0xc01c01c01c01c01c01c01c01c01c01c01c01c00000ffffff000000000000000000ffffff000
def v2 : Nat := 0x1e01e01e01e01e01e01e01e01e01e01e01e000fff000000000000000000000fff000000000
def v3 : Nat := 0x2002002002002002002002002002002002003f000000000000ffffffffffff000000000000
def v4 : Nat := 0x4204204204204204204204204204204204207f000000fff000000000000fff000000fff000
def v5 : Nat := 0x4004004004004004004004004004004004000000fff000fff000000fff000000fff000fff
def v6 : Nat := 0x488488488488488488488488488488488488480000000000000000fff000000000000000000
def basis : List Nat := [v0,v1,v2,v3,v4,v5,v6]
def w0 : List Nat := [v0,v1,v2,v3,v4,v5,v6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 8 1 2 w0=false := rootSucc 8 0 2 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] [1] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd))))))
  (⟨checkedFalse,negativeEnd⟩)
def cases : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss : excludes 9 1 basis=true := by
  apply excludes_by_roots _ _ _ cases (by decide +kernel)
  intro x hx
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact no0
end Table.Projected16g0p41

namespace Table.Projected16g0p24
open Table.FirstGate Core.Live Table.Rect Table.FirstGate
def v0 : Nat := 0x6816816816816816816816816816816816816bf000ffffff000fff000000fff000ffffff000
def v1 : Nat := wireValue21
def v2 : Nat := wireValue22
def v3 : Nat := wireValue23
def v4 : Nat := wireValue24
def v5 : Nat := wireValue25
def basis : List Nat := [v0,v1,v2,v3,v4,v5]
def w0 : List Nat := [v0,v1,v2,v3,v4,v5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 8 1 3 w0=false := rootSucc 8 0 3 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeEnd)
def cases : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss : excludes 9 1 basis=true := by
  apply excludes_by_roots _ _ _ cases (by decide +kernel)
  intro x hx
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact no0
end Table.Projected16g0p24

namespace Table.Projected16g0p14
open Table.FirstGate Core.Live Table.Rect Table.FirstGate
def v0 : Nat := 0xe08e08e08e08e08e08e08e08e08e08e08e08e00000fffffffff000fff000000000fffffffff
def v1 : Nat := wireValue25
def v2 : Nat := wireValue21
def v3 : Nat := wireValue22
def v4 : Nat := wireValue23
def v5 : Nat := wireValue24
def v6 : Nat := 0x2812812812812812812812812812812812812bf000000000000fff000000fff000000000000
def basis : List Nat := [v0,v1,v2,v3,v4,v5,v6]
def w0 : List Nat := [v0,v1,v2,v3,v4,v5,v6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 8 1 2 w0=false := rootSucc 8 0 2 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] [] (by decide)
  (⟨checkedFalse,negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd))))⟩)
  (negativeEnd)
def cases : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss : excludes 9 1 basis=true := by
  apply excludes_by_roots _ _ _ cases (by decide +kernel)
  intro x hx
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact no0
end Table.Projected16g0p14

namespace Table.Projected16g0p1
open Table.FirstGate Core.Live Table.Rect Table.FirstGate
def v0 : Nat := 0xe0fc1f83f07e0fc1f83f07e0fc1f83f07e0fc3fffffffffc00000000000007ffffffffff800
def v1 : Nat := 0xe01c0380700e01c0380700e01c0380700e03ffff00000000000000000007ffffe00000000
def v2 : Nat := wireValue0
def v3 : Nat := 0x200400801002004008010020040080100200407ff001ffc00000000003ff800ffe003ff800
def v4 : Nat := 0x2004008010020040080100200400801002000000ffe003ff800001ffc00000001ffc007ff
def v5 : Nat := 0x2404809012024048090120240480901202404bf80000000000000ffe000007ff00000000000
def v6 : Nat := 0x484909212424849092124248490921242484900000000000007ff0000000000000000000000
def basis : List Nat := [v0,v1,v2,v3,v4,v5,v6]
def w0 : List Nat := [v0,v1,v2,v3,v4,v5,v6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no0 : guarded_root 8 1 2 w0=false := rootSucc 8 0 2 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] [1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd)))))⟩)
  (⟨checkedFalse,negativeEnd⟩)
def cases : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss : excludes 9 1 basis=true := by
  apply excludes_by_roots _ _ _ cases (by decide +kernel)
  intro x hx
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact no0
end Table.Projected16g0p1

namespace Table.CompactStart16
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm31,gm32,gm80,gm83,gm85,gm88,gm167,gm175,gm178,gm179,gm180,gm168,gm184,gm188,gm171,gm190].map gridSelection
def actions0 : List Nat := [13, 15, 1, 12, 5, 3, 6, 0, 0, 13, 10, 13, 13, 0, 11, 13, 8, 9, 9, 0, 13, 9, 0, 9, 11, 0, 0, 0, 0, 14, 0, 13, 13, 13, 0, 9, 13, 8, 13, 0, 0, 16, 0, 2, 0, 0, 13, 12, 14, 0, 0, 12, 0, 14, 12, 7, 0, 0, 0, 12, 2, 13, 6, 2, 0, 0, 8, 4, 2, 2, 14, 7, 7, 0, 9, 14, 14, 4, 4, 0, 2, 2, 0, 13, 4, 0, 6, 6]
def node0_w : List Nat := [gw35, rw4, rw2, rw3, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 2 node0_w=false := nodeSucc 9 0 2 node0_w [7,1,24] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node1_w : List Nat := [gw23, rw2, rw3, rw4, rw5, rw6, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 3 node1_w=false := nodeSucc 9 0 3 node1_w [5,5,3,3,3,8,3,6] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node2_w : List Nat := [gw11, rw8, rw2, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 1 2 node2_w=false := nodeSucc 9 0 2 node2_w [11,1,10,2,1,8,5,9,9,6,9,7] [] (by decide)
  (negativeBlock4 (negativeBlock8 (negativeEnd)))
  (negativeEnd)
def node3_w : List Nat := [gw13, rw8, rw1, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 1 2 node3_w=false := nodeSucc 9 0 2 node3_w [22,3,2,1,11,4,8,7,7,7,1] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeEnd))⟩)
  (negativeEnd)
def node4_w : List Nat := [gw13, rw1, rw3, rw4, rw5, rw6, rw7]
def node5_w : List Nat := [gw65, gw13, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 9 1 2 node5_w=false := nodeSucc 8 0 2 node5_w [30,21,2] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node6_w : List Nat := [gw19, rw6, gw13, rw3, rw4, rw5, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 9 1 2 node6_w=false := nodeSucc 8 0 2 node6_w [28,17,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node7_w : List Nat := [gw29, gw13, rw1, rw4, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 9 1 3 node7_w=false := nodeSucc 8 0 3 node7_w [3,2,8,8] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node8_w : List Nat := [gw31, gw13, rw1, rw4, rw5, rw6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 9 1 3 node8_w=false := nodeSucc 8 0 3 node8_w [9,5,8] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node9_w : List Nat := [gw21, rw5, gw13, rw1, rw3, rw4, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 9 1 2 node9_w=false := nodeSucc 8 0 2 node9_w [22,21,2] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 1 3 node4_w=false := nodeSucc 9 0 3 node4_w [2,1,1,2,2,1,1,2,1,2,4,3,1,1,1,1,4,2,1,1,1,3,3,1,1,4,1,1,1,1,1,1,1,1,1] [] (by decide)
  (negativeBlock2 (⟨oneNegative (by decide +kernel) node5_false,negativeBlock2 (negativeBlock8 (⟨oneNegative (by decide +kernel) node6_false,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node7_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node8_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node9_false,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)⟩⟩)⟩⟩))⟩))⟩))
  (negativeEnd)
def node10_w : List Nat := [gw29, rw3, rw1, rw2, rw4, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 10 1 2 node10_w=false := nodeSucc 9 0 2 node10_w [1,1,20,8,4,13] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node11_w : List Nat := [gw29, rw1, rw2, rw4, rw6, rw7, rw8]
def node12_w : List Nat := [gw1, gw29, rw2, rw4, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node12_false : guarded_node 9 1 2 node12_w=false := nodeSucc 8 0 2 node12_w [3,9,5,12,15,12,5] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 10 1 3 node11_w=false := nodeSucc 9 0 3 node11_w [1,1,2,1,1,3,3,1,1,3,4,5] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node12_false,negativeBlock2 (negativeBlock8 (negativeEnd))⟩⟩)
  (negativeEnd)
def node13_w : List Nat := [gw31, rw3, rw1, rw2, rw4, rw5, rw6, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node13_false : guarded_node 10 1 2 node13_w=false := nodeSucc 9 0 2 node13_w [22,6,18] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node14_w : List Nat := [gw31, rw1, rw2, rw4, rw5, rw6, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node14_false : guarded_node 10 1 3 node14_w=false := nodeSucc 9 0 3 node14_w [3,2,3,2,1,1,3,3,5,4] [] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeEnd)))
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_16 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 3 ws_16 choices actions0 actions1 [1,1,2,1,2,1,2,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,3,1,1,1,1,3,2,1,1,1,2,1,3,1,1,11,1,1,1,1,1,1,1,2,2,1,1,1,1,1,2] [] (by decide) (by decide) (by decide)
  (⟨checkedTrue,⟨verifies_projected (i:=14) (e:=2) (ws:=[gw14,rw2,rw3,rw4,rw5,rw6,rw7,rw8]) (sel:=gridSelection gm171) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) Projected16g0p1.miss,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock4 (⟨verifies_projected (i:=10) (e:=2) (ws:=[gw19,rw6,rw2,rw3,rw4,rw5,rw7,rw8]) (sel:=gridSelection gm180) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) Projected16g0p14.miss,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=3) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,positiveBlock2 (⟨verify_one (e:=2) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,⟨checkedTrue,⟨verifies_projected (i:=10) (e:=3) (ws:=[gw11,rw2,rw3,rw4,rw5,rw6,rw7]) (sel:=gridSelection gm180) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) Projected16g0p24.miss,⟨checkedTrue,positiveBlock2 (positiveBlock8 (⟨verify_one (e:=2) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,⟨verifies_projected (i:=15) (e:=2) (ws:=[gw13,rw2,rw1,rw3,rw4,rw5,rw6,rw7]) (sel:=gridSelection gm190) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) Projected16g0p41.miss,⟨verify_one (e:=3) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=2) (ws:=node10_w) (by decide +kernel) (by decide +kernel) node10_false,⟨verify_one (e:=3) (ws:=node11_w) (by decide +kernel) (by decide +kernel) node11_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=2) (ws:=node13_w) (by decide +kernel) (by decide +kernel) node13_false,⟨verify_one (e:=3) (ws:=node14_w) (by decide +kernel) (by decide +kernel) node14_false,positiveBlock8 (positiveBlock8 (positiveEnd))⟩⟩)⟩⟩⟩)⟩⟩⟩⟩))⟩⟩⟩⟩)⟩)⟩⟩)⟩)⟩⟩⟩)
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart16

namespace Table.CompactStart17
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm11,gm32,gm83,gm88,gm97,gm114,gm173,gm167,gm175,gm178,gm179,gm168,gm184].map gridSelection
def actions0 : List Nat := [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 3, 3, 0, 2, 0, 0, 13, 3, 0, 0, 4]
def node0_w : List Nat := [gw23, rw2, rw3, rw4, rw5, rw6, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 2 2 node0_w=false := nodeSucc 9 1 2 node0_w [19,9,8] [9,5] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def node1_w : List Nat := [gw11, rw2, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 2 2 node1_w=false := nodeSucc 9 1 2 node1_w [16,9,8,1,1,12,4,4] [5,9] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeBlock2 (negativeEnd))
def node2_w : List Nat := [gw13, rw2, rw1, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 2 1 node2_w=false := nodeSucc 9 1 1 node2_w [26,17] [16] (by decide)
  (negativeBlock2 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
def node3_w : List Nat := [gw13, rw1, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 2 2 node3_w=false := nodeSucc 9 1 2 node3_w [16,7,3,7,1,1,7,1,6,2,3,2] [3,5,6] (by decide)
  (negativeBlock4 (negativeBlock8 (negativeEnd)))
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node4_w : List Nat := [gw29, rw1, rw2, rw4, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 2 2 node4_w=false := nodeSucc 9 1 2 node4_w [6,15,5] [4,8,2] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node5_w : List Nat := [gw31, rw1, rw2, rw4, rw5, rw6, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 10 2 2 node5_w=false := nodeSucc 9 1 2 node5_w [19,8] [4,10] (by decide)
  (negativeBlock2 (negativeEnd))
  (negativeBlock2 (negativeEnd))
def actions1 : List Nat := [13, 1, 13, 0, 12, 0, 2, 0, 13, 5, 0, 0, 9, 6, 2, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=2) (hw : ∀ w,w∈ws_17 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 1 2 ws_17 choices actions0 actions1 [2,3,5,1,3,1,3,1,1,2,1,1,1,4,6,1,4,1,1,1,6,1,1,6,1,1,12,1,2,1,3,3,2,1,2,2] [5,5,5,1] (by decide) (by decide) (by decide)
  (positiveBlock8 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=2) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=1) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,⟨verify_one (e:=2) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,positiveBlock2 (⟨verify_one (e:=2) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,positiveBlock2 (⟨verify_one (e:=2) (ws:=node5_w) (by decide +kernel) (by decide +kernel) node5_false,positiveBlock2 (positiveBlock8 (positiveEnd))⟩)⟩)⟩⟩)⟩⟩)⟩⟩))
  (positiveBlock4 (positiveEnd))
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart17

namespace Table.CompactStart22
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm119,gm177,gm183,gm168,gm185].map gridSelection
def actions0 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw15, rw1, rw2, rw3, rw4, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 2 1 node0_w=false := nodeSucc 9 1 1 node0_w [24,2,19] [12,4] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def node1_w : List Nat := [gw0, rw6, rw1, rw2, rw3, rw4, rw5, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 2 0 node1_w=false := nodeSucc 9 1 0 node1_w [4,4,2,2] [9] (by decide)
  (negativeBlock4 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
def node2_w : List Nat := [gw22, rw1, rw2, rw3, rw4, rw5, rw6, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 2 1 node2_w=false := nodeSucc 9 1 1 node2_w [24,8] [7,9] (by decide)
  (negativeBlock2 (negativeEnd))
  (negativeBlock2 (negativeEnd))
def node3_w : List Nat := [gw10, rw1, rw2, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 2 1 node3_w=false := nodeSucc 9 1 1 node3_w [23,11,6,10] [11,5] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeBlock2 (negativeEnd))
def node4_w : List Nat := [gw23, rw0, rw2, rw3, rw4, rw5, rw6, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 2 1 node4_w=false := nodeSucc 9 1 1 node4_w [30] [9,7] (by decide)
  (⟨checkedFalse,negativeEnd⟩)
  (negativeBlock2 (negativeEnd))
def node5_w : List Nat := [gw11, rw0, rw2, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 10 2 1 node5_w=false := nodeSucc 9 1 1 node5_w [18,5,1,12,2,9,4] [5,9,2] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node6_w : List Nat := [gw20, rw0, rw1, rw3, rw4, rw5, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 10 2 1 node6_w=false := nodeSucc 9 1 1 node6_w [16,3,4,1,15] [7,7,2] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node7_w : List Nat := [gw13, rw0, rw1, rw3, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 10 2 1 node7_w=false := nodeSucc 9 1 1 node7_w [23,10,4,1,7,3] [5,10,1] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node8_w : List Nat := [gw29, rw0, rw1, rw2, rw4, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 10 2 1 node8_w=false := nodeSucc 9 1 1 node8_w [20] [10,6] (by decide)
  (⟨checkedFalse,negativeEnd⟩)
  (negativeBlock2 (negativeEnd))
def node9_w : List Nat := [gw5, rw8, rw0, rw1, rw2, rw4, rw5, rw6, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 10 2 0 node9_w=false := nodeSucc 9 1 0 node9_w [5,4,2] [9] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def actions1 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
def node10_w : List Nat := [gw49, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 10 1 1 node10_w=false := nodeSucc 9 0 1 node10_w [14] [1,1] (by decide)
  (⟨checkedFalse,negativeEnd⟩)
  (negativeBlock2 (negativeEnd))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=2) (hw : ∀ w,w∈ws_22 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 1 1 ws_22 choices actions0 actions1 [1,5,3,1,1,1,1,3,1,1,1,1,1,1,11,2,1,1,1,1,1,7,1,1,1,4,1,1,1,3,1,1,3,1,3,1,1,12,9] [1,1,1,1,1,1,1,1,3,1,2,1,2,1] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=1) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨verify_one (e:=0) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node5_w) (by decide +kernel) (by decide +kernel) node5_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node6_w) (by decide +kernel) (by decide +kernel) node6_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node7_w) (by decide +kernel) (by decide +kernel) node7_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node8_w) (by decide +kernel) (by decide +kernel) node8_false,positiveBlock4 (⟨verify_one (e:=0) (ws:=node9_w) (by decide +kernel) (by decide +kernel) node9_false,positiveBlock2 (positiveEnd)⟩)⟩)⟩⟩)⟩)⟩⟩)⟩⟩)⟩)⟩⟩)⟩⟩)⟩)
  (⟨checkedTrue,⟨verify_one (e:=1) (ws:=node10_w) (by decide +kernel) (by decide +kernel) node10_false,positiveBlock4 (positiveBlock8 (positiveEnd))⟩⟩)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart22

namespace Table.CompactStart55
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm14,gm15,gm17,gm16,gm20,gm21,gm23,gm25,gm28,gm33,gm34,gm35,gm58,gm59,gm60,gm62,gm67,gm38,gm86,gm88,gm89,gm105,gm102,gm122,gm124,gm111,gm112,gm118,gm113,gm165,gm187].map gridSelection
def actions0 : List Nat := [13, 31, 1, 3, 11, 14, 13, 26, 24, 13, 13, 5, 13, 13, 13, 3, 5, 31, 0, 13, 13, 5, 31, 20, 2, 12, 15, 13, 27, 25, 13, 31, 13, 10, 13, 13, 13, 2, 5, 31, 0, 13, 13, 5, 31, 21, 3, 28, 22, 13, 3, 5, 13, 5, 0, 5, 0, 3, 3, 13, 3, 5, 5, 21, 13, 13, 31, 5, 23, 13, 13, 29, 13, 3, 30, 13, 13, 5, 13, 5, 4, 3, 6, 16, 13, 8, 18, 5, 7, 17, 13, 9, 0, 3, 19, 5]
def node0_w : List Nat := [gw10, rw1, rw3, rw4, rw5, rw6, rw9]
def node1_w : List Nat := [gw62, rw1, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 9 1 2 node1_w=false := nodeSucc 8 0 2 node1_w [18,7,12,6,11,5] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node2_w : List Nat := [gw62, gw10, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 9 1 2 node2_w=false := nodeSucc 8 0 2 node2_w [28,15,18] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node3_w : List Nat := [gw77, rw4, rw1, rw3, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 9 1 2 node3_w=false := nodeSucc 8 0 2 node3_w [23,9,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node4_w : List Nat := [gw67, gw10, rw1, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 9 1 2 node4_w=false := nodeSucc 8 0 2 node4_w [26,18,13] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node5_w : List Nat := [gw35, rw4, gw10, rw3, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 9 1 2 node5_w=false := nodeSucc 8 0 2 node5_w [8,9,12,15] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node6_w : List Nat := [gw16, rw5, gw10, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 9 1 2 node6_w=false := nodeSucc 8 0 2 node6_w [26,18,15] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node7_w : List Nat := [gw42, gw10, rw3, rw4, rw5, rw6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 9 1 3 node7_w=false := nodeSucc 8 0 3 node7_w [9,3,3,5] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node8_w : List Nat := [gw29, rw3, gw10, rw1, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 9 1 2 node8_w=false := nodeSucc 8 0 2 node8_w [21,8,11,14] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node9_w : List Nat := [gw32, gw10, rw1, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 9 1 3 node9_w=false := nodeSucc 8 0 3 node9_w [7,3,7,3,1,3,5,5] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node10_w : List Nat := [gw21, rw6, gw10, rw1, rw3, rw4, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 9 1 2 node10_w=false := nodeSucc 8 0 2 node10_w [18,14,18,1] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node11_w : List Nat := [gw21, rw5, gw10, rw1, rw3, rw4, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 9 1 2 node11_w=false := nodeSucc 8 0 2 node11_w [22,16,11] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 3 node0_w=false := nodeSucc 9 0 3 node0_w [2,1,1,2,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,3,2,1,1,1,1,2,1,1,1,1,1,1,4] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node1_false,⟨oneNegative (by decide +kernel) node2_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node3_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node4_false,negativeBlock8 (⟨oneNegative (by decide +kernel) node5_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node6_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node7_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node8_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node9_false,⟨checkedFalse,negativeBlock8 (⟨oneNegative (by decide +kernel) node10_false,⟨oneNegative (by decide +kernel) node11_false,⟨checkedFalse,negativeBlock2 (negativeEnd)⟩⟩⟩)⟩⟩)⟩⟩)⟩⟩)⟩)⟩)⟩)⟩)⟩⟩⟩⟩)
  (negativeEnd)
def node12_w : List Nat := [gw11, rw0, rw3, rw4, rw5, rw6, rw9]
def node13_w : List Nat := [gw62, rw0, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node13_false : guarded_node 9 1 2 node13_w=false := nodeSucc 8 0 2 node13_w [20,17,9,11,5] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeEnd)
def node14_w : List Nat := [gw62, gw11, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node14_false : guarded_node 9 1 2 node14_w=false := nodeSucc 8 0 2 node14_w [17,5,7,8,7,8,8] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeEnd)
def node15_w : List Nat := [gw78, rw4, rw0, rw3, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node15_false : guarded_node 9 1 2 node15_w=false := nodeSucc 8 0 2 node15_w [7,2,13,4,6,10] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node16_w : List Nat := [gw1, gw11, rw0, rw3, rw4, rw6, rw9]
def node17_w : List Nat := [gw62, gw1, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node17_false : guarded_node 8 1 2 node17_w=false := nodeSucc 7 0 2 node17_w [18,9,17,2] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node16_false : guarded_node 9 1 2 node16_w=false := nodeSucc 8 0 2 node16_w [4,2,1,3,3,1,1,6,1,1,20,10,1,13] [] (by decide)
  (⟨checkedFalse,negativeBlock8 (⟨oneNegative (by decide +kernel) node17_false,negativeBlock4 (negativeEnd)⟩)⟩)
  (negativeEnd)
def node18_w : List Nat := [gw68, rw5, rw0, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node18_false : guarded_node 9 1 2 node18_w=false := nodeSucc 8 0 2 node18_w [21,9,14,13] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node19_w : List Nat := [gw30, rw3, gw11, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node19_false : guarded_node 9 1 2 node19_w=false := nodeSucc 8 0 2 node19_w [26,9,12] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node20_w : List Nat := [gw30, rw0, gw11, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node20_false : guarded_node 9 1 2 node20_w=false := nodeSucc 8 0 2 node20_w [20,11,12] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node21_w : List Nat := [gw15, rw0, gw11, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node21_false : guarded_node 9 1 2 node21_w=false := nodeSucc 8 0 2 node21_w [11,11,9,15,13] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeEnd)
def node22_w : List Nat := [gw41, rw9, gw11, rw3, rw4, rw5, rw6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node22_false : guarded_node 9 1 2 node22_w=false := nodeSucc 8 0 2 node22_w [22,12,1] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node23_w : List Nat := [gw41, gw11, rw3, rw4, rw5, rw6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node23_false : guarded_node 9 1 3 node23_w=false := nodeSucc 8 0 3 node23_w [6,5,3,5] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node24_w : List Nat := [gw29, rw3, gw11, rw0, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node24_false : guarded_node 9 1 2 node24_w=false := nodeSucc 8 0 2 node24_w [13,11,7,11,12,2] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node25_w : List Nat := [gw32, rw6, gw11, rw0, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node25_false : guarded_node 9 1 2 node25_w=false := nodeSucc 8 0 2 node25_w [30,9,4] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node26_w : List Nat := [gw32, rw3, gw11, rw0, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node26_false : guarded_node 9 1 2 node26_w=false := nodeSucc 8 0 2 node26_w [28,11,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node27_w : List Nat := [gw32, gw11, rw0, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node27_false : guarded_node 9 1 3 node27_w=false := nodeSucc 8 0 3 node27_w [7,3,5,1,4,3,4,3,4] [] (by decide)
  (⟨checkedFalse,negativeBlock8 (negativeEnd)⟩)
  (negativeEnd)
def node28_w : List Nat := [gw38, rw4, gw11, rw0, rw3, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node28_false : guarded_node 9 1 2 node28_w=false := nodeSucc 8 0 2 node28_w [18,14,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node29_w : List Nat := [gw38, gw11, rw0, rw3, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node29_false : guarded_node 9 1 3 node29_w=false := nodeSucc 8 0 3 node29_w [3,3,5,6,4,6,1] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeEnd)
def node30_w : List Nat := [gw21, rw6, gw11, rw0, rw3, rw4, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node30_false : guarded_node 9 1 2 node30_w=false := nodeSucc 8 0 2 node30_w [18,17,16] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node31_w : List Nat := [gw21, rw5, gw11, rw0, rw3, rw4, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node31_false : guarded_node 9 1 2 node31_w=false := nodeSucc 8 0 2 node31_w [22,22,5] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node12_false : guarded_node 10 1 3 node12_w=false := nodeSucc 9 0 3 node12_w [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,3,1,1,1,1,1,2,1,1,1,1,1,1,4] [] (by decide)
  (negativeBlock2 (⟨oneNegative (by decide +kernel) node13_false,⟨oneNegative (by decide +kernel) node14_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node15_false,⟨checkedFalse,⟨oneNegative (by decide +kernel) node16_false,⟨checkedFalse,⟨oneNegative (by decide +kernel) node18_false,⟨checkedFalse,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node19_false,⟨oneNegative (by decide +kernel) node20_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node21_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node22_false,⟨checkedFalse,⟨oneNegative (by decide +kernel) node23_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node24_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node25_false,⟨oneNegative (by decide +kernel) node26_false,⟨oneNegative (by decide +kernel) node27_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node28_false,⟨oneNegative (by decide +kernel) node29_false,⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node30_false,⟨oneNegative (by decide +kernel) node31_false,⟨checkedFalse,negativeBlock2 (negativeEnd)⟩⟩⟩)⟩⟩⟩)⟩⟩⟩⟩)⟩)⟩⟩⟩⟩)⟩)⟩⟩))⟩⟩⟩⟩⟩⟩)⟩⟩))
  (negativeEnd)
def node32_w : List Nat := [gw32, rw6, rw0, rw1, rw4, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node32_false : guarded_node 10 1 2 node32_w=false := nodeSucc 9 0 2 node32_w [26,5,2,5,4,1,9,2] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node33_w : List Nat := [gw32, rw0, rw1, rw4, rw5, rw8, rw9]
def node34_w : List Nat := [gw34, rw4, gw32, rw1, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node34_false : guarded_node 9 1 2 node34_w=false := nodeSucc 8 0 2 node34_w [21,19,2] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node35_w : List Nat := [gw41, rw9, gw32, rw1, rw4, rw5, rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node35_false : guarded_node 9 1 2 node35_w=false := nodeSucc 8 0 2 node35_w [23,11] [] (by decide)
  (negativeBlock2 (negativeEnd))
  (negativeEnd)
def node36_w : List Nat := [gw35, rw4, gw32, rw0, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node36_false : guarded_node 9 1 2 node36_w=false := nodeSucc 8 0 2 node36_w [6,7,9,17,2] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeEnd)
def node37_w : List Nat := [gw36, rw4, gw32, rw0, rw1, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node37_false : guarded_node 9 1 2 node37_w=false := nodeSucc 8 0 2 node37_w [11,7,23] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node33_false : guarded_node 10 1 3 node33_w=false := nodeSucc 9 0 3 node33_w [1,1,1,1,1,4,1,2,4,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,3,2,1] [] (by decide)
  (negativeBlock2 (negativeBlock8 (⟨oneNegative (by decide +kernel) node34_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node35_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node36_false,⟨checkedFalse,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node37_false,⟨checkedFalse,negativeBlock4 (negativeEnd)⟩⟩))⟩⟩)⟩)⟩)))
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_55 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 3 ws_55 choices actions0 actions1 [16,2,1,4,8,8,1,1,4,8,1,1,1,1,9,2,14,14] [] (by decide) (by decide) (by decide)
  (positiveBlock2 (⟨verify_one (e:=3) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock4 (⟨verify_one (e:=3) (ws:=node12_w) (by decide +kernel) (by decide +kernel) node12_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=2) (ws:=node32_w) (by decide +kernel) (by decide +kernel) node32_false,⟨checkedTrue,⟨verify_one (e:=3) (ws:=node33_w) (by decide +kernel) (by decide +kernel) node33_false,positiveBlock4 (positiveEnd)⟩⟩⟩)⟩⟩)⟩))
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart55

namespace Table.CompactStart56
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm17,gm19,gm16,gm20,gm23,gm28,gm27,gm34,gm35,gm58,gm59,gm60,gm62,gm67,gm69,gm86,gm88,gm89,gm102,gm149,gm150,gm169,gm187,gm191].map gridSelection
def actions0 : List Nat := [0, 23, 4, 0, 8, 11, 0, 4, 20, 0, 0, 4, 0, 0, 0, 0, 4, 23, 0, 0, 0, 4, 23, 17, 0, 9, 12, 0, 4, 21, 0, 24, 0, 4, 0, 0, 0, 0, 4, 23, 0, 0, 0, 4, 0, 18, 0, 4, 4, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 4, 17, 0, 0, 23, 4, 19, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 4, 3, 0, 4, 13, 0, 4, 7, 0, 5, 14, 0, 6, 22, 0, 16, 4]
def node0_w : List Nat := [gw10, rw1, rw3, rw4, rw5, rw6, rw9]
def node1_w : List Nat := [gw42, gw10, rw3, rw4, rw5, rw6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 9 2 2 node1_w=false := nodeSucc 8 1 2 node1_w [19,1] [2,6] (by decide)
  (negativeBlock2 (negativeEnd))
  (negativeBlock2 (negativeEnd))
def node2_w : List Nat := [gw32, gw10, rw1, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 9 2 2 node2_w=false := nodeSucc 8 1 2 node2_w [20,6,8] [6,3,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node3_w : List Nat := [gw45, gw10, rw1, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 9 1 2 node3_w=false := nodeSucc 8 0 2 node3_w [6,1,14] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 2 2 node0_w=false := nodeSucc 9 1 2 node0_w [3,1,4,1,7,3,3,1,2,1,4,1,5,3,1,1,1,6,2,3,2,1,2,3,2] [3,2,1,1,1,1,1,2,1,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (⟨oneNegative (by decide +kernel) node1_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node2_false,negativeBlock8 (negativeEnd)⟩)⟩))⟩)
  (negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node3_false,⟨checkedFalse,negativeBlock2 (negativeEnd)⟩⟩)))
def node4_w : List Nat := [gw11, rw0, rw3, rw4, rw5, rw6, rw9]
def node5_w : List Nat := [gw1, gw11, rw0, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 9 2 1 node5_w=false := nodeSucc 8 1 1 node5_w [15,10,12] [14] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def node6_w : List Nat := [gw41, gw11, rw3, rw4, rw5, rw6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 9 2 2 node6_w=false := nodeSucc 8 1 2 node6_w [18,1] [2,6] (by decide)
  (negativeBlock2 (negativeEnd))
  (negativeBlock2 (negativeEnd))
def node7_w : List Nat := [gw32, gw11, rw0, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 9 2 2 node7_w=false := nodeSucc 8 1 2 node7_w [18,6,10] [4,5,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node8_w : List Nat := [gw38, gw11, rw0, rw3, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 9 2 2 node8_w=false := nodeSucc 8 1 2 node8_w [17,4,5,2] [2,6] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeBlock2 (negativeEnd))
def node9_w : List Nat := [gw45, gw11, rw0, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 9 1 2 node9_w=false := nodeSucc 8 0 2 node9_w [3,1,17] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 2 2 node4_w=false := nodeSucc 9 1 2 node4_w [2,1,5,1,1,1,1,1,7,1,2,1,2,1,3,1,1,5,1,3,1,1,6,1,1,4,2,1,2,3,2] [2,2,1,1,1,1,1,1,2,1,1] (by decide)
  (⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node5_false,negativeBlock2 (negativeBlock8 (⟨oneNegative (by decide +kernel) node6_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node7_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node8_false,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)⟩)⟩))⟩)⟩)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node9_false,⟨checkedFalse,negativeBlock2 (negativeEnd)⟩⟩))⟩)
def node10_w : List Nat := [gw32, rw0, rw1, rw4, rw5, rw8, rw9]
def node11_w : List Nat := [gw45, gw32, rw0, rw1, rw4, rw8, rw9]
def node12_w : List Nat := [gw61, gw32, rw0, rw4, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node12_false : guarded_node 8 1 2 node12_w=false := nodeSucc 7 0 2 node12_w [13,19,12] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 9 1 2 node11_w=false := nodeSucc 8 0 2 node11_w [8,1,1,10] [] (by decide)
  (negativeBlock2 (⟨oneNegative (by decide +kernel) node12_false,⟨checkedFalse,negativeEnd⟩⟩))
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 10 2 2 node10_w=false := nodeSucc 9 1 2 node10_w [17,1,2,1,2,1,2,4,2,1,5,4] [1,2,3,1,2,1,2] (by decide)
  (negativeBlock4 (negativeBlock8 (negativeEnd)))
  (⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node11_false,⟨checkedFalse,negativeEnd⟩⟩)⟩)
def actions1 : List Nat := [10, 2, 10, 2, 1, 15, 10, 4, 10, 23, 10, 4, 1, 15, 10, 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=2) (hw : ∀ w,w∈ws_56 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 1 2 ws_56 choices actions0 actions1 [2,14,1,1,1,3,1,1,7,2,6,1,1,3,1,1,8,1,1,1,6,1,3,1,1,16,7,4] [13,3] (by decide) (by decide) (by decide)
  (positiveBlock4 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨checkedTrue,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=2) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=2) (ws:=node10_w) (by decide +kernel) (by decide +kernel) node10_false,positiveBlock8 (positiveEnd)⟩))⟩))⟩⟩))
  (positiveBlock2 (positiveEnd))
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart56

namespace Table.CompactStart67
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm15,gm17,gm16,gm58,gm62,gm63,gm68,gm69,gm73,gm75,gm88,gm89,gm101,gm148,gm158,gm119,gm182,gm187,gm193].map gridSelection
def actions0 : List Nat := [0, 0, 0, 0, 1, 1, 0, 7, 7, 0, 0, 0, 0, 1, 0, 0, 0, 10, 0, 17, 0, 7, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 11, 0, 2, 2, 0, 8, 8, 0, 0, 0, 0, 2, 0, 8, 0, 9, 0, 6, 0, 8, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 12, 0, 4, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 18, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 19, 0, 4, 0, 0, 0, 0, 0, 16, 0, 8, 0, 4, 0, 0, 0, 11, 0, 14, 0, 0, 0, 0, 0, 14, 0, 0, 0, 15, 0, 13, 0, 0, 0, 15, 0, 14, 0, 0, 0, 0, 3, 0, 9, 5, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw9, rw1, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 1 node0_w=false := nodeSucc 9 0 1 node0_w [15,7,3,7,10,12,12,21] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node1_w : List Nat := [gw9, rw0, rw2, rw3, rw4, rw5, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 1 node1_w=false := nodeSucc 9 0 1 node1_w [22,11,22,33] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node2_w : List Nat := [gw15, rw0, rw1, rw2, rw3, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 1 1 node2_w=false := nodeSucc 9 0 1 node2_w [7,47,15] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node3_w : List Nat := [gw10, rw8, rw1, rw2, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 1 1 node3_w=false := nodeSucc 9 0 1 node3_w [26,3,10,46] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node4_w : List Nat := [gw10, rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 10 1 1 node4_w=false := nodeSucc 9 0 1 node4_w [19,7,22,32] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node5_w : List Nat := [gw10, rw1, rw2, rw3, rw4, rw5, rw6, rw9]
def node6_w : List Nat := [gw17, gw10, rw1, rw3, rw4, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 9 1 2 node6_w=false := nodeSucc 8 0 2 node6_w [20,27,14] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 10 1 2 node5_w=false := nodeSucc 9 0 2 node5_w [3,1,2,7,6,9,1,2,3,3,4,4,7,1,1,5,7,5,1,10,1,5,7] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeBlock8 (⟨oneNegative (by decide +kernel) node6_false,negativeBlock8 (negativeEnd)⟩))))
  (negativeEnd)
def node7_w : List Nat := [gw1, rw1, rw0, rw2, rw3, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 10 1 1 node7_w=false := nodeSucc 9 0 1 node7_w [8,13,1,15,11,1,42] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeEnd)
def node8_w : List Nat := [gw11, rw8, rw0, rw2, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 10 1 1 node8_w=false := nodeSucc 9 0 1 node8_w [26,22,35] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node9_w : List Nat := [gw11, rw1, rw0, rw2, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 10 1 1 node9_w=false := nodeSucc 9 0 1 node9_w [19,18,11,13,19] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeEnd)
def node10_w : List Nat := [gw11, rw0, rw2, rw3, rw4, rw5, rw6, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 10 1 2 node10_w=false := nodeSucc 9 0 2 node10_w [4,2,2,5,4,2,9,3,6,5,4,4,5,2,1,9,1,4,1,7,1,6,6,4] [] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd))))
  (negativeEnd)
def node11_w : List Nat := [gw17, rw2, rw0, rw1, rw3, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 10 1 1 node11_w=false := nodeSucc 9 0 1 node11_w [6,9,52] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node12_w : List Nat := [gw17, rw0, rw1, rw3, rw4, rw6, rw8, rw9]
def node13_w : List Nat := [gw1, rw1, rw0, rw3, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node13_false : guarded_node 9 1 1 node13_w=false := nodeSucc 8 0 1 node13_w [25,10,21] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node12_false : guarded_node 10 1 2 node12_w=false := nodeSucc 9 0 2 node12_w [5,1,4,10,11,7,3,11,5,1,9,9,8] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node13_false,⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeEnd))⟩⟩⟩)
  (negativeEnd)
def node14_w : List Nat := [gw29, rw3, rw0, rw1, rw2, rw4, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node14_false : guarded_node 10 1 1 node14_w=false := nodeSucc 9 0 1 node14_w [6,17,39] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node15_w : List Nat := [gw32, rw0, rw1, rw2, rw4, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node15_false : guarded_node 10 1 2 node15_w=false := nodeSucc 9 0 2 node15_w [4,4,9,12,9,10,8,2] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node16_w : List Nat := [gw38, rw0, rw1, rw2, rw3, rw6, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node16_false : guarded_node 10 1 2 node16_w=false := nodeSucc 9 0 2 node16_w [5,3,2,5,16,3,7,7] [] (by decide)
  (negativeBlock8 (negativeEnd))
  (negativeEnd)
def node17_w : List Nat := [gw21, rw6, rw0, rw1, rw2, rw3, rw4, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node17_false : guarded_node 10 1 1 node17_w=false := nodeSucc 9 0 1 node17_w [6,9,51] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_67 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 2 ws_67 choices actions0 actions1 [1,1,1,7,1,4,1,1,1,7,1,1,1,3,1,1,1,7,1,1,2,1,2,1,7,1,1,1,3,1,1,1,5,4,1,1,1,3,1,3,1,10,1,1,1,4,1,1,9,1,4,1,1,5,1,4,1,1,5,1,2,1,2,1,3,5,2] [] (by decide) (by decide) (by decide)
  (⟨checkedTrue,⟨verify_one (e:=1) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨verify_one (e:=1) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,positiveBlock4 (⟨verify_one (e:=1) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,positiveBlock2 (⟨verify_one (e:=1) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,⟨verify_one (e:=1) (ws:=node4_w) (by decide +kernel) (by decide +kernel) node4_false,⟨verify_one (e:=2) (ws:=node5_w) (by decide +kernel) (by decide +kernel) node5_false,positiveBlock8 (⟨verify_one (e:=1) (ws:=node7_w) (by decide +kernel) (by decide +kernel) node7_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=1) (ws:=node8_w) (by decide +kernel) (by decide +kernel) node8_false,⟨verify_one (e:=1) (ws:=node9_w) (by decide +kernel) (by decide +kernel) node9_false,⟨verify_one (e:=2) (ws:=node10_w) (by decide +kernel) (by decide +kernel) node10_false,⟨checkedTrue,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=1) (ws:=node11_w) (by decide +kernel) (by decide +kernel) node11_false,⟨verify_one (e:=2) (ws:=node12_w) (by decide +kernel) (by decide +kernel) node12_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=1) (ws:=node14_w) (by decide +kernel) (by decide +kernel) node14_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=2) (ws:=node15_w) (by decide +kernel) (by decide +kernel) node15_false,positiveBlock4 (⟨verify_one (e:=2) (ws:=node16_w) (by decide +kernel) (by decide +kernel) node16_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=1) (ws:=node17_w) (by decide +kernel) (by decide +kernel) node17_false,⟨checkedTrue,positiveBlock2 (positiveBlock4 (positiveEnd))⟩⟩))⟩)⟩)⟩⟩))⟩⟩))⟩⟩⟩⟩)⟩⟩)⟩⟩⟩)⟩)⟩⟩⟩)
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart67

namespace Table.CompactStart82
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm0,gm1,gm4,gm17,gm19,gm20,gm6,gm23,gm10,gm28,gm35,gm46,gm47,gm49,gm51,gm57,gm66,gm79,gm89,gm104,gm102,gm120,gm128,gm98,gm100,gm108,gm162,gm185].map gridSelection
def actions0 : List Nat := [12, 28, 5, 4, 6, 13, 12, 6, 22, 12, 28, 12, 12, 12, 16, 12, 4, 6, 12, 12, 6, 6, 11, 14, 12, 24, 23, 12, 12, 3, 12, 12, 12, 6, 6, 28, 0, 12, 12, 6, 28, 19, 4, 25, 20, 12, 4, 6, 12, 3, 16, 6, 0, 4, 4, 12, 4, 6, 6, 19, 12, 12, 28, 6, 21, 12, 12, 26, 12, 4, 27, 12, 12, 6, 12, 16, 1, 4, 7, 15, 12, 9, 2, 3, 8, 17, 12, 10, 0, 4, 18, 6]
def node0_w : List Nat := [gw13, rw0, rw3, rw4, rw5, rw7, rw9]
def node1_w : List Nat := [gw64, gw13, rw3, rw4, rw5, rw7, rw9]
def node2_w : List Nat := [gw57, gw13, rw3, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 8 1 2 node2_w=false := nodeSucc 7 0 2 node2_w [12,19,13] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 9 1 2 node1_w=false := nodeSucc 8 0 2 node1_w [8,1,1,22,5,8,13,2] [] (by decide)
  (negativeBlock2 (⟨oneNegative (by decide +kernel) node2_false,⟨checkedFalse,negativeBlock4 (negativeEnd)⟩⟩))
  (negativeEnd)
def node3_w : List Nat := [gw79, rw4, rw0, rw3, rw5, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 9 1 2 node3_w=false := nodeSucc 8 0 2 node3_w [19,5,10,4] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node4_w : List Nat := [gw3, gw13, rw5, rw0, rw3, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 9 1 1 node4_w=false := nodeSucc 8 0 1 node4_w [23,1,25] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node5_w : List Nat := [gw69, rw5, rw0, rw3, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 9 1 2 node5_w=false := nodeSucc 8 0 2 node5_w [21,12,14,9] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node6_w : List Nat := [gw30, rw3, gw13, rw4, rw5, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 9 1 2 node6_w=false := nodeSucc 8 0 2 node6_w [19,4,6,7,10,2] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node7_w : List Nat := [gw22, rw7, gw13, rw3, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 9 1 2 node7_w=false := nodeSucc 8 0 2 node7_w [18,7,16,15] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node8_w : List Nat := [gw41, rw9, gw13, rw3, rw4, rw5, rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 9 1 2 node8_w=false := nodeSucc 8 0 2 node8_w [23,9,4] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node9_w : List Nat := [gw29, rw3, gw13, rw0, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 9 1 2 node9_w=false := nodeSucc 8 0 2 node9_w [21,4,13,15] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def node10_w : List Nat := [gw31, rw3, gw13, rw0, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 9 1 2 node10_w=false := nodeSucc 8 0 2 node10_w [29,12,4] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node11_w : List Nat := [gw31, gw13, rw0, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node11_false : guarded_node 9 1 3 node11_w=false := nodeSucc 8 0 3 node11_w [4,4,2,1,5,4,4,3,4,3] [] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeEnd)))
  (negativeEnd)
def node12_w : List Nat := [gw38, gw13, rw0, rw3, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node12_false : guarded_node 9 1 3 node12_w=false := nodeSucc 8 0 3 node12_w [4,1,6,5,4,6] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def node13_w : List Nat := [gw26, rw7, gw13, rw0, rw3, rw4, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node13_false : guarded_node 9 1 2 node13_w=false := nodeSucc 8 0 2 node13_w [17,14,17] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node14_w : List Nat := [gw26, rw5, gw13, rw0, rw3, rw4, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node14_false : guarded_node 9 1 2 node14_w=false := nodeSucc 8 0 2 node14_w [19,13,16] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 3 node0_w=false := nodeSucc 9 0 3 node0_w [1,1,1,1,1,2,1,1,1,1,1,1,2,3,1,1,1,1,2,1,1,1,1,3,1,1,1,2,1,1,1,3,2,1,1,1,2,2,1,1,1,1,1,1,3,1] [] (by decide)
  (negativeBlock2 (⟨oneNegative (by decide +kernel) node1_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node3_false,⟨oneNegative (by decide +kernel) node4_false,⟨checkedFalse,⟨oneNegative (by decide +kernel) node5_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node6_false,⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node7_false,⟨checkedFalse,⟨oneNegative (by decide +kernel) node8_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node9_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node10_false,⟨oneNegative (by decide +kernel) node11_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node12_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node13_false,⟨oneNegative (by decide +kernel) node14_false,negativeBlock4 (negativeEnd)⟩⟩)⟩)⟩⟩)⟩)⟩⟩⟩⟩)⟩⟩)⟩⟩⟩⟩)⟩⟩))
  (negativeEnd)
def node15_w : List Nat := [gw31, rw0, rw2, rw4, rw5, rw8, rw9]
def node16_w : List Nat := [gw75, gw31, rw0, rw2, rw4, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node16_false : guarded_node 9 1 2 node16_w=false := nodeSucc 8 0 2 node16_w [20,26,2] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node17_w : List Nat := [gw37, rw4, gw31, rw0, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node17_false : guarded_node 9 1 2 node17_w=false := nodeSucc 8 0 2 node17_w [12,11,14] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node18_w : List Nat := [gw36, rw4, gw31, rw0, rw2, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node18_false : guarded_node 9 1 2 node18_w=false := nodeSucc 8 0 2 node18_w [12,22,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node15_false : guarded_node 10 1 3 node15_w=false := nodeSucc 9 0 3 node15_w [2,1,2,3,2,1,2,5,1,2,1,1,1,2,2,1,1,1,1,1,2,1,2,2,2] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node16_false,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node17_false,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node18_false,⟨checkedFalse,negativeBlock4 (negativeEnd)⟩⟩))⟩))⟩)⟩)
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_82 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 3 ws_82 choices actions0 actions1 [9,5,12,9,1,1,4,9,2,1,9,2,9,15,4] [] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=3) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨checkedTrue,positiveBlock2 (⟨verify_one (e:=3) (ws:=node15_w) (by decide +kernel) (by decide +kernel) node15_false,⟨checkedTrue,positiveBlock4 (positiveEnd)⟩⟩)⟩⟩)⟩)
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart82

namespace Table.CompactStart83
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm1,gm17,gm19,gm20,gm23,gm28,gm2,gm35,gm46,gm47,gm49,gm51,gm56,gm57,gm66,gm69,gm70,gm79,gm81,gm89,gm102,gm140,gm142,gm185,gm186].map gridSelection
def actions0 : List Nat := [0, 24, 3, 0, 4, 10, 0, 4, 22, 0, 25, 0, 0, 0, 14, 0, 0, 4, 0, 0, 4, 0, 8, 11, 0, 4, 23, 0, 0, 13, 0, 0, 0, 0, 4, 24, 0, 0, 0, 4, 0, 20, 0, 4, 4, 0, 0, 4, 0, 0, 14, 4, 0, 0, 0, 0, 0, 4, 4, 20, 0, 0, 24, 4, 21, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 14, 17, 0, 13, 12, 0, 4, 19, 0, 5, 15, 0, 6, 0, 0, 18, 4]
def node0_w : List Nat := [gw13, rw0, rw3, rw4, rw5, rw7, rw9]
def node1_w : List Nat := [gw31, gw13, rw0, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 9 2 2 node1_w=false := nodeSucc 8 1 2 node1_w [18,14,2] [6,4] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def node2_w : List Nat := [gw38, gw13, rw0, rw3, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 9 2 2 node2_w=false := nodeSucc 8 1 2 node2_w [16,10] [5,3] (by decide)
  (negativeBlock2 (negativeEnd))
  (negativeBlock2 (negativeEnd))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 2 2 node0_w=false := nodeSucc 9 1 2 node0_w [2,1,7,2,6,1,6,2,2,4,3,1,1,1,6,1,1,6,1,2,3,2] [4,1,1,1,2,3,1,1] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeBlock8 (⟨oneNegative (by decide +kernel) node1_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node2_false,⟨checkedFalse,negativeBlock4 (negativeEnd)⟩⟩)⟩))⟩)
  (negativeBlock8 (negativeEnd))
def node3_w : List Nat := [gw31, rw0, rw2, rw4, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 10 2 2 node3_w=false := nodeSucc 9 1 2 node3_w [16,5,2,3,6,5,5] [3,3,2,4] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeBlock4 (negativeEnd))
def actions1 : List Nat := [9, 7, 9, 16, 2, 16, 9, 4, 9, 1, 9, 4, 2, 16, 9, 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=2) (hw : ∀ w,w∈ws_83 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 1 2 ws_83 choices actions0 actions1 [4,6,4,6,14,1,1,1,4,1,8,2,1,6,1,3,1,1,10,3,10,4] [16] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock4 (⟨verify_one (e:=2) (ws:=node3_w) (by decide +kernel) (by decide +kernel) node3_false,⟨checkedTrue,positiveBlock8 (positiveEnd)⟩⟩)⟩))⟩)
  (⟨checkedTrue,positiveEnd⟩)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart83

namespace Table.CompactStart86
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm0,gm1,gm3,gm15,gm19,gm20,gm5,gm22,gm8,gm26,gm32,gm2,gm34,gm45,gm47,gm48,gm50,gm65,gm78,gm88,gm103,gm120,gm125,gm96,gm99,gm94,gm107,gm109,gm161,gm163,gm175,gm184,gm185,gm171].map gridSelection
def actions0 : List Nat := [14, 6, 5, 4, 12, 15, 14, 6, 22, 14, 33, 14, 2, 14, 14, 6, 14, 4, 6, 14, 14, 6, 30, 13, 16, 14, 24, 23, 14, 14, 14, 14, 14, 28, 6, 32, 34, 14, 14, 6, 0, 20, 4, 25, 21, 14, 4, 32, 6, 0, 14, 3, 31, 6, 0, 4, 4, 14, 4, 6, 6, 20, 14, 14, 26, 14, 14, 27, 14, 4, 29, 14, 14, 6, 14, 1, 32, 4, 7, 17, 14, 9, 11, 3, 8, 18, 14, 10, 0, 4, 19, 6]
def node0_w : List Nat := [gw29, rw1, rw2, rw4, rw7, rw8, rw9]
def node1_w : List Nat := [gw1, gw29, rw2, rw4, rw7, rw8, rw9]
def node2_w : List Nat := [gw13, gw1, gw29, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 8 1 2 node2_w=false := nodeSucc 7 0 2 node2_w [18,22,4] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 9 1 2 node1_w=false := nodeSucc 8 0 2 node1_w [3,1,5,5,1,12,1,15,1,22] [] (by decide)
  (negativeBlock8 (⟨oneNegative (by decide +kernel) node2_false,⟨checkedFalse,negativeEnd⟩⟩))
  (negativeEnd)
def node3_w : List Nat := [gw75, gw29, rw1, rw2, rw4, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 9 1 2 node3_w=false := nodeSucc 8 0 2 node3_w [21,9,15] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node4_w : List Nat := [gw37, rw4, gw29, rw1, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 9 1 2 node4_w=false := nodeSucc 8 0 2 node4_w [14,17,5] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node5_w : List Nat := [gw36, rw4, gw29, rw1, rw2, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 9 1 2 node5_w=false := nodeSucc 8 0 2 node5_w [13,21,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 3 node0_w=false := nodeSucc 9 0 3 node0_w [1,1,1,1,1,1,2,1,2,1,1,2,2,3,1,2,1,1,1,3,3,1,1,2,1,4,2] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node1_false,negativeBlock8 (⟨oneNegative (by decide +kernel) node3_false,⟨checkedFalse,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) node4_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node5_false,negativeBlock4 (negativeEnd)⟩)⟩⟩))⟩⟩)⟩⟩)
  (negativeEnd)
def node6_w : List Nat := [gw31, rw1, rw2, rw4, rw5, rw8, rw9]
def node7_w : List Nat := [gw75, rw5, rw1, rw2, rw4, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 9 1 2 node7_w=false := nodeSucc 8 0 2 node7_w [21,14,4] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node8_w : List Nat := [gw35, rw4, gw31, rw2, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node8_false : guarded_node 9 1 2 node8_w=false := nodeSucc 8 0 2 node8_w [21,20,1] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node9_w : List Nat := [gw37, rw4, gw31, rw1, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node9_false : guarded_node 9 1 2 node9_w=false := nodeSucc 8 0 2 node9_w [14,20,2] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def node10_w : List Nat := [gw36, rw4, gw31, rw1, rw2, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node10_false : guarded_node 9 1 2 node10_w=false := nodeSucc 8 0 2 node10_w [16,18,7] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 10 1 3 node6_w=false := nodeSucc 9 0 3 node6_w [2,1,2,4,1,1,1,3,4,1,2,1,1,1,3,2,1,1,1,2,1,2,2,2] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) node7_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node8_false,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) node9_false,negativeBlock4 (⟨oneNegative (by decide +kernel) node10_false,⟨checkedFalse,negativeBlock4 (negativeEnd)⟩⟩)⟩)⟩⟩)⟩⟩)⟩)
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_86 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 3 ws_86 choices actions0 actions1 [12,23,1,1,4,6,2,1,4,1,12,15,10] [] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=3) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,⟨checkedTrue,⟨verify_one (e:=3) (ws:=node6_w) (by decide +kernel) (by decide +kernel) node6_false,⟨checkedTrue,positiveBlock2 (positiveEnd)⟩⟩⟩⟩))⟩)
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart86

namespace Table.CompactStart87
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm15,gm19,gm16,gm20,gm5,gm22,gm8,gm26,gm34,gm45,gm47,gm48,gm50,gm65,gm68,gm78,gm83,gm88,gm140,gm141,gm167,gm175,gm176,gm168,gm184].map gridSelection
def actions0 : List Nat := [0, 4, 2, 0, 4, 11, 0, 4, 19, 0, 23, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 9, 12, 0, 4, 20, 0, 0, 0, 0, 0, 0, 4, 22, 0, 0, 0, 4, 22, 17, 0, 4, 4, 0, 0, 24, 4, 0, 0, 0, 21, 4, 0, 0, 0, 0, 0, 4, 4, 18, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 4, 25, 0, 5, 13, 0, 7, 0, 0, 6, 14, 0, 8, 24, 0, 16, 4]
def node0_w : List Nat := [gw13, rw1, rw3, rw4, rw5, rw7, rw9]
def node1_w : List Nat := [gw29, gw13, rw1, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 9 2 2 node1_w=false := nodeSucc 8 1 2 node1_w [8,10,8,9] [5,2,3] (by decide)
  (negativeBlock4 (negativeEnd))
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node2_w : List Nat := [gw31, gw13, rw1, rw4, rw5, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 9 2 2 node2_w=false := nodeSucc 8 1 2 node2_w [15,8,11] [5,2,3] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def node3_w : List Nat := [gw48, gw13, rw3, rw4, rw5, rw7, rw9]
def node4_w : List Nat := [gw66, gw13, rw3, rw4, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node4_false : guarded_node 8 1 2 node4_w=false := nodeSucc 7 0 2 node4_w [13,18,13] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node3_false : guarded_node 9 1 2 node3_w=false := nodeSucc 8 0 2 node3_w [6,1,7] [] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node4_false,⟨checkedFalse,negativeEnd⟩⟩⟩)
  (negativeEnd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 2 2 node0_w=false := nodeSucc 9 1 2 node0_w [7,1,9,3,3,2,2,2,4,1,1,1,3,1,1,5,2,3,2,1,2,3,2] [3,1,2,1,2,2,1,1,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (⟨oneNegative (by decide +kernel) node1_false,negativeBlock2 (⟨oneNegative (by decide +kernel) node2_false,negativeBlock8 (negativeEnd)⟩)⟩))⟩)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node3_false,⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩⟩⟩)
def node5_w : List Nat := [gw29, rw1, rw2, rw4, rw7, rw8, rw9]
def node6_w : List Nat := [gw1, gw29, rw2, rw4, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node6_false : guarded_node 9 2 1 node6_w=false := nodeSucc 8 1 1 node6_w [16,19] [14] (by decide)
  (negativeBlock2 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node5_false : guarded_node 10 2 2 node5_w=false := nodeSucc 9 1 2 node5_w [1,1,10,9,4,1,5,2,1,7,2] [1,1,1,1,3,4,1] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) node6_false,⟨checkedFalse,negativeBlock8 (negativeEnd)⟩⟩⟩)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
def node7_w : List Nat := [gw31, rw1, rw2, rw4, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node7_false : guarded_node 10 2 2 node7_w=false := nodeSucc 9 1 2 node7_w [11,8,3,2,1,5,2,1,7,2] [3,1,3,4,1] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeEnd)))
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def actions1 : List Nat := [10, 25, 10, 4, 1, 15, 10, 4, 10, 3, 10, 3, 1, 15, 10, 4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=2) (hw : ∀ w,w∈ws_87 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 1 2 ws_87 choices actions0 actions1 [10,2,15,8,1,1,3,1,1,5,1,1,1,3,1,1,6,1,14,2,10,4] [13,3] (by decide) (by decide) (by decide)
  (⟨checkedTrue,positiveBlock4 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock2 (positiveBlock4 (⟨verify_one (e:=2) (ws:=node5_w) (by decide +kernel) (by decide +kernel) node5_false,positiveBlock2 (⟨verify_one (e:=2) (ws:=node7_w) (by decide +kernel) (by decide +kernel) node7_false,positiveBlock2 (positiveBlock4 (positiveEnd))⟩)⟩))⟩)⟩)
  (positiveBlock2 (positiveEnd))
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart87

namespace Table.CompactStart90
open Table.Words Core.Live Table.Live Table.FirstGate
def choices := [gm3,gm15,gm17,gm20,gm37,gm45,gm46,gm51,gm54,gm69,gm88,gm101,gm102,gm139,gm129,gm147,gm168].map gridSelection
def actions0 : List Nat := [0, 4, 4, 0, 2, 2, 0, 6, 6, 0, 0, 0, 0, 6, 0, 4, 0, 6, 0, 17, 0, 2, 0, 4, 0, 6, 0, 4, 0, 3, 3, 0, 7, 7, 0, 4, 0, 0, 7, 0, 4, 4, 4, 0, 7, 0, 4, 0, 3, 0, 4, 0, 7, 0, 4, 0, 10, 10, 0, 4, 0, 0, 3, 0, 9, 0, 1, 0, 4, 0, 3, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 4, 0, 0, 7, 0, 0, 4, 0, 0, 5, 0, 10, 0, 7, 0, 0, 0, 11, 0, 14, 0, 0, 0, 16, 0, 14, 0, 0, 0, 13, 0, 12, 0, 0, 4, 15, 0, 14, 0, 4, 0, 0, 0, 0, 9, 8, 0, 0, 0, 0, 10, 10, 0, 0, 0, 0, 0, 0]
def node0_w : List Nat := [gw13, rw0, rw1, rw3, rw4, rw5, rw7, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node0_false : guarded_node 10 1 2 node0_w=false := nodeSucc 9 0 2 node0_w [5,9,12,6,2,5,6,11,1,1,4,1,7,4,3,10] [] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeEnd)))
  (negativeEnd)
def node1_w : List Nat := [gw29, rw0, rw1, rw2, rw4, rw7, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node1_false : guarded_node 10 1 2 node1_w=false := nodeSucc 9 0 2 node1_w [5,7,23,13,10] [] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeEnd)
def node2_w : List Nat := [gw31, rw0, rw1, rw2, rw4, rw5, rw8, rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem node2_false : guarded_node 10 1 2 node2_w=false := nodeSucc 9 0 2 node2_w [7,11,17,13,8,2] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (negativeEnd)
def actions1 : List Nat := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (hn : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ w,w∈ws_90 ↔ w∈inputs836.toFinset ∧ used fullM L w) : False :=
  firstSucc 10 0 2 ws_90 choices actions0 actions1 [15,4,1,15,5,1,5,8,5,13,1,1,1,5,1,7,1,1,5,1,9,1,5,1,5,1,5,4,2,1,2,6,6,2] [] (by decide) (by decide) (by decide)
  (positiveBlock4 (positiveBlock8 (⟨verify_one (e:=2) (ws:=node0_w) (by decide +kernel) (by decide +kernel) node0_false,positiveBlock4 (⟨verify_one (e:=2) (ws:=node1_w) (by decide +kernel) (by decide +kernel) node1_false,⟨checkedTrue,⟨verify_one (e:=2) (ws:=node2_w) (by decide +kernel) (by decide +kernel) node2_false,positiveBlock2 (positiveBlock4 (positiveBlock8 (positiveEnd)))⟩⟩⟩)⟩)))
  (positiveEnd)
  _ L (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht hn hl nt hw
end Table.CompactStart90

namespace Core.Live

abbrev PairIndex := Fin nP
def rectangular (f : PairIndex → PairIndex → Nat) : Prop :=
  ∀ p p' q q', f p q=f p' q' → f p q'=f p q

def inputPartition (ws : List Nat) : Prop :=
  ∃ f : PairIndex → PairIndex → Nat, rectangular f ∧
    ∀ p q, f p q∈ws ∧ (f p q).testBit p=true ∧ (f p q).testBit (nP+q)=false

def splitLabel (f : PairIndex → PairIndex → Nat) (z a b : Nat)
    (byRow : Bool) (pick : PairIndex → Bool) (p q : PairIndex) :=
  if f p q=z then if pick (if byRow then p else q) then a else b else f p q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem split_rectangular {f : PairIndex → PairIndex → Nat} {z a b : Nat}
    (rect : rectangular f) (fresh : ∀ p q,f p q≠a ∧ f p q≠b)
    (byRow : Bool) (pick : PairIndex → Bool) : rectangular (splitLabel f z a b byRow pick) := by
  let collapse := fun v : Nat => if v=a ∨ v=b then z else v
  have undo (p q : PairIndex) : collapse (splitLabel f z a b byRow pick p q)=f p q := by
    by_cases m : f p q=z
    · cases flag : pick (if byRow then p else q) <;> simp [collapse,splitLabel,m,flag]
    · simp [collapse,splitLabel,m,(fresh p q).1,(fresh p q).2]
  intro p p' q q' eq
  have old : f p q=f p' q' := by simpa only [undo] using congrArg collapse eq
  have mid := rect p p' q q' old
  by_cases zed : f p q=z
  · have y := old.symm.trans zed
    have w := mid.trans zed
    cases byRow
    · simpa [splitLabel,zed,y,w] using eq.symm
    · simp [splitLabel,zed,w]
  · simp [splitLabel,zed,mid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem expand_partition {z a b : Nat} {ws rest : List Nat}
    (h : inputPartition (z::rest)) (za : z≠a) (zb : z≠b)
    (ha : a∈ws) (hb : b∈ws) (mem : ∀ w,w∈rest ↔ w∈ws ∧ w≠a ∧ w≠b)
    (op : z∈opsN a b) : inputPartition ws := by
  obtain ⟨f,rect,good⟩ := h
  have fresh (p q : PairIndex) : f p q≠a ∧ f p q≠b := by
    rcases List.mem_cons.mp (good p q).1 with hz|hr
    · simpa [hz] using And.intro za zb
    · exact ((mem _).mp hr).2
  have restCase (p q : PairIndex) (ne : f p q≠z) :
      f p q∈ws ∧ (f p q).testBit p=true ∧ (f p q).testBit (nP+q)=false :=
    ⟨((mem _).mp ((List.mem_cons.mp (good p q).1).resolve_left ne)).1,(good p q).2⟩
  simp only [opsN,List.mem_cons,List.not_mem_nil,or_false] at op
  rcases op with rfl|rfl
  · let pick := fun q : PairIndex => !(a.testBit (nP+q))
    refine ⟨_,split_rectangular (z:=a&&&b) rect fresh false pick,?_⟩
    intro p q
    by_cases hz : f p q=a&&&b
    · have bits := (good p q).2
      rw [hz] at bits
      simp only [Nat.testBit_and,Bool.and_eq_true] at bits
      cases hn : a.testBit (nP+q) <;> simp_all [splitLabel,pick]
    · simpa [splitLabel,hz] using restCase p q hz
  · let pick := fun p : PairIndex => a.testBit p
    refine ⟨_,split_rectangular (z:=a|||b) rect fresh true pick,?_⟩
    intro p q
    by_cases hz : f p q=a|||b
    · have bits := (good p q).2
      rw [hz] at bits
      simp only [Nat.testBit_or,Bool.or_eq_false_iff] at bits
      cases hp : a.testBit p <;> simp_all [splitLabel,pick]
    · simpa [splitLabel,hz] using restCase p q hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partition_of_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : ws.length + notCount L = k + 1) (noNot : notCount L=0) : inputPartition ws := by
  induction L generalizing av ws k with
  | nil =>
    refine ⟨fun _ _ => fullM,fun _ _ _ _ _ => rfl,?_⟩
    intro p q
    refine ⟨(hm _).mpr ⟨ht,rfl⟩,?_,?_⟩
    · simp [fullM,Nat.testBit_two_pow_sub_one,p.isLt]
    · have h : ¬nP+q.val<nP := by omega
      simp [fullM,Nat.testBit_two_pow_sub_one,h]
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
        have count : notCount L=0 := by simpa [notCount,Step.isNot] using noNot
        have part := ih _ _ _ hav' ht.2.2.2 hl' (hd' (hd.erase b)) hm' hlen count
        exact expand_partition part (fun h => ht.2.1 (h ▸ ht.1.1))
          (fun h => ht.2.1 (h ▸ ht.1.2.1)) ha hb hrest ht.1.2.2.2.1
      | un a z => simp [notCount,Step.isNot] at noNot

def separators (ws : List Nat) (p q : PairIndex) : List Nat :=
  ws.filter fun w => w.testBit p && !(w.testBit (nP+q))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem forced_label {ws : List Nat} {f : PairIndex → PairIndex → Nat}
    (good : ∀ p q, f p q∈ws ∧ (f p q).testBit p=true ∧ (f p q).testBit (nP+q)=false)
    {p q : PairIndex} {a : Nat} (only : separators ws p q=[a]) : f p q=a := by
  obtain ⟨member,positive,negative⟩ := good p q
  have mem : f p q∈separators ws p q := List.mem_filter.mpr ⟨member,by simp [positive,negative]⟩
  simpa [only] using mem

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem forced_crossing {ws : List Nat} {a b : Nat} (ne : a≠b)
    (p q pa qa pb qb : PairIndex)
    (aRow : separators ws p qa=[a]) (aCol : separators ws pa q=[a])
    (bRow : separators ws p qb=[b]) (bCol : separators ws pb q=[b]) :
    ¬inputPartition ws := by
  rintro ⟨f,rect,good⟩
  have first := (rect p pa qa q ((forced_label good aRow).trans (forced_label good aCol).symm)).trans (forced_label good aRow)
  have second := (rect p pb qb q ((forced_label good bRow).trans (forced_label good bCol).symm)).trans (forced_label good bRow)
  exact ne (first.symm.trans second)

end Core.Live

namespace Core.Live

structure Crossing where
  p : PairIndex
  q : PairIndex
  pa : PairIndex
  qa : PairIndex
  pb : PairIndex
  qb : PairIndex

def crossingAt (ws : List Nat) (s : Crossing) : Bool :=
  match separators ws s.p s.qa with
  | [a] =>
    match separators ws s.p s.qb with
    | [b] => decide (a≠b) && decide (separators ws s.pa s.q=[a]) && decide (separators ws s.pb s.q=[b])
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem crossingAt_sound (ws : List Nat) (s : Crossing) (h : crossingAt ws s=true) : ¬inputPartition ws := by
  unfold crossingAt at h
  split at h
  · rename_i a rowA
    split at h
    · rename_i b rowB
      obtain ⟨⟨diff,colA⟩,colB⟩ := (Bool.and_eq_true_iff.mp h).imp (fun hh => Bool.and_eq_true_iff.mp hh) id
      exact forced_crossing (of_decide_eq_true diff) _ _ _ _ _ _ rowA (of_decide_eq_true colA) rowB (of_decide_eq_true colB)
    · contradiction
  · contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem palette_passes (palette : List Crossing) (ws : List Nat) (h : inputPartition ws) :
    palette.any (crossingAt ws)=false := by
  cases test : palette.any (crossingAt ws) with
  | false => rfl
  | true =>
    obtain ⟨s,_,cross⟩ := List.any_eq_true.mp test
    exact (crossingAt_sound ws s cross h).elim

end Core.Live

namespace Table.ReadOnce
open Core.Live Table.Live Table.FirstGate
def palette : List Crossing := [⟨⟨45,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨8,by decide⟩,⟨60,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨105,by decide⟩,⟨5,by decide⟩,⟨30,by decide⟩,⟨14,by decide⟩,⟨135,by decide⟩,⟨7,by decide⟩⟩,
  ⟨⟨30,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩⟩,
  ⟨⟨135,by decide⟩,⟨11,by decide⟩,⟨75,by decide⟩,⟨14,by decide⟩,⟨105,by decide⟩,⟨8,by decide⟩⟩,
  ⟨⟨120,by decide⟩,⟨8,by decide⟩,⟨60,by decide⟩,⟨14,by decide⟩,⟨135,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨15,by decide⟩,⟨7,by decide⟩,⟨30,by decide⟩,⟨10,by decide⟩,⟨45,by decide⟩,⟨6,by decide⟩⟩,
  ⟨⟨105,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨14,by decide⟩,⟨90,by decide⟩,⟨7,by decide⟩⟩,
  ⟨⟨90,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨14,by decide⟩,⟨120,by decide⟩,⟨0,by decide⟩⟩]
end Table.ReadOnce

namespace Table.Stronger
open Core.Live Table.ReadOnce

def gateFilter (e t : Nat) (ws : List Nat) : Bool :=
  eligible e t ws && (if e=0 ∧ t=0 then !(palette.any (crossingAt ws)) else true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gate_filter_sound (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k e : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 1) : gateFilter e (notCount L) ws = true := by
  unfold gateFilter
  apply Bool.and_eq_true_iff.mpr
  refine ⟨eligible_of_tight L av ws k e hav ht hl hn hm he,?_⟩
  split
  · rename_i h
    have part := partition_of_tight L av ws k hav ht hl hn hm (by omega) h.2
    simp [palette_passes palette ws part]
  · rfl
def guidedNode : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, ws => isGoal ws
  | k + 1, t, e, ws =>
    if gateFilter e t ws then
      Bool.rec
        (let hasNot := Nat.ble 1 t
         let binRes := anyK (guidedNode k t) (kidsBin hasNot e ws)
         Bool.rec binRes
           (Bool.rec (anyK (guidedNode k (Nat.pred t)) (kidsUn (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
           hasNot)
        true (isGoal ws)
    else false

def guidedRoot (k t e : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec
    (let hasNot := Nat.ble 1 t
     let binRes := anyK (guidedNode k t) (kidsBinRoot hasNot e ws)
     Bool.rec binRes
       (Bool.rec (anyK (guidedNode k (Nat.pred t)) (kidsUnRoot (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
       hasNot)
    true (isGoal ws)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guidedNode_complete (k : ℕ) :
    ∀ (L : List Step) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ),
      (∀ u ∈ av, Bounded u) →
      tight fullM av L → normal av L → L.length ≤ k → (h :: tl).Nodup →
      (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used fullM L v) →
      e + (h :: tl).length + notCount L = k + 1 →
      (∀ g ∈ L.head?, g.uses h ∨ h ≤ g.out) →
      guidedNode k (notCount L) e (h :: tl) = true := by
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
    rw [guidedNode, if_pos (gate_filter_sound L av (h :: tl) (k+1) e hav hti hl hn hm he)]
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
          have hbin : anyK (guidedNode k (notCount L')) (kidsBin (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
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
          have hun : anyK (guidedNode k (notCount L')) (kidsUn (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hble1, hpred]
          cases anyK (guidedNode k (notCount (.un a (negN a) :: L'))) (kidsBin true e (h :: tl))
          · exact hun
          · rfl
    · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guidedRoot_complete (k : ℕ) (L : List Step) (av : Finset ℕ) (ws : List ℕ) (e : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (hti : tight fullM av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup)
    (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 2) : guidedRoot k (notCount L) e ws = true := by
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
        have hbin : anyK (guidedNode k (notCount L')) (kidsBinRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact guidedNode_complete k L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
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
        have hun : anyK (guidedNode k (notCount L')) (kidsUnRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact guidedNode_complete k L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hble1, hpred]
        cases anyK (guidedNode k (notCount (.un a (negN a) :: L'))) (kidsBinRoot true e ws)
        · exact hun
        · rfl
  · rfl

end Table.Stronger

namespace Table.Stronger
open Core.Live Table.FirstGate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guided_range (k e : Nat) (ws : List Nat) (parts : List Nat) (ng : isGoal ws=false)
    (checks : negativeRanges (guidedNode k 0) (kidsBin false e ws) parts 0) :
    guidedNode (k+1) 0 e ws=false := by
  have done_ := closeRanges _ _ parts 0 checks
  rw [guidedNode]
  split
  · change Bool.rec _ true (isGoal ws)=false
    rw [ng]
    exact done_
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem guided_start (k e : Nat) (ws : List Nat) (parts : List Nat) (ng : isGoal ws=false)
    (checks : negativeRanges (guidedNode k 0) (kidsBinRoot false e ws) parts 0) :
    guidedRoot k 0 e ws=false := by
  have done_ := closeRanges _ _ parts 0 checks
  change Bool.rec _ true (isGoal ws)=false
  rw [ng]; dsimp only
  have zero : Nat.ble 1 0=false := rfl
  rw [zero]
  exact done_

end Table.Stronger

namespace Table.GuidedCase131
open Core.Live Table.Live Table.Stronger Table.FirstGate
def wire0 : Nat := wireValue26
def wire1 : Nat := 0x7fff
def wire2 : Nat := wireValue27
def wire3 : Nat := wireValue28
def wire4 : Nat := 0x1000200040008001000200040008001000200000000000000000000000000000000000000
def wire5 : Nat := wireValue29
def wire6 : Nat := wireValue30
def wire7 : Nat := 0x8001000200040008001000200040008001000000000000000000000000000000000000000
def wire8 : Nat := wireValue31
def wire9 : Nat := wireValue32
def b1Inputs : List Nat := [wire0,rw1,rw2,rw3,rw4,rw6,rw7,rw8,rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1False : guidedNode 10 0 2 b1Inputs=false := guided_range 9 2 b1Inputs [33,5,15,17] (by decide)
  (negativeBlock4 (negativeEnd))
def b2Inputs : List Nat := [wire1,rw6,rw1,rw2,rw3,rw4,rw5,rw7,rw8,rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2False : guidedNode 10 0 1 b2Inputs=false := guided_range 9 1 b2Inputs [16,18,19,14] (by decide)
  (negativeBlock4 (negativeEnd))
def b3Inputs : List Nat := [wire2,rw1,rw2,rw3,rw4,rw5,rw6,rw8,rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3False : guidedNode 10 0 2 b3Inputs=false := guided_range 9 2 b3Inputs [29,13,18] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def b4Inputs : List Nat := [wire3,rw1,rw2,rw3,rw4,rw5,rw6,rw7,rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4False : guidedNode 10 0 2 b4Inputs=false := guided_range 9 2 b4Inputs [28,14,14,19,6] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b5Inputs : List Nat := [wire4,rw0,rw1,rw2,rw3,rw4,rw5,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5False : guidedNode 10 0 1 b5Inputs=false := guided_range 9 1 b5Inputs [21,18,19] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def b6Inputs : List Nat := [wire5,rw0,rw2,rw3,rw4,rw5,rw6,rw8,rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6False : guidedNode 10 0 2 b6Inputs=false := guided_range 9 2 b6Inputs [32,22,3] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def b7Inputs : List Nat := [wire6,rw0,rw2,rw3,rw4,rw5,rw6,rw7,rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7False : guidedNode 10 0 2 b7Inputs=false := guided_range 9 2 b7Inputs [23,7,1,16,10,7,20] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
def b8Inputs : List Nat := [wire7,rw1,rw0,rw2,rw3,rw4,rw5,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8False : guidedNode 10 0 1 b8Inputs=false := guided_range 9 1 b8Inputs [27,17,12] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def b9Inputs : List Nat := [wire8,rw0,rw1,rw3,rw4,rw5,rw7,rw8,rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9False : guidedNode 10 0 2 b9Inputs=false := guided_range 9 2 b9Inputs [23,2,5,4,4,19,10] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
def b10Inputs : List Nat := [wire9,rw0,rw1,rw3,rw4,rw5,rw6,rw7,rw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10False : guidedNode 10 0 2 b10Inputs=false := guided_range 9 2 b10Inputs [26,20,5,5,3,19] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootFalse : guidedRoot 10 0 2 ws_131=false := guided_start 10 2 ws_131 [1,1,6,1,1,1,1,1,5,1,2,1,1,1,1,1,3,3,10,1,2,1,1,1,1,1,11,1,1,1,5,1,1,1,1,9,1,1,4,1,4,1,1,1,6,12,5,7,5,1] (by decide)
  (⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) b1False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b2False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b3False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b4False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b5False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b6False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b7False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b8False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b9False,negativeBlock2 (⟨oneNegative (by decide +kernel) b10False,⟨checkedFalse,negativeBlock8 (negativeBlock8 (negativeEnd))⟩⟩)⟩)⟩⟩⟩⟩)⟩⟩)⟩⟩⟩⟩)⟩⟩⟩⟩⟩⟩)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (norm : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=0) (hw : ∀ u,u∈ws_131 ↔ u∈inputs836.toFinset ∧ used fullM L u) : False := by
  have hit := guidedRoot_complete 10 L _ ws_131 2 (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht norm hl (by decide) hw (by rw [nt]; decide)
  rw [nt,rootFalse] at hit
  contradiction
end Table.GuidedCase131

namespace Table.GuidedCase20
open Core.Live Table.Live Table.Stronger Table.FirstGate
def wire0 : Nat := wireValue33
def wire1 : Nat := 0x801f003e007c00f801f003e007c00f801f003fffffffffffffffc0000000000000000007fff
def wire2 : Nat := wireValue26
def wire3 : Nat := wireValue31
def wire4 : Nat := 0x7fff
def wire5 : Nat := 0xe001c0038007000e001c0038007000e001c000000000000000000000000001fffffffffff
def wire6 : Nat := wireValue30
def wire7 : Nat := wireValue32
def wire8 : Nat := wireValue27
def wire9 : Nat := wireValue28
def wire10 : Nat := 0x80e101c2038407080e101c2038407080e101c3ffffffffffffffc00000000001fffffff8000
def wire11 : Nat := 0x1fffc000000000000003fff8000
def wire12 : Nat := 0x3fff8000
def wire13 : Nat := 0x1fffc0000000
def wire14 : Nat := wireValue29
def wire15 : Nat := 0xfffe00000000000
def wire16 : Nat := 0x7fff000000000000000
def wire17 : Nat := 0xf801f003e007c00f801f003e007c00f801f003ffffffffffffffffff8000000000000000000
def wire18 : Nat := 0x3fff800000000003fff8000000000000000000
def wire19 : Nat := wireValue34
def wire20 : Nat := wireValue35
def wire21 : Nat := wireValue36
def wire22 : Nat := 0x3fff8000000000000000000
def wire23 : Nat := 0x1fffc0000000000000000000000
def wire24 : Nat := 0xfffe00000000000000000000000000
def wire25 : Nat := 0x7fff000000000000000000000000000000
def wire26 : Nat := 0x3fff8000000000000000000000000000000000
def wire27 : Nat := 0x190232046408c81190232046408c81190232040000000fffffffc0000000fffffffffffffff
def wire28 : Nat := 0x2826504ca0994132826504ca0994132826504c0007fff0001fffc0007ffffffe0003fff8000
def b1Inputs : List Nat := [wire0,rw1,rw2,rw3,rw4,rw5,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1False : guidedNode 10 0 2 b1Inputs=false := guided_range 9 2 b1Inputs [8,1,10,2,11,3,1,1,8,1,5,1,11,18] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeEnd))))
def b2Inputs : List Nat := [wire1,rw4,rw1,rw2,rw3,rw5,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2False : guidedNode 10 0 2 b2Inputs=false := guided_range 9 2 b2Inputs [8,1,17,7] (by decide)
  (negativeBlock4 (negativeEnd))
def b3Inputs : List Nat := [wire2,rw5,rw1,rw2,rw3,rw4,rw6,rw7,rw8]
def b4Inputs : List Nat := [wire3,wire2,rw5,rw1,rw3,rw4,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4False : guidedNode 9 0 2 b4Inputs=false := guided_range 8 2 b4Inputs [25,15,10] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3False : guidedNode 10 0 2 b3Inputs=false := guided_range 9 2 b3Inputs [11,6,5,8,6,5,5,5,1,1,1,18] (by decide)
  (negativeBlock2 (negativeBlock8 (⟨oneNegative (by decide +kernel) b4False,⟨checkedFalse,negativeEnd⟩⟩)))
def b5Inputs : List Nat := [wire2,rw0,rw1,rw2,rw3,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5False : guidedNode 10 0 2 b5Inputs=false := guided_range 9 2 b5Inputs [37,14,8] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def b6Inputs : List Nat := [wire2,rw1,rw2,rw3,rw4,rw6,rw7,rw8]
def b7Inputs : List Nat := [wire3,wire2,rw1,rw3,rw4,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7False : guidedNode 9 0 3 b7Inputs=false := guided_range 8 3 b7Inputs [15,8,7] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6False : guidedNode 10 0 3 b6Inputs=false := guided_range 9 3 b6Inputs [1,5,3,3,5,4,4,1,1,1,2,1,6,1,3,5] (by decide)
  (⟨checkedFalse,negativeBlock8 (⟨oneNegative (by decide +kernel) b7False,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)⟩)
def b8Inputs : List Nat := [wire4,rw0,rw6,rw1,rw2,rw3,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8False : guidedNode 10 0 1 b8Inputs=false := guided_range 9 1 b8Inputs [14,17,22,11,3] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b9Inputs : List Nat := [wire4,rw6,rw1,rw2,rw3,rw4,rw5,rw7,rw8]
def b10Inputs : List Nat := [wire5,rw6,rw2,rw3,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10False : guidedNode 9 0 2 b10Inputs=false := guided_range 8 2 b10Inputs [17,10,15,18,3] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b11Inputs : List Nat := [wire6,wire4,rw6,rw2,rw3,rw4,rw5,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11False : guidedNode 9 0 2 b11Inputs=false := guided_range 8 2 b11Inputs [9,21,25,8] (by decide)
  (negativeBlock4 (negativeEnd))
def b12Inputs : List Nat := [wire7,wire4,rw6,rw1,rw3,rw4,rw5,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12False : guidedNode 9 0 2 b12Inputs=false := guided_range 8 2 b12Inputs [24,18,17] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9False : guidedNode 10 0 2 b9Inputs=false := guided_range 9 2 b9Inputs [2,1,1,7,4,2,4,1,1,1,6,1,8,11,5,2,1,11,1,6,7,1,11] (by decide)
  (negativeBlock2 (⟨oneNegative (by decide +kernel) b10False,⟨checkedFalse,negativeBlock4 (negativeBlock8 (⟨oneNegative (by decide +kernel) b11False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b12False,negativeBlock4 (negativeEnd)⟩⟩⟩))⟩⟩))
def b13Inputs : List Nat := [wire8,rw7,rw1,rw2,rw3,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13False : guidedNode 10 0 2 b13Inputs=false := guided_range 9 2 b13Inputs [18,12,18,7] (by decide)
  (negativeBlock4 (negativeEnd))
def b14Inputs : List Nat := [wire8,rw1,rw2,rw3,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14False : guidedNode 10 0 3 b14Inputs=false := guided_range 9 3 b14Inputs [3,4,4,1,5,5,1,1,3,1,6] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeEnd))⟩)
def b15Inputs : List Nat := [wire9,rw8,rw1,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15False : guidedNode 10 0 2 b15Inputs=false := guided_range 9 2 b15Inputs [15,6,2,2,2,2,12,12,11,6,9] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeEnd))⟩)
def b16Inputs : List Nat := [wire9,rw0,rw1,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16False : guidedNode 10 0 2 b16Inputs=false := guided_range 9 2 b16Inputs [24,6,19,12,11] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b17Inputs : List Nat := [wire9,rw1,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17False : guidedNode 10 0 3 b17Inputs=false := guided_range 9 3 b17Inputs [2,1,3,1,5,6,5,2,1,5,3,6,2,1,6,2,2] (by decide)
  (⟨checkedFalse,negativeBlock8 (negativeBlock8 (negativeEnd))⟩)
def b18Inputs : List Nat := [wire10,rw4,rw0,rw2,rw3,rw5,rw6,rw7,rw8]
def b19Inputs : List Nat := [wire11,wire10,rw5,rw4,rw0,rw2,rw3,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19False : guidedNode 9 0 0 b19Inputs=false := guided_range 8 0 b19Inputs [10,9,3] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18False : guidedNode 10 0 2 b18Inputs=false := guided_range 9 2 b18Inputs [4,1,23] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) b19False,⟨checkedFalse,negativeEnd⟩⟩⟩)
def b20Inputs : List Nat := [wire12,rw1,rw5,rw0,rw2,rw3,rw4,rw6,rw7,rw8]
def b21Inputs : List Nat := [wire0,wire12,rw5,rw2,rw3,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21False : guidedNode 9 0 1 b21Inputs=false := guided_range 8 1 b21Inputs [13,15,13,8] (by decide)
  (negativeBlock4 (negativeEnd))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20False : guidedNode 10 0 1 b20Inputs=false := guided_range 9 1 b20Inputs [5,1,11,3,3,3,1,7,1,2,1,9,3,1,3,1,6,5] (by decide)
  (negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) b21False,⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeEnd))⟩⟩)))
def b22Inputs : List Nat := [wire13,rw1,rw6,rw0,rw2,rw3,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22False : guidedNode 10 0 1 b22Inputs=false := guided_range 9 1 b22Inputs [14,18,13,17] (by decide)
  (negativeBlock4 (negativeEnd))
def b23Inputs : List Nat := [wire14,rw1,rw0,rw2,rw3,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b23False : guidedNode 10 0 2 b23Inputs=false := guided_range 9 2 b23Inputs [25,13,5] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def b24Inputs : List Nat := [wire14,rw0,rw2,rw3,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24False : guidedNode 10 0 3 b24Inputs=false := guided_range 9 3 b24Inputs [3,5,1,1,6,6,1,3,4,1] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeEnd)))
def b25Inputs : List Nat := [wire6,rw8,rw0,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b25False : guidedNode 10 0 2 b25Inputs=false := guided_range 9 2 b25Inputs [21,4,4,11,2,9,10,13] (by decide)
  (negativeBlock8 (negativeEnd))
def b26Inputs : List Nat := [wire6,rw1,rw0,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b26False : guidedNode 10 0 2 b26Inputs=false := guided_range 9 2 b26Inputs [4,3,2,13,4,2,4,4,2,1,1,3,2,3,5,1,12,9,2] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeBlock8 (negativeEnd)))⟩)
def b27Inputs : List Nat := [wire6,rw0,rw2,rw3,rw4,rw5,rw6,rw7]
def b28Inputs : List Nat := [wire8,wire6,rw2,rw3,rw4,rw5,rw6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b28False : guidedNode 9 0 3 b28Inputs=false := guided_range 8 3 b28Inputs [10,10,5,3] (by decide)
  (negativeBlock4 (negativeEnd))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b27False : guidedNode 10 0 3 b27Inputs=false := guided_range 9 3 b27Inputs [2,1,3,1,3,1,2,6,2,1,2,1,1,1,4,1,1,5,1,1,1,2,2,1,6,2,1,1] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeBlock8 (⟨oneNegative (by decide +kernel) b28False,negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeEnd)))⟩))⟩)
def b29Inputs : List Nat := [wire15,rw2,rw5,rw0,rw1,rw3,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b29False : guidedNode 10 0 1 b29Inputs=false := guided_range 9 1 b29Inputs [14,17,20,12] (by decide)
  (negativeBlock4 (negativeEnd))
def b30Inputs : List Nat := [wire3,rw6,rw0,rw1,rw3,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b30False : guidedNode 10 0 2 b30Inputs=false := guided_range 9 2 b30Inputs [20,4,5,4,5,2,1,14] (by decide)
  (negativeBlock8 (negativeEnd))
def b31Inputs : List Nat := [wire3,rw2,rw0,rw1,rw3,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b31False : guidedNode 10 0 2 b31Inputs=false := guided_range 9 2 b31Inputs [26,8,10,10] (by decide)
  (negativeBlock4 (negativeEnd))
def b32Inputs : List Nat := [wire3,rw0,rw1,rw3,rw4,rw5,rw7,rw8]
def b33Inputs : List Nat := [wire4,wire3,rw1,rw3,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b33False : guidedNode 9 0 2 b33Inputs=false := guided_range 8 2 b33Inputs [13,28,13,12] (by decide)
  (negativeBlock4 (negativeEnd))
def b34Inputs : List Nat := [wire8,wire3,rw1,rw3,rw4,rw5,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b34False : guidedNode 9 0 3 b34Inputs=false := guided_range 8 3 b34Inputs [13,11,2] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def b35Inputs : List Nat := [wire14,wire3,rw0,rw3,rw4,rw5,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b35False : guidedNode 9 0 3 b35Inputs=false := guided_range 8 3 b35Inputs [9,10,6] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b32False : guidedNode 10 0 3 b32Inputs=false := guided_range 9 3 b32Inputs [1,1,3,3,2,1,3,5,1,1,1,4,1,1,1,1,1,4,6,1,1] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) b33False,negativeBlock8 (⟨oneNegative (by decide +kernel) b34False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b35False,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)⟩⟩)⟩⟩)
def b36Inputs : List Nat := [wire16,rw2,rw7,rw0,rw1,rw3,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b36False : guidedNode 10 0 1 b36Inputs=false := guided_range 9 1 b36Inputs [14,17,21,13] (by decide)
  (negativeBlock4 (negativeEnd))
def b37Inputs : List Nat := [wire7,rw8,rw0,rw1,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b37False : guidedNode 10 0 2 b37Inputs=false := guided_range 9 2 b37Inputs [24,13,16,13] (by decide)
  (negativeBlock4 (negativeEnd))
def b38Inputs : List Nat := [wire7,rw2,rw0,rw1,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b38False : guidedNode 10 0 2 b38Inputs=false := guided_range 9 2 b38Inputs [18,10,1,8,5,9,14,9] (by decide)
  (negativeBlock8 (negativeEnd))
def b39Inputs : List Nat := [wire7,rw0,rw1,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b39False : guidedNode 10 0 3 b39Inputs=false := guided_range 9 3 b39Inputs [5,1,4,4,5,1,2,2,3,5,3,1,1,5,2,1,4,2,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeBlock8 (negativeEnd)))⟩)
def b40Inputs : List Nat := [wire17,rw4,rw0,rw1,rw2,rw5,rw6,rw7,rw8]
def b41Inputs : List Nat := [wire18,rw4,rw0,rw1,rw2,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b41False : guidedNode 9 0 2 b41Inputs=false := guided_range 8 2 b41Inputs [8,4,19,20,6] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b40False : guidedNode 10 0 2 b40Inputs=false := guided_range 9 2 b40Inputs [13,1,1,1,1] (by decide)
  (⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b41False,⟨checkedFalse,negativeEnd⟩⟩)⟩)
def b42Inputs : List Nat := [wire19,rw0,rw1,rw2,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b42False : guidedNode 10 0 3 b42Inputs=false := guided_range 9 3 b42Inputs [2,1,3,3,3,1,3,2,3,3] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeEnd)))
def b43Inputs : List Nat := [wire20,rw6,rw0,rw1,rw2,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b43False : guidedNode 10 0 2 b43Inputs=false := guided_range 9 2 b43Inputs [17,5,8] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
def b44Inputs : List Nat := [wire20,rw0,rw1,rw2,rw4,rw5,rw7,rw8]
def b45Inputs : List Nat := [wire4,wire20,rw1,rw2,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b45False : guidedNode 9 0 2 b45Inputs=false := guided_range 8 2 b45Inputs [17,28,18] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b44False : guidedNode 10 0 3 b44Inputs=false := guided_range 9 3 b44Inputs [1,1,5,5,4,3,5] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) b45False,⟨checkedFalse,negativeBlock4 (negativeEnd)⟩⟩⟩)
def b46Inputs : List Nat := [wire21,rw0,rw1,rw2,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b46False : guidedNode 10 0 3 b46Inputs=false := guided_range 9 3 b46Inputs [6,4,3,3,2,6] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
def b47Inputs : List Nat := [wire22,rw3,rw8,rw0,rw1,rw2,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b47False : guidedNode 10 0 1 b47Inputs=false := guided_range 9 1 b47Inputs [8,27,13,20,2] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b48Inputs : List Nat := [wire22,rw8,rw0,rw1,rw2,rw4,rw5,rw6,rw7]
def b49Inputs : List Nat := [wire3,wire22,rw8,rw0,rw1,rw4,rw5,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b49False : guidedNode 9 0 2 b49Inputs=false := guided_range 8 2 b49Inputs [19,15,9] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b48False : guidedNode 10 0 2 b48Inputs=false := guided_range 9 2 b48Inputs [1,1,1,1,5,2,2,1,3,3,6,1,4,1,4,2,1,8,6,2,1,15,8,1,11] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (⟨oneNegative (by decide +kernel) b49False,⟨checkedFalse,negativeEnd⟩⟩))))⟩)
def b50Inputs : List Nat := [wire23,rw4,rw5,rw0,rw1,rw2,rw3,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b50False : guidedNode 10 0 1 b50Inputs=false := guided_range 9 1 b50Inputs [8,12,21,9,10] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b51Inputs : List Nat := [wire24,rw4,rw6,rw0,rw1,rw2,rw3,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b51False : guidedNode 10 0 1 b51Inputs=false := guided_range 9 1 b51Inputs [8,12,23,9,8] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b52Inputs : List Nat := [wire25,rw4,rw7,rw0,rw1,rw2,rw3,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b52False : guidedNode 10 0 1 b52Inputs=false := guided_range 9 1 b52Inputs [8,12,24,9,7] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b53Inputs : List Nat := [wire26,rw4,rw8,rw0,rw1,rw2,rw3,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b53False : guidedNode 10 0 1 b53Inputs=false := guided_range 9 1 b53Inputs [8,12,16,13,11] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
def b54Inputs : List Nat := [wire27,rw5,rw6,rw0,rw1,rw2,rw3,rw4,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b54False : guidedNode 10 0 1 b54Inputs=false := guided_range 9 1 b54Inputs [6,1,30,6] (by decide)
  (negativeBlock4 (negativeEnd))
def b55Inputs : List Nat := [wire28,rw5,rw0,rw1,rw2,rw3,rw4,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b55False : guidedNode 10 0 2 b55Inputs=false := guided_range 9 2 b55Inputs [7,8,14,7,4,4] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootFalse : guidedRoot 10 0 3 ws_20=false := guided_start 10 3 ws_20 [1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) b1False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b2False,negativeBlock2 (⟨oneNegative (by decide +kernel) b3False,⟨oneNegative (by decide +kernel) b5False,⟨oneNegative (by decide +kernel) b6False,⟨oneNegative (by decide +kernel) b8False,⟨oneNegative (by decide +kernel) b9False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b13False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b14False,negativeBlock2 (⟨oneNegative (by decide +kernel) b15False,⟨oneNegative (by decide +kernel) b16False,⟨oneNegative (by decide +kernel) b17False,negativeBlock2 (⟨oneNegative (by decide +kernel) b18False,⟨oneNegative (by decide +kernel) b20False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b22False,negativeBlock4 (⟨oneNegative (by decide +kernel) b23False,⟨oneNegative (by decide +kernel) b24False,negativeBlock2 (⟨oneNegative (by decide +kernel) b25False,⟨oneNegative (by decide +kernel) b26False,⟨oneNegative (by decide +kernel) b27False,negativeBlock2 (⟨oneNegative (by decide +kernel) b29False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b30False,⟨oneNegative (by decide +kernel) b31False,⟨oneNegative (by decide +kernel) b32False,⟨oneNegative (by decide +kernel) b36False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b37False,⟨oneNegative (by decide +kernel) b38False,⟨oneNegative (by decide +kernel) b39False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b40False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b42False,negativeBlock2 (⟨oneNegative (by decide +kernel) b43False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b44False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b46False,⟨oneNegative (by decide +kernel) b47False,⟨oneNegative (by decide +kernel) b48False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b50False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b51False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b52False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b53False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b54False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b55False,negativeBlock4 (negativeEnd)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)⟩⟩⟩⟩)⟩)⟩⟩⟩⟩⟩⟩)⟩⟩⟩⟩⟩)⟩⟩)⟩⟩⟩)⟩⟩)⟩⟩⟩⟩)⟩⟩⟩)⟩⟩⟩)⟩⟩⟩⟩⟩⟩)⟩⟩⟩⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (norm : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=0) (hw : ∀ u,u∈ws_20 ↔ u∈inputs836.toFinset ∧ used fullM L u) : False := by
  have hit := guidedRoot_complete 10 L _ ws_20 3 (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht norm hl (by decide) hw (by rw [nt]; decide)
  rw [nt,rootFalse] at hit
  contradiction
end Table.GuidedCase20

namespace Table.Stronger
open Core.Live Table.FirstGate

theorem guided_range_pos (k t e : Nat) (ws : List Nat) (bs us : List Nat) (ng : isGoal ws=false)
    (hb : negativeRanges (guidedNode k (t+1)) (kidsBin true e ws) bs 0)
    (hu : negativeRanges (guidedNode k t) (kidsUn (Nat.ble 1 t) e ws) us 0) :
    guidedNode (k+1) (t+1) e ws=false := by
  have b := closeRanges _ _ bs 0 hb
  have u := closeRanges _ _ us 0 hu
  simp only [List.drop_zero] at b u
  rw [guidedNode]
  split
  · rw [ng]
    change Bool.rec _ true (anyK (guidedNode k (t+1)) (kidsBin true e ws)) = false
    rw [b]
    exact u
  · rfl

theorem guided_start_pos (k t e : Nat) (ws : List Nat) (bs us : List Nat) (ng : isGoal ws=false)
    (hb : negativeRanges (guidedNode k (t+1)) (kidsBinRoot true e ws) bs 0)
    (hu : negativeRanges (guidedNode k t) (kidsUnRoot (Nat.ble 1 t) e ws) us 0) :
    guidedRoot k (t+1) e ws=false := by
  have b := closeRanges _ _ bs 0 hb
  have u := closeRanges _ _ us 0 hu
  simp only [List.drop_zero] at b u
  unfold guidedRoot
  rw [ng]
  change Bool.rec _ true (anyK (guidedNode k (t+1)) (kidsBinRoot true e ws)) = false
  rw [b]
  exact u

end Table.Stronger

namespace Table.GuidedCase21
open Core.Live Table.Live Table.Stronger Table.FirstGate
def wire0 : Nat := wireValue33
def wire1 : Nat := wireValue26
def wire2 : Nat := wireValue31
def wire3 : Nat := 0x7fff
def wire4 : Nat := wireValue27
def wire5 : Nat := wireValue28
def wire6 : Nat := 0x3fff8000
def wire7 : Nat := 0x8e211c4238847108e211c4238847108e211c400000000001fffc0000000fffffffffff8000
def wire8 : Nat := wireValue29
def wire9 : Nat := wireValue30
def wire10 : Nat := wireValue32
def wire11 : Nat := wireValue34
def wire12 : Nat := wireValue35
def wire13 : Nat := wireValue36
def wire14 : Nat := 0x3fff8000000000000000000
def b1Inputs : List Nat := [wire0,rw1,rw2,rw3,rw4,rw5,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1False : guidedNode 10 1 1 b1Inputs=false := guided_range_pos 9 0 1 b1Inputs [17,6,10,7,7,8,24] [9] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b2Inputs : List Nat := [wire0,rw0,rw2,rw3,rw4,rw5,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2False : guidedNode 10 1 1 b2Inputs=false := guided_range_pos 9 0 1 b2Inputs [17,3,13,10,5,6,26] [2] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b3Inputs : List Nat := [wire1,rw5,rw1,rw2,rw3,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3False : guidedNode 10 1 1 b3Inputs=false := guided_range_pos 9 0 1 b3Inputs [2,1,25,9,15,11,11] [10] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b4Inputs : List Nat := [wire1,rw0,rw1,rw2,rw3,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4False : guidedNode 10 1 1 b4Inputs=false := guided_range_pos 9 0 1 b4Inputs [36,20,4] [10] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b5Inputs : List Nat := [wire1,rw1,rw2,rw3,rw4,rw6,rw7,rw8]
def b6Inputs : List Nat := [wire2,wire1,rw1,rw3,rw4,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6False : guidedNode 9 1 2 b6Inputs=false := guided_range_pos 8 0 2 b6Inputs [32,19] [7] (by decide)
  (negativeBlock2 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5False : guidedNode 10 1 2 b5Inputs=false := guided_range_pos 9 0 2 b5Inputs [7,12,7,9,9,1,1,9,6,5,11,2] [7,1] (by decide)
  (negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) b6False,⟨checkedFalse,negativeBlock4 (negativeEnd)⟩⟩)))
  (negativeBlock2 (negativeEnd))
def b7Inputs : List Nat := [wire3,rw6,rw1,rw2,rw3,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7False : guidedNode 10 1 1 b7Inputs=false := guided_range_pos 9 0 1 b7Inputs [2,1,12,3,4,20,3,1,6,1,15] [9] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeEnd))⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b8Inputs : List Nat := [wire4,rw7,rw1,rw2,rw3,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8False : guidedNode 10 1 1 b8Inputs=false := guided_range_pos 9 0 1 b8Inputs [26,13,21] [10] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b9Inputs : List Nat := [wire4,rw1,rw2,rw3,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9False : guidedNode 10 1 2 b9Inputs=false := guided_range_pos 9 0 2 b9Inputs [5,11,10,14,5,1,11] [6,2] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩)
  (negativeBlock2 (negativeEnd))
def b10Inputs : List Nat := [wire5,rw8,rw1,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10False : guidedNode 10 1 1 b10Inputs=false := guided_range_pos 9 0 1 b10Inputs [25,4,6,23,21,1] [10] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (⟨checkedFalse,negativeEnd⟩)
def b11Inputs : List Nat := [wire5,rw0,rw1,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11False : guidedNode 10 1 1 b11Inputs=false := guided_range_pos 9 0 1 b11Inputs [7,19,15,19,14] [10] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b12Inputs : List Nat := [wire5,rw1,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12False : guidedNode 10 1 2 b12Inputs=false := guided_range_pos 9 0 2 b12Inputs [4,4,3,7,8,11,4,2,1,9,6,9,1,12,3,4] [7,1] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeEnd)))
  (negativeBlock2 (negativeEnd))
def b13Inputs : List Nat := [wire6,rw5,rw0,rw2,rw3,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13False : guidedNode 10 1 1 b13Inputs=false := guided_range_pos 9 0 1 b13Inputs [18,27,12,14] [] (by decide)
  (negativeBlock4 (negativeEnd))
  (negativeEnd)
def b14Inputs : List Nat := [wire7,rw5,rw0,rw2,rw3,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14False : guidedNode 10 1 1 b14Inputs=false := guided_range_pos 9 0 1 b14Inputs [27,26,20] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (negativeEnd)
def b15Inputs : List Nat := [wire8,rw0,rw2,rw3,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15False : guidedNode 10 1 2 b15Inputs=false := guided_range_pos 9 0 2 b15Inputs [6,11,16,11,11] [7,1] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def b16Inputs : List Nat := [wire9,rw8,rw0,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16False : guidedNode 10 1 1 b16Inputs=false := guided_range_pos 9 0 1 b16Inputs [24,7,15,8,9,13] [10] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (⟨checkedFalse,negativeEnd⟩)
def b17Inputs : List Nat := [wire9,rw1,rw0,rw2,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17False : guidedNode 10 1 1 b17Inputs=false := guided_range_pos 9 0 1 b17Inputs [8,19,9,7,16,14] [10] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeEnd)))
  (⟨checkedFalse,negativeEnd⟩)
def b18Inputs : List Nat := [wire9,rw0,rw2,rw3,rw4,rw5,rw6,rw7]
def b19Inputs : List Nat := [wire4,wire9,rw2,rw3,rw4,rw5,rw6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19False : guidedNode 9 1 2 b19Inputs=false := guided_range_pos 8 0 2 b19Inputs [26,16] [7] (by decide)
  (negativeBlock2 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18False : guidedNode 10 1 2 b18Inputs=false := guided_range_pos 9 0 2 b18Inputs [3,1,2,5,3,7,6,7,3,4,1,1,1,9,2,8,1,1,4,1,11,3,1,3,1] [5,3] (by decide)
  (negativeBlock4 (negativeBlock8 (⟨oneNegative (by decide +kernel) b19False,negativeBlock4 (negativeBlock8 (negativeEnd))⟩)))
  (negativeBlock2 (negativeEnd))
def b20Inputs : List Nat := [wire2,rw6,rw0,rw1,rw3,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20False : guidedNode 10 1 1 b20Inputs=false := guided_range_pos 9 0 1 b20Inputs [35,16,9] [10] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b21Inputs : List Nat := [wire2,rw0,rw1,rw3,rw4,rw5,rw7,rw8]
def b22Inputs : List Nat := [wire4,wire2,rw1,rw3,rw4,rw5,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22False : guidedNode 9 1 2 b22Inputs=false := guided_range_pos 8 0 2 b22Inputs [24,19] [7] (by decide)
  (negativeBlock2 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21False : guidedNode 10 1 2 b21Inputs=false := guided_range_pos 9 0 2 b21Inputs [1,1,10,9,10,1,1,1,8,1,1,5,5,11,4] [5,3] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) b22False,⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeEnd))⟩⟩))⟩)
  (negativeBlock2 (negativeEnd))
def b23Inputs : List Nat := [wire10,rw8,rw0,rw1,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b23False : guidedNode 10 1 1 b23Inputs=false := guided_range_pos 9 0 1 b23Inputs [35,17,19] [10] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b24Inputs : List Nat := [wire10,rw2,rw0,rw1,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24False : guidedNode 10 1 1 b24Inputs=false := guided_range_pos 9 0 1 b24Inputs [18,8,8,19,18] [10] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b25Inputs : List Nat := [wire10,rw0,rw1,rw3,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b25False : guidedNode 10 1 2 b25Inputs=false := guided_range_pos 9 0 2 b25Inputs [6,5,7,10,5,1,4,4,8,9,1,1,8,1,10,4,1] [6,2] (by decide)
  (⟨checkedFalse,negativeBlock8 (negativeBlock8 (negativeEnd))⟩)
  (negativeBlock2 (negativeEnd))
def b26Inputs : List Nat := [wire11,rw0,rw1,rw2,rw4,rw6,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b26False : guidedNode 10 1 2 b26Inputs=false := guided_range_pos 9 0 2 b26Inputs [5,4,11,13,7] [6,2] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
  (negativeBlock2 (negativeEnd))
def b27Inputs : List Nat := [wire12,rw0,rw1,rw2,rw4,rw5,rw7,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b27False : guidedNode 10 1 2 b27Inputs=false := guided_range_pos 9 0 2 b27Inputs [3,9,17,11] [8] (by decide)
  (negativeBlock4 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
def b28Inputs : List Nat := [wire13,rw0,rw1,rw2,rw4,rw5,rw6,rw8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b28False : guidedNode 10 1 2 b28Inputs=false := guided_range_pos 9 0 2 b28Inputs [9,11,22] [8] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
  (⟨checkedFalse,negativeEnd⟩)
def b29Inputs : List Nat := [wire14,rw8,rw0,rw1,rw2,rw4,rw5,rw6,rw7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b29False : guidedNode 10 1 1 b29Inputs=false := guided_range_pos 9 0 1 b29Inputs [11,7,4,3,10,8,10,12] [9] (by decide)
  (negativeBlock8 (negativeEnd))
  (⟨checkedFalse,negativeEnd⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootFalse : guidedRoot 10 1 2 ws_21=false := guided_start_pos 10 0 2 ws_21 [1,1,1,1,1,2,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,2,1,1,3,1,1,1,3,1,1,1,1,1,3,1,3,1,3,1,3,1,3,1,1,1,1,1,1,1,1,3,1,1,1,2,1] [1,1,1,1,2,1,1,1] (by decide)
  (⟨checkedFalse,⟨oneNegative (by decide +kernel) b1False,⟨oneNegative (by decide +kernel) b2False,negativeBlock8 (⟨oneNegative (by decide +kernel) b3False,⟨oneNegative (by decide +kernel) b4False,⟨oneNegative (by decide +kernel) b5False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b7False,⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) b8False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b9False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b10False,⟨oneNegative (by decide +kernel) b11False,⟨oneNegative (by decide +kernel) b12False,⟨checkedFalse,negativeBlock4 (⟨oneNegative (by decide +kernel) b13False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b14False,⟨checkedFalse,negativeBlock8 (⟨oneNegative (by decide +kernel) b15False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b16False,⟨oneNegative (by decide +kernel) b17False,⟨oneNegative (by decide +kernel) b18False,negativeBlock2 (negativeBlock8 (⟨oneNegative (by decide +kernel) b20False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b21False,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) b23False,⟨oneNegative (by decide +kernel) b24False,⟨oneNegative (by decide +kernel) b25False,negativeBlock2 (negativeBlock4 (⟨oneNegative (by decide +kernel) b26False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b27False,⟨checkedFalse,negativeBlock2 (⟨oneNegative (by decide +kernel) b28False,⟨checkedFalse,⟨oneNegative (by decide +kernel) b29False,⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd))))⟩⟩⟩⟩)⟩⟩)⟩⟩))⟩⟩⟩))⟩⟩⟩))⟩⟩⟩)⟩⟩)⟩⟩⟩⟩)⟩⟩⟩⟩)⟩⟩⟩⟩)⟩⟩⟩⟩⟩⟩)⟩⟩⟩)
  (negativeBlock8 (negativeEnd))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (ht : tight fullM inputs836.toFinset L) (norm : normal inputs836.toFinset L) (hl : L.length≤11) (nt : notCount L=1) (hw : ∀ u,u∈ws_21 ↔ u∈inputs836.toFinset ∧ used fullM L u) : False := by
  have hit := guidedRoot_complete 10 L _ ws_21 2 (fun w h => inputs_bounded w (List.mem_toFinset.mp h)) ht norm hl (by decide) hw (by rw [nt]; decide)
  rw [nt,rootFalse] at hit
  contradiction
end Table.GuidedCase21

namespace Table.Live
open Core.Live
theorem hitFalse_3 : guarded_root 10 4 0 Table.Live.ws_3 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_6 : guarded_root 10 3 1 Table.Live.ws_6 = false := by decide +kernel
theorem hitFalse_14 : guarded_root 10 3 1 Table.Live.ws_14 = false := by decide +kernel
theorem hitFalse_18 : guarded_root 10 3 1 Table.Live.ws_18 = false := by decide +kernel
theorem hitFalse_34 : guarded_root 10 3 1 Table.Live.ws_34 = false := by decide +kernel
theorem hitFalse_42 : guarded_root 10 3 1 Table.Live.ws_42 = false := by decide +kernel
theorem hitFalse_49 : guarded_root 10 3 1 Table.Live.ws_49 = false := by decide +kernel
theorem hitFalse_53 : guarded_root 10 3 1 Table.Live.ws_53 = false := by decide +kernel
theorem hitFalse_80 : guarded_root 10 3 1 Table.Live.ws_80 = false := by decide +kernel
theorem hitFalse_84 : guarded_root 10 3 1 Table.Live.ws_84 = false := by decide +kernel
theorem hitFalse_91 : guarded_root 10 2 1 Table.Live.ws_91 = false := by decide +kernel
theorem hitFalse_95 : guarded_root 10 3 1 Table.Live.ws_95 = false := by decide +kernel
theorem hitFalse_99 : guarded_root 10 3 1 Table.Live.ws_99 = false := by decide +kernel
theorem hitFalse_103 : guarded_root 10 3 1 Table.Live.ws_103 = false := by decide +kernel
theorem hitFalse_111 : guarded_root 10 3 1 Table.Live.ws_111 = false := by decide +kernel
theorem hitFalse_120 : guarded_root 10 2 1 Table.Live.ws_120 = false := by decide +kernel
end Table.Live

namespace Table.Projection105
open Table.FirstGate Core.Live Table.Live
def avail : List Nat := [Restrict0.v2, Restrict0.v3, Restrict0.v4, Restrict0.v6, Restrict0.v7, Restrict0.v8, Restrict0.v9]
def w0 : List Nat := [Restrict0.v2, Restrict0.v3, Restrict0.v4, Restrict0.v6, Restrict0.v7, Restrict0.v8, Restrict0.v9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss0 : guarded_root 9 1 3 w0=false := rootSucc 9 0 3 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] [] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd))))))
  (negativeEnd)
def allowed : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ w ∈ avail.sublists, ∀ t ∈ List.range 2, (decide (w.length+t≤11) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈allowed := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bd : ∀ w ∈ avail, Bounded w := by
  intro w h
  apply Restrict0.bd
  exact (show avail.Sublist Restrict0.basis by decide).subset h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude (P : List Step) (hr : run fullM avail.toFinset P) (len : P.length≤10) (hn : notCount P≤1) : False := by
  obtain ⟨w,t,sub,num,ct,cut,hit⟩ := extractForGateBound 9 avail (by decide) bd P hr len
  have h := cover w (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega)) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true num,cut⟩)
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  · have eq : 9+2-w0.length-1=3 := by decide
    rw [eq,miss0] at hit
    contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (hr : tight fullM Bridge0.inputs.toFinset L) (lim : L.length≤11) (nt : notCount L≤1)
    (hw : ∀ w, w∈ws_105 ↔ w∈Bridge0.inputs.toFinset ∧ used fullM L w) : False := by
  have proper : Bridge0.project fullM≠0 ∧ Bridge0.project fullM≠allM := by rw [Bridge0.mask_target]; decide +kernel
  have incl : ∀ a∈ws_105.toFinset, Bridge0.project a ∈ insert 0 (insert allM avail.toFinset) := by
    intro a ha
    simp only [List.mem_toFinset,ws_105,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [avail,Bridge0.coord_0, Bridge0.coord_2, Bridge0.coord_3, Bridge0.coord_4, Bridge0.coord_6, Bridge0.coord_7, Bridge0.coord_8, Bridge0.coord_9]
  have act : ∀ w∈({rw0} : Finset Nat), w∈ws_105.toFinset ∧ used fullM L w ∧ (Bridge0.project w=0 ∨ Bridge0.project w=allM) := by
    intro w h
    obtain rfl := Finset.mem_singleton.mp h
    have mem : rw0∈ws_105 := by decide
    exact ⟨List.mem_toFinset.mpr mem,((hw _).mp mem).2,Or.inl Bridge0.coord_0⟩
  obtain ⟨P,hp,hnot,hP⟩ := restrict_many_frontier (coordinates_ops _ Bridge0.mask_all) (coord_bounded _ (by decide +kernel)) proper L _ ws_105.toFinset avail.toFinset hr
    (fun w h => ((hw _).mp (List.mem_toFinset.mp h)).1) (fun w h hu => List.mem_toFinset.mpr ((hw w).mpr ⟨h,hu⟩)) incl
    (fun w h => bd w (List.mem_toFinset.mp h)) ({rw0} : Finset Nat) act
  change run (Bridge0.project fullM) avail.toFinset P at hP
  rw [Bridge0.mask_target] at hP
  have hcard : ({rw0} : Finset Nat).card=1 := by decide
  rw [hcard] at hp
  exact exclude P hP (by omega) (by omega)
end Table.Projection105

namespace Table.Projection12
open Table.FirstGate Core.Live Table.Live
def avail : List Nat := [Restrict0.v2, Restrict0.v3, Restrict0.v4, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v8]
def w0 : List Nat := [Restrict0.v2, Restrict0.v3, Restrict0.v4, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss0 : guarded_root 9 1 3 w0=false := rootSucc 9 0 3 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1] [] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeEnd)
def allowed : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ w ∈ avail.sublists, ∀ t ∈ List.range 2, (decide (w.length+t≤11) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈allowed := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bd : ∀ w ∈ avail, Bounded w := by
  intro w h
  apply Restrict0.bd
  exact (show avail.Sublist Restrict0.basis by decide).subset h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude (P : List Step) (hr : run fullM avail.toFinset P) (len : P.length≤10) (hn : notCount P≤1) : False := by
  obtain ⟨w,t,sub,num,ct,cut,hit⟩ := extractForGateBound 9 avail (by decide) bd P hr len
  have h := cover w (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega)) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true num,cut⟩)
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  · have eq : 9+2-w0.length-1=3 := by decide
    rw [eq,miss0] at hit
    contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (hr : tight fullM Bridge0.inputs.toFinset L) (lim : L.length≤11) (nt : notCount L≤1)
    (hw : ∀ w, w∈ws_12 ↔ w∈Bridge0.inputs.toFinset ∧ used fullM L w) : False := by
  have proper : Bridge0.project fullM≠0 ∧ Bridge0.project fullM≠allM := by rw [Bridge0.mask_target]; decide +kernel
  have incl : ∀ a∈ws_12.toFinset, Bridge0.project a ∈ insert 0 (insert allM avail.toFinset) := by
    intro a ha
    simp only [List.mem_toFinset,ws_12,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [avail,Bridge0.coord_0, Bridge0.coord_2, Bridge0.coord_3, Bridge0.coord_4, Bridge0.coord_5, Bridge0.coord_6, Bridge0.coord_7, Bridge0.coord_8]
  have act : ∀ w∈({rw0} : Finset Nat), w∈ws_12.toFinset ∧ used fullM L w ∧ (Bridge0.project w=0 ∨ Bridge0.project w=allM) := by
    intro w h
    obtain rfl := Finset.mem_singleton.mp h
    have mem : rw0∈ws_12 := by decide
    exact ⟨List.mem_toFinset.mpr mem,((hw _).mp mem).2,Or.inl Bridge0.coord_0⟩
  obtain ⟨P,hp,hnot,hP⟩ := restrict_many_frontier (coordinates_ops _ Bridge0.mask_all) (coord_bounded _ (by decide +kernel)) proper L _ ws_12.toFinset avail.toFinset hr
    (fun w h => ((hw _).mp (List.mem_toFinset.mp h)).1) (fun w h hu => List.mem_toFinset.mpr ((hw w).mpr ⟨h,hu⟩)) incl
    (fun w h => bd w (List.mem_toFinset.mp h)) ({rw0} : Finset Nat) act
  change run (Bridge0.project fullM) avail.toFinset P at hP
  rw [Bridge0.mask_target] at hP
  have hcard : ({rw0} : Finset Nat).card=1 := by decide
  rw [hcard] at hp
  exact exclude P hP (by omega) (by omega)
end Table.Projection12

namespace Table.Projection24
open Table.FirstGate Core.Live Table.Live
def avail : List Nat := [Restrict0.v1, Restrict0.v2, Restrict0.v3, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v9]
def w0 : List Nat := [Restrict0.v1, Restrict0.v2, Restrict0.v3, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss0 : guarded_root 9 1 3 w0=false := rootSucc 9 0 3 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] [] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeEnd)
def allowed : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ w ∈ avail.sublists, ∀ t ∈ List.range 2, (decide (w.length+t≤11) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈allowed := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bd : ∀ w ∈ avail, Bounded w := by
  intro w h
  apply Restrict0.bd
  exact (show avail.Sublist Restrict0.basis by decide).subset h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude (P : List Step) (hr : run fullM avail.toFinset P) (len : P.length≤10) (hn : notCount P≤1) : False := by
  obtain ⟨w,t,sub,num,ct,cut,hit⟩ := extractForGateBound 9 avail (by decide) bd P hr len
  have h := cover w (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega)) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true num,cut⟩)
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  · have eq : 9+2-w0.length-1=3 := by decide
    rw [eq,miss0] at hit
    contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (hr : tight fullM Bridge0.inputs.toFinset L) (lim : L.length≤11) (nt : notCount L≤1)
    (hw : ∀ w, w∈ws_24 ↔ w∈Bridge0.inputs.toFinset ∧ used fullM L w) : False := by
  have proper : Bridge0.project fullM≠0 ∧ Bridge0.project fullM≠allM := by rw [Bridge0.mask_target]; decide +kernel
  have incl : ∀ a∈ws_24.toFinset, Bridge0.project a ∈ insert 0 (insert allM avail.toFinset) := by
    intro a ha
    simp only [List.mem_toFinset,ws_24,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [avail,Bridge0.coord_0, Bridge0.coord_1, Bridge0.coord_2, Bridge0.coord_3, Bridge0.coord_5, Bridge0.coord_6, Bridge0.coord_7, Bridge0.coord_9]
  have act : ∀ w∈({rw0} : Finset Nat), w∈ws_24.toFinset ∧ used fullM L w ∧ (Bridge0.project w=0 ∨ Bridge0.project w=allM) := by
    intro w h
    obtain rfl := Finset.mem_singleton.mp h
    have mem : rw0∈ws_24 := by decide
    exact ⟨List.mem_toFinset.mpr mem,((hw _).mp mem).2,Or.inl Bridge0.coord_0⟩
  obtain ⟨P,hp,hnot,hP⟩ := restrict_many_frontier (coordinates_ops _ Bridge0.mask_all) (coord_bounded _ (by decide +kernel)) proper L _ ws_24.toFinset avail.toFinset hr
    (fun w h => ((hw _).mp (List.mem_toFinset.mp h)).1) (fun w h hu => List.mem_toFinset.mpr ((hw w).mpr ⟨h,hu⟩)) incl
    (fun w h => bd w (List.mem_toFinset.mp h)) ({rw0} : Finset Nat) act
  change run (Bridge0.project fullM) avail.toFinset P at hP
  rw [Bridge0.mask_target] at hP
  have hcard : ({rw0} : Finset Nat).card=1 := by decide
  rw [hcard] at hp
  exact exclude P hP (by omega) (by omega)
end Table.Projection24

namespace Table.Projection4
open Table.FirstGate Core.Live Table.Live
def avail : List Nat := [Restrict0.v1, Restrict0.v2, Restrict0.v4, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v8]
def w0 : List Nat := [Restrict0.v1, Restrict0.v2, Restrict0.v4, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss0 : guarded_root 9 1 3 w0=false := rootSucc 9 0 3 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] [] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd))))))
  (negativeEnd)
def allowed : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ w ∈ avail.sublists, ∀ t ∈ List.range 2, (decide (w.length+t≤11) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈allowed := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bd : ∀ w ∈ avail, Bounded w := by
  intro w h
  apply Restrict0.bd
  exact (show avail.Sublist Restrict0.basis by decide).subset h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude (P : List Step) (hr : run fullM avail.toFinset P) (len : P.length≤10) (hn : notCount P≤1) : False := by
  obtain ⟨w,t,sub,num,ct,cut,hit⟩ := extractForGateBound 9 avail (by decide) bd P hr len
  have h := cover w (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega)) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true num,cut⟩)
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  · have eq : 9+2-w0.length-1=3 := by decide
    rw [eq,miss0] at hit
    contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (hr : tight fullM Bridge0.inputs.toFinset L) (lim : L.length≤11) (nt : notCount L≤1)
    (hw : ∀ w, w∈ws_4 ↔ w∈Bridge0.inputs.toFinset ∧ used fullM L w) : False := by
  have proper : Bridge0.project fullM≠0 ∧ Bridge0.project fullM≠allM := by rw [Bridge0.mask_target]; decide +kernel
  have incl : ∀ a∈ws_4.toFinset, Bridge0.project a ∈ insert 0 (insert allM avail.toFinset) := by
    intro a ha
    simp only [List.mem_toFinset,ws_4,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [avail,Bridge0.coord_0, Bridge0.coord_1, Bridge0.coord_2, Bridge0.coord_4, Bridge0.coord_5, Bridge0.coord_6, Bridge0.coord_7, Bridge0.coord_8]
  have act : ∀ w∈({rw0} : Finset Nat), w∈ws_4.toFinset ∧ used fullM L w ∧ (Bridge0.project w=0 ∨ Bridge0.project w=allM) := by
    intro w h
    obtain rfl := Finset.mem_singleton.mp h
    have mem : rw0∈ws_4 := by decide
    exact ⟨List.mem_toFinset.mpr mem,((hw _).mp mem).2,Or.inl Bridge0.coord_0⟩
  obtain ⟨P,hp,hnot,hP⟩ := restrict_many_frontier (coordinates_ops _ Bridge0.mask_all) (coord_bounded _ (by decide +kernel)) proper L _ ws_4.toFinset avail.toFinset hr
    (fun w h => ((hw _).mp (List.mem_toFinset.mp h)).1) (fun w h hu => List.mem_toFinset.mpr ((hw w).mpr ⟨h,hu⟩)) incl
    (fun w h => bd w (List.mem_toFinset.mp h)) ({rw0} : Finset Nat) act
  change run (Bridge0.project fullM) avail.toFinset P at hP
  rw [Bridge0.mask_target] at hP
  have hcard : ({rw0} : Finset Nat).card=1 := by decide
  rw [hcard] at hp
  exact exclude P hP (by omega) (by omega)
end Table.Projection4

namespace Table.Projection59
open Table.FirstGate Core.Live Table.Live
def avail : List Nat := [Restrict0.v2, Restrict0.v3, Restrict0.v4, Restrict0.v5, Restrict0.v6, Restrict0.v8, Restrict0.v9]
def w0 : List Nat := [Restrict0.v2, Restrict0.v3, Restrict0.v4, Restrict0.v5, Restrict0.v6, Restrict0.v8, Restrict0.v9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss0 : guarded_root 9 1 3 w0=false := rootSucc 9 0 3 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1] [] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd)))))⟩)
  (negativeEnd)
def allowed : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ w ∈ avail.sublists, ∀ t ∈ List.range 2, (decide (w.length+t≤11) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈allowed := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bd : ∀ w ∈ avail, Bounded w := by
  intro w h
  apply Restrict0.bd
  exact (show avail.Sublist Restrict0.basis by decide).subset h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude (P : List Step) (hr : run fullM avail.toFinset P) (len : P.length≤10) (hn : notCount P≤1) : False := by
  obtain ⟨w,t,sub,num,ct,cut,hit⟩ := extractForGateBound 9 avail (by decide) bd P hr len
  have h := cover w (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega)) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true num,cut⟩)
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  · have eq : 9+2-w0.length-1=3 := by decide
    rw [eq,miss0] at hit
    contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (hr : tight fullM Bridge0.inputs.toFinset L) (lim : L.length≤11) (nt : notCount L≤1)
    (hw : ∀ w, w∈ws_59 ↔ w∈Bridge0.inputs.toFinset ∧ used fullM L w) : False := by
  have proper : Bridge0.project fullM≠0 ∧ Bridge0.project fullM≠allM := by rw [Bridge0.mask_target]; decide +kernel
  have incl : ∀ a∈ws_59.toFinset, Bridge0.project a ∈ insert 0 (insert allM avail.toFinset) := by
    intro a ha
    simp only [List.mem_toFinset,ws_59,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [avail,Bridge0.coord_0, Bridge0.coord_2, Bridge0.coord_3, Bridge0.coord_4, Bridge0.coord_5, Bridge0.coord_6, Bridge0.coord_8, Bridge0.coord_9]
  have act : ∀ w∈({rw0} : Finset Nat), w∈ws_59.toFinset ∧ used fullM L w ∧ (Bridge0.project w=0 ∨ Bridge0.project w=allM) := by
    intro w h
    obtain rfl := Finset.mem_singleton.mp h
    have mem : rw0∈ws_59 := by decide
    exact ⟨List.mem_toFinset.mpr mem,((hw _).mp mem).2,Or.inl Bridge0.coord_0⟩
  obtain ⟨P,hp,hnot,hP⟩ := restrict_many_frontier (coordinates_ops _ Bridge0.mask_all) (coord_bounded _ (by decide +kernel)) proper L _ ws_59.toFinset avail.toFinset hr
    (fun w h => ((hw _).mp (List.mem_toFinset.mp h)).1) (fun w h hu => List.mem_toFinset.mpr ((hw w).mpr ⟨h,hu⟩)) incl
    (fun w h => bd w (List.mem_toFinset.mp h)) ({rw0} : Finset Nat) act
  change run (Bridge0.project fullM) avail.toFinset P at hP
  rw [Bridge0.mask_target] at hP
  have hcard : ({rw0} : Finset Nat).card=1 := by decide
  rw [hcard] at hp
  exact exclude P hP (by omega) (by omega)
end Table.Projection59

namespace Table.Projection8
open Table.FirstGate Core.Live Table.Live
def avail : List Nat := [Restrict0.v1, Restrict0.v3, Restrict0.v4, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v8]
def w0 : List Nat := [Restrict0.v1, Restrict0.v3, Restrict0.v4, Restrict0.v5, Restrict0.v6, Restrict0.v7, Restrict0.v8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem miss0 : guarded_root 9 1 3 w0=false := rootSucc 9 0 3 w0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1] [] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeEnd)
def allowed : List (List Nat × Nat) := [(w0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ w ∈ avail.sublists, ∀ t ∈ List.range 2, (decide (w.length+t≤11) && cutFull (Nat.ble 1 t) w)=true → (w,t)∈allowed := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bd : ∀ w ∈ avail, Bounded w := by
  intro w h
  apply Restrict0.bd
  exact (show avail.Sublist Restrict0.basis by decide).subset h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude (P : List Step) (hr : run fullM avail.toFinset P) (len : P.length≤10) (hn : notCount P≤1) : False := by
  obtain ⟨w,t,sub,num,ct,cut,hit⟩ := extractForGateBound 9 avail (by decide) bd P hr len
  have h := cover w (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega)) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true num,cut⟩)
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  · have eq : 9+2-w0.length-1=3 := by decide
    rw [eq,miss0] at hit
    contradiction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original (L : List Step) (hr : tight fullM Bridge0.inputs.toFinset L) (lim : L.length≤11) (nt : notCount L≤1)
    (hw : ∀ w, w∈ws_8 ↔ w∈Bridge0.inputs.toFinset ∧ used fullM L w) : False := by
  have proper : Bridge0.project fullM≠0 ∧ Bridge0.project fullM≠allM := by rw [Bridge0.mask_target]; decide +kernel
  have incl : ∀ a∈ws_8.toFinset, Bridge0.project a ∈ insert 0 (insert allM avail.toFinset) := by
    intro a ha
    simp only [List.mem_toFinset,ws_8,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [avail,Bridge0.coord_0, Bridge0.coord_1, Bridge0.coord_3, Bridge0.coord_4, Bridge0.coord_5, Bridge0.coord_6, Bridge0.coord_7, Bridge0.coord_8]
  have act : ∀ w∈({rw0} : Finset Nat), w∈ws_8.toFinset ∧ used fullM L w ∧ (Bridge0.project w=0 ∨ Bridge0.project w=allM) := by
    intro w h
    obtain rfl := Finset.mem_singleton.mp h
    have mem : rw0∈ws_8 := by decide
    exact ⟨List.mem_toFinset.mpr mem,((hw _).mp mem).2,Or.inl Bridge0.coord_0⟩
  obtain ⟨P,hp,hnot,hP⟩ := restrict_many_frontier (coordinates_ops _ Bridge0.mask_all) (coord_bounded _ (by decide +kernel)) proper L _ ws_8.toFinset avail.toFinset hr
    (fun w h => ((hw _).mp (List.mem_toFinset.mp h)).1) (fun w h hu => List.mem_toFinset.mpr ((hw w).mpr ⟨h,hu⟩)) incl
    (fun w h => bd w (List.mem_toFinset.mp h)) ({rw0} : Finset Nat) act
  change run (Bridge0.project fullM) avail.toFinset P at hP
  rw [Bridge0.mask_target] at hP
  have hcard : ({rw0} : Finset Nat).card=1 := by decide
  rw [hcard] at hp
  exact exclude P hP (by omega) (by omega)
end Table.Projection8

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_114 : guarded_root 10 2 1 ws_114 = false := rootSucc 10 1 1 ws_114 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4] [4,4,4,4,2] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd))))
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_126 : guarded_root 10 2 1 ws_126 = false := rootSucc 10 1 1 ws_126 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2] [4,4,4,4,2] (by decide)
  (⟨checkedFalse,negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd)))⟩)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_129 : guarded_root 10 2 1 ws_129 = false := rootSucc 10 1 1 ws_129 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4] [4,4,4,4,2] (by decide)
  (negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd))))
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_13 : guarded_root 10 2 2 ws_13 = false := rootSucc 10 1 2 ws_13 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1] [4,4,4,4] (by decide)
  (⟨checkedFalse,negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd))))⟩)
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_133 : guarded_root 10 2 0 ws_133 = false := rootSucc 10 1 0 ws_133 [4,4,4,4,4,4,4,4,4,4,4,4,2] [4,4,2] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeBlock8 (negativeEnd))⟩)
  (⟨checkedFalse,negativeBlock2 (negativeEnd)⟩)
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_2 : guarded_root 10 3 1 ws_2 = false := rootSucc 10 2 1 ws_2 [4,4,4,4,4,4,4,4,4,4] [4,4,4,4] (by decide)
  (negativeBlock2 (negativeBlock8 (negativeEnd)))
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_25 : guarded_root 10 2 2 ws_25 = false := rootSucc 10 1 2 ws_25 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3] [4,4,4,4] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_5 : guarded_root 10 2 2 ws_5 = false := rootSucc 10 1 2 ws_5 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4] [4,4,4,4] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd)))⟩)
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_68 : guarded_root 10 2 1 ws_68 = false := rootSucc 10 1 1 ws_68 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2] [4,4,4,4,2] (by decide)
  (⟨checkedFalse,negativeBlock8 (negativeBlock8 (negativeBlock8 (negativeEnd)))⟩)
  (⟨checkedFalse,negativeBlock4 (negativeEnd)⟩)
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_71 : guarded_root 10 2 2 ws_71 = false := rootSucc 10 1 2 ws_71 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1] [4,4,4,4] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_75 : guarded_root 10 2 2 ws_75 = false := rootSucc 10 1 2 ws_75 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4] [4,4,4,4] (by decide)
  (⟨checkedFalse,negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd)))⟩)
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_9 : guarded_root 10 2 2 ws_9 = false := rootSucc 10 1 2 ws_9 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1] [4,4,4,4] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Live
open Table.FirstGate Core.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hitFalse_98 : guarded_root 10 2 2 ws_98 = false := rootSucc 10 1 2 ws_98 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4] [4,4,4,4] (by decide)
  (negativeBlock2 (negativeBlock4 (negativeBlock8 (negativeBlock8 (negativeEnd)))))
  (negativeBlock4 (negativeEnd))
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_10 : guarded_root 10 3 1 Table.Live.ws_10 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_23 : guarded_root 10 3 0 Table.Live.ws_23 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_26 : guarded_root 10 3 1 Table.Live.ws_26 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_30 : guarded_root 10 3 1 Table.Live.ws_30 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_38 : guarded_root 10 3 1 Table.Live.ws_38 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_45 : guarded_root 10 2 1 Table.Live.ws_45 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_57 : guarded_root 10 3 1 Table.Live.ws_57 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_61 : guarded_root 10 3 1 Table.Live.ws_61 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_65 : guarded_root 10 3 1 Table.Live.ws_65 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_72 : guarded_root 10 3 1 Table.Live.ws_72 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_76 : guarded_root 10 3 1 Table.Live.ws_76 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_88 : guarded_root 10 3 1 Table.Live.ws_88 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_107 : guarded_root 10 3 1 Table.Live.ws_107 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_118 : guarded_root 10 3 0 Table.Live.ws_118 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_123 : guarded_root 10 2 1 Table.Live.ws_123 = false := by decide +kernel
end Table.Live

namespace Table.Live
open Core.Live
theorem hitFalse_7 : guarded_root 10 4 0 Table.Live.ws_7 = false := by decide +kernel
theorem hitFalse_11 : guarded_root 10 4 0 Table.Live.ws_11 = false := by decide +kernel
theorem hitFalse_15 : guarded_root 10 4 0 Table.Live.ws_15 = false := by decide +kernel
theorem hitFalse_19 : guarded_root 10 4 0 Table.Live.ws_19 = false := by decide +kernel
theorem hitFalse_27 : guarded_root 10 4 0 Table.Live.ws_27 = false := by decide +kernel
theorem hitFalse_31 : guarded_root 10 4 0 Table.Live.ws_31 = false := by decide +kernel
theorem hitFalse_35 : guarded_root 10 4 0 Table.Live.ws_35 = false := by decide +kernel
theorem hitFalse_39 : guarded_root 10 4 0 Table.Live.ws_39 = false := by decide +kernel
theorem hitFalse_43 : guarded_root 10 4 0 Table.Live.ws_43 = false := by decide +kernel
theorem hitFalse_46 : guarded_root 10 3 0 Table.Live.ws_46 = false := by decide +kernel
theorem hitFalse_50 : guarded_root 10 4 0 Table.Live.ws_50 = false := by decide +kernel
theorem hitFalse_54 : guarded_root 10 4 0 Table.Live.ws_54 = false := by decide +kernel
theorem hitFalse_58 : guarded_root 10 4 0 Table.Live.ws_58 = false := by decide +kernel
theorem hitFalse_62 : guarded_root 10 4 0 Table.Live.ws_62 = false := by decide +kernel
theorem hitFalse_66 : guarded_root 10 4 0 Table.Live.ws_66 = false := by decide +kernel
theorem hitFalse_69 : guarded_root 10 3 0 Table.Live.ws_69 = false := by decide +kernel
theorem hitFalse_73 : guarded_root 10 4 0 Table.Live.ws_73 = false := by decide +kernel
theorem hitFalse_77 : guarded_root 10 4 0 Table.Live.ws_77 = false := by decide +kernel
theorem hitFalse_81 : guarded_root 10 4 0 Table.Live.ws_81 = false := by decide +kernel
theorem hitFalse_85 : guarded_root 10 4 0 Table.Live.ws_85 = false := by decide +kernel
theorem hitFalse_89 : guarded_root 10 4 0 Table.Live.ws_89 = false := by decide +kernel
theorem hitFalse_92 : guarded_root 10 3 0 Table.Live.ws_92 = false := by decide +kernel
theorem hitFalse_96 : guarded_root 10 4 0 Table.Live.ws_96 = false := by decide +kernel
theorem hitFalse_100 : guarded_root 10 4 0 Table.Live.ws_100 = false := by decide +kernel
theorem hitFalse_104 : guarded_root 10 4 0 Table.Live.ws_104 = false := by decide +kernel
theorem hitFalse_108 : guarded_root 10 4 0 Table.Live.ws_108 = false := by decide +kernel
theorem hitFalse_112 : guarded_root 10 4 0 Table.Live.ws_112 = false := by decide +kernel
theorem hitFalse_115 : guarded_root 10 3 0 Table.Live.ws_115 = false := by decide +kernel
theorem hitFalse_121 : guarded_root 10 3 0 Table.Live.ws_121 = false := by decide +kernel
theorem hitFalse_124 : guarded_root 10 3 0 Table.Live.ws_124 = false := by decide +kernel
theorem hitFalse_127 : guarded_root 10 3 0 Table.Live.ws_127 = false := by decide +kernel
theorem hitFalse_130 : guarded_root 10 3 0 Table.Live.ws_130 = false := by decide +kernel
end Table.Live

namespace Table.Exact
open Core.Live Table.Live
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (L : List Step) (hr : run fullM inputs836.toFinset L) (len : L.length≤11) : False := by
  obtain ⟨w,t,T,mem,ht,norm,hl,nt,hw,hit⟩ := candidatesNormal L hr len
  simp only [allFrontiers,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Table.Projection0.original T ht hl (Nat.le_of_eq nt) hw
  · exact Bool.noConfusion (hitFalse_1.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_2.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_3.symm.trans hit)
  · exact Table.Projection4.original T ht hl (Nat.le_of_eq nt) hw
  · exact Bool.noConfusion (hitFalse_5.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_6.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_7.symm.trans hit)
  · exact Table.Projection8.original T ht hl (Nat.le_of_eq nt) hw
  · exact Bool.noConfusion (hitFalse_9.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_10.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_11.symm.trans hit)
  · exact Table.Projection12.original T ht hl (Nat.le_of_eq nt) hw
  · exact Bool.noConfusion (hitFalse_13.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_14.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_15.symm.trans hit)
  · exact Table.CompactStart16.original T ht norm hl nt hw
  · exact Table.CompactStart17.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_18.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_19.symm.trans hit)
  · exact Table.GuidedCase20.original T ht norm hl nt hw
  · exact Table.GuidedCase21.original T ht norm hl nt hw
  · exact Table.CompactStart22.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_23.symm.trans hit)
  · exact Table.Projection24.original T ht hl (Nat.le_of_eq nt) hw
  · exact Bool.noConfusion (hitFalse_25.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_26.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_27.symm.trans hit)
  · exact Table.CompactRect28.original T ht hl nt hw
  · exact Table.CompactRect29.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_30.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_31.symm.trans hit)
  · exact Table.CompactRect32.original T ht hl nt hw
  · exact Table.CompactRect33.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_34.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_35.symm.trans hit)
  · exact Table.CompactRect36.original T ht hl nt hw
  · exact Table.CompactRect37.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_38.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_39.symm.trans hit)
  · exact Table.CompactRect40.original T ht hl nt hw
  · exact Table.CompactRect41.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_42.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_43.symm.trans hit)
  · exact Table.CompactRect44.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_45.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_46.symm.trans hit)
  · exact Table.CompactRect47.original T ht hl nt hw
  · exact Table.CompactRect48.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_49.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_50.symm.trans hit)
  · exact Table.CompactRect51.original T ht hl nt hw
  · exact Table.CompactRect52.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_53.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_54.symm.trans hit)
  · exact Table.CompactStart55.original T ht norm hl nt hw
  · exact Table.CompactStart56.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_57.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_58.symm.trans hit)
  · exact Table.Projection59.original T ht hl (Nat.le_of_eq nt) hw
  · exact Table.CompactRect60.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_61.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_62.symm.trans hit)
  · exact Table.CompactRect63.original T ht hl nt hw
  · exact Table.CompactRect64.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_65.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_66.symm.trans hit)
  · exact Table.CompactStart67.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_68.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_69.symm.trans hit)
  · exact Table.CompactRect70.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_71.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_72.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_73.symm.trans hit)
  · exact Table.CompactRect74.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_75.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_76.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_77.symm.trans hit)
  · exact Table.CompactRect78.original T ht hl nt hw
  · exact Table.CompactRect79.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_80.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_81.symm.trans hit)
  · exact Table.CompactStart82.original T ht norm hl nt hw
  · exact Table.CompactStart83.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_84.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_85.symm.trans hit)
  · exact Table.CompactStart86.original T ht norm hl nt hw
  · exact Table.CompactStart87.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_88.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_89.symm.trans hit)
  · exact Table.CompactStart90.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_91.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_92.symm.trans hit)
  · exact Table.CompactRect93.original T ht hl nt hw
  · exact Table.CompactRect94.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_95.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_96.symm.trans hit)
  · exact Table.CompactRect97.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_98.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_99.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_100.symm.trans hit)
  · exact Table.CompactStart101.original T ht norm hl nt hw
  · exact Table.CompactStart102.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_103.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_104.symm.trans hit)
  · exact Table.Projection105.original T ht hl (Nat.le_of_eq nt) hw
  · exact Table.CompactStart106.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_107.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_108.symm.trans hit)
  · exact Table.CompactRect109.original T ht hl nt hw
  · exact Table.CompactRect110.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_111.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_112.symm.trans hit)
  · exact Table.CompactStart113.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_114.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_115.symm.trans hit)
  · exact Table.CompactStart116.original T ht norm hl nt hw
  · exact Table.CompactStart117.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_118.symm.trans hit)
  · exact Table.CompactRect119.original T ht hl nt hw
  · exact Bool.noConfusion (hitFalse_120.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_121.symm.trans hit)
  · exact Table.CompactStart122.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_123.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_124.symm.trans hit)
  · exact Table.CompactStart125.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_126.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_127.symm.trans hit)
  · exact Table.CompactStart128.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_129.symm.trans hit)
  · exact Bool.noConfusion (hitFalse_130.symm.trans hit)
  · exact Table.GuidedCase131.original T ht norm hl nt hw
  · exact Table.CompactStart132.original T ht norm hl nt hw
  · exact Bool.noConfusion (hitFalse_133.symm.trans hit)
end Table.Exact

end PEqualNP.Outside.V_meta_123836__k12_aux
theorem PEqualNP.Outside.V_meta_123836__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15996002 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15996002 (5 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  exact PEqualNP.Outside.V_meta_123836__k12_aux.Table.Semantic.exact_of_run_lower PEqualNP.Outside.V_meta_123836__k12_aux.Table.Exact.lower
