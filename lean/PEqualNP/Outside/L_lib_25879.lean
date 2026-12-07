import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25879_aux

def clData : List (List ℕ) :=
  [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27],
   [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46],
   [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57],
   [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73],
   [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78],
   [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68],
   [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0],
   [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35],
   [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23],
   [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57],
   [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73],
   [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52],
   [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37],
   [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0],
   [46, 58, 30], [64, 28, 46], [7, 19, 5]]

def dropWits : List Nat := [299913360505494, 17751189010884, 1329598030776936, 88214976170188, 1329048274967240, 1738608981324330, 17734546144460, 1293279786764744, 1423612359799066, 89367656835492, 853773816756506, 1564349831370010, 89230215784740, 1416727460090138, 1556043074044964, 1335644807871242, 1556043208262692, 1292182424071212, 2156422184929832, 202529892829896, 1030385913135656, 1285632755004458, 853881190975768, 1285495316050986, 1132926568674532, 1292180276587564, 1880994488630794, 202564252568264, 1133476324488420, 1493972530811162, 1329598030777064, 845339853884052, 1419214313279770, 844654800112020, 888650280831636, 1423612359790874, 89363370256804, 1564358454858010, 994804709309330, 1336195100683816, 88214976170444, 1733659947219466, 299294885464724, 1419214317474202, 1328498519149288, 299297032735124, 853450893134228, 89230211590436, 1030385913070120, 1285770193957930, 1451910204805658, 299913360505492, 2156430774864424, 1557551384691992, 1329048274963144, 290428725285914, 2122900534904484, 1593480821443112, 1417015290024218, 1150349908669640, 1634727199035674, 1493989710680346, 1567039012228120, 564292965182472, 2156423258669608, 1335645344741898, 299913360505556, 353228960334372, 17751189010900, 1293279787026888, 1738608980832810, 1292178129103916, 1179506086820556]

def occList : List (List Nat) := [[0, 2, 6, 7, 34, 39, 53, 55, 60, 63, 64, 69], [0, 51], [0, 39, 40, 41, 46, 72], [1, 15, 34, 67, 72], [1, 68], [1, 6, 28, 44, 54], [2, 25, 51, 66], [2, 12, 30], [3, 21, 40, 69], [3, 10, 11, 13, 21, 25, 42, 50, 56, 72], [3, 26, 38, 65], [4, 43, 44, 57, 62], [4, 51, 54], [4, 8, 35, 66], [5, 10, 22, 45, 71], [5, 13, 27, 31, 53, 70], [5, 20, 48], [6, 17, 26, 39], [7, 20, 36, 47, 64, 69], [7, 8, 53], [8, 10, 15, 29, 48, 55, 62], [9, 23, 30], [9, 12, 32, 36, 43, 47], [9, 16, 31, 33, 36, 70, 71], [11, 35, 46, 61], [11, 18, 24, 37, 38, 63], [12, 13, 14, 22, 27, 29, 37, 58, 59], [14, 16], [14, 22, 26, 41, 47, 49, 50, 68], [15, 40, 65, 70], [16, 18, 43, 50, 52, 64], [17, 25], [17, 71], [18, 52], [19, 29, 61, 67], [19, 27], [19, 20, 23, 31, 54], [21, 28, 42, 49], [23, 24, 49, 59], [24, 28], [30, 44, 62, 63], [32, 58, 65], [32, 35], [33, 46], [33, 45, 57], [34, 42, 56, 67], [37, 60], [38, 41, 48, 60, 61], [45, 66, 68], [52, 57], [55, 56, 58, 59]]

def splitWits : List (List Nat) := [
  [17734546144460, 1293279786764616, 888650280831700, 1329598030776936, 1557551385216280, 1336194563681056, 2162469465472530, 1557551384691992, 290428725285914, 429651426461348, 203560684980832, 209736747433672, 1592349227024664, 1634727199035674, 272932929637064, 2156971907321384, 1371396313760232, 88103290322124, 1030384805711396, 2156423258669608, 889647887712804, 1328464159115720, 1145418682233130, 564705282042120, 88532513247572, 915639072773010, 1318563863266664, 987621384719508, 2162470035766034, 889647887974948, 960016632152612, 2156423258669864, 1977870384394650, 572302132558602, 2048239128572314, 916736169116196, 1311971614590312, 915639071986578],
  [],
  [88214976170440, 1733659947219466, 853450893134224, 1179506086820362, 1179506086820552, 299913360505490],
  [94708429797828, 1335644807871234, 888650280831636, 17751189010884, 18421740780228, 52918985210564, 18438920649412],
  [],
  [17734546144460, 1328498519149256, 1329048274963144, 17751189010884],
  [299913360505492, 1329598030776872],
  [],
  [88214976170188, 1293279787026632],
  [],
  [1335645344741898, 994805246179986],
  [1594030577259018, 1428012289544660, 1592381309813288, 1146537312813540, 1593480821441064],
  [],
  [1329048274967050, 1423612359790874],
  [],
  [1416727460057370, 1557551384691992, 202564252535496, 1738608980800042],
  [],
  [1880994488630794, 1336195100552744, 17734546013388],
  [89363370256804, 89230211590436, 2014861366186522, 1293279786764744],
  [],
  [853773278837018, 853378678717466, 1335644806822666, 1493972530811162, 1986545670225178, 1986562850094362, 290428725285914, 1230641645535720, 1285564035574792],
  [],
  [1419214313279898, 89230211590436, 1593480817246760, 89367652641188],
  [1556043199874084, 844654800112020, 172875424017416, 89363361868196, 1738609106661930, 1292180278684908, 1292178129103916],
  [1423612343013658, 1564349831370010, 1502785803702554],
  [2156971907189288, 1564358421303578, 159187146488202, 1564358421304602, 18943787740168],
  [1416727460090138, 1416723165139226, 853881123866904, 202564118350536, 572303067887882, 1493972463702298, 1557074660086810, 1564358387749146, 1416328565019674, 1417015222915354, 202564252568264, 89230282893604, 1150349841560776],
  [],
  [853880922540312, 713057534852362, 1733659947219466, 1592930523468554, 752208359570954, 572577744468234, 1880719610723850, 432121660408360, 1592930389250842, 155044596003370, 18163505871316, 190366407045674, 1880994354413066, 17751189010900, 1592930523468570, 1285771133482026],
  [1335644807871242, 88214439299532],
  [1428012289544660, 1451910204805658, 2156422184929832, 1982164270895514, 1451918794740250, 1593480821441064, 1451918928957978, 2156430774864424],
  [],
  [],
  [],
  [353228960334372, 1493972530811162],
  [],
  [1428012289542612, 1030385913135656, 1285495316050986, 202461173353160],
  [1133338885534948, 1285632755004458],
  [1285495316050986, 1150899664483528],
  [],
  [1328498519149288, 2111288644537368],
  [],
  [],
  [],
  [],
  [1555551333303972, 853465908742804],
  [],
  [1733659947285002, 1493989710680346, 97011069192648, 854067220888466],
  [],
  [],
  [291115383181594, 24450001827016]
]

def degList : List ℕ := occList.map List.length

def m0Bound (v : ℕ) : ℕ :=
  if v == 9 then 5 else if v == 14 then 2 else if v == 15 then 2 else 1

def litVal (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def naeL' (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    litVal A ((F.getD c []).getD p 0) ≠ litVal A ((F.getD c []).getD q 0)

def img' (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def naeClause3 (cl : List ℕ) (W : ℕ) : Bool :=
  match cl with
  | [l0, l1, l2] =>
    let b0 := W.testBit (l0 / 2) != (l0 % 2 == 1)
    let b1 := W.testBit (l1 / 2) != (l1 % 2 == 1)
    let b2 := W.testBit (l2 / 2) != (l2 % 2 == 1)
    (b0 != b1) || (b0 != b2)
  | _ => false

def naeClause3Ov (cl : List ℕ) (W : ℕ) (v : ℕ) (bv : Bool) : Bool :=
  match cl with
  | [l0, l1, l2] =>
    let b0 := (if l0 / 2 == v then bv else W.testBit (l0 / 2)) != (l0 % 2 == 1)
    let b1 := (if l1 / 2 == v then bv else W.testBit (l1 / 2)) != (l1 % 2 == 1)
    let b2 := (if l2 / 2 == v then bv else W.testBit (l2 / 2)) != (l2 % 2 == 1)
    (b0 != b1) || (b0 != b2)
  | _ => false

def clHasVar (cl : List ℕ) (v : ℕ) : Bool :=
  match cl with
  | [l0, l1, l2] => (l0 / 2 == v) || (l1 / 2 == v) || (l2 / 2 == v)
  | _ => false

def chkClShape : Bool :=
  (clData.length == 73) &&
  clData.all fun cl =>
    match cl with
    | [l0, l1, l2] =>
      let v0 := l0 / 2
      let v1 := l1 / 2
      let v2 := l2 / 2
      (v0 < 51) && (v1 < 51) && (v2 < 51) &&
      (v0 != v1) && (v0 != v2) && (v1 != v2)
    | _ => false

def chkDropLoop : List ℕ → ℕ → Bool
  | [], _ => true
  | W :: rest, d =>
    let rec goCl : List (List ℕ) → ℕ → Bool
      | [], _ => true
      | cl :: cs, e => ((e == d) || naeClause3 cl W) && goCl cs (e + 1)
    goCl clData 0 && chkDropLoop rest (d + 1)

def chkDropWits : Bool :=
  (dropWits.length == 73) && chkDropLoop dropWits 0

def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyInc (b :: rest)

def chkOccLoop : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | occ :: rest, v =>
    let rec goCl : List (List ℕ) → ℕ → Bool
      | [], _ => true
      | cl :: cs, d => (occ.contains d == clHasVar cl v) && goCl cs (d + 1)
    isStrictlyInc occ && (occ.all fun d => decide (d < 73)) && goCl clData 0 && chkOccLoop rest (v + 1)

def chkOccList : Bool :=
  (occList.length == 51) && chkOccLoop occList 0

def popc : ℕ → ℕ → ℕ
  | _, 0 => 0
  | mask, k + 1 => (if mask.testBit k then 1 else 0) + popc mask k

def badMaskAux (v : ℕ) (W : ℕ) (bv : Bool) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | d :: rest, bit, acc =>
    let acc' := if naeClause3Ov (clData.getD d []) W v bv then acc else acc ||| bit
    badMaskAux v W bv rest (bit <<< 1) acc'

def witBadPairs (v : ℕ) (occ : List ℕ) (wits : List ℕ) : List (ℕ × ℕ) :=
  wits.map fun W => (badMaskAux v W false occ 1 0, badMaskAux v W true occ 1 0)

def checkMasksTree (full : ℕ) (pairs : List (ℕ × ℕ)) (minP maxP : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, m, cnt =>
    if cnt < minP || maxP < cnt then true
    else
      let comp := full ^^^ m
      pairs.any fun (b0, b1) =>
        ((m &&& b0 == 0) && (comp &&& b1 == 0)) ||
        ((m &&& b1 == 0) && (comp &&& b0 == 0))
  | k + 1, base, cnt =>
    if maxP < cnt || cnt + (k + 1) < minP then true
    else
      checkMasksTree full pairs minP maxP k base cnt &&
      checkMasksTree full pairs minP maxP k (base ||| (1 <<< k)) (cnt + 1)

def chkSplitVar (v : ℕ) : Bool :=
  let occ := occList.getD v []
  let d := occ.length
  if d < 4 || v == 9 || v == 14 then true
  else
    let wits := splitWits.getD v []
    let witsOut := wits.all fun W =>
      clData.all fun cl => clHasVar cl v || naeClause3 cl W
    let pairs := witBadPairs v occ wits
    let full := (1 <<< d) - 1
    if v == 15 then
      let ok15 := (List.range 32).all fun k =>
        let m := k <<< 1
        if popc m d != 2 then true
        else
          let comp := full ^^^ m
          pairs.any fun (b0, b1) =>
            ((m &&& b0 == 0) && (comp &&& b1 == 0)) ||
            ((m &&& b1 == 0) && (comp &&& b0 == 0))
      witsOut && ok15
    else
      witsOut && checkMasksTree full pairs 2 (d - 2) (d - 1) 0 0

def chkSplitAll : Bool :=
  (List.range 51).all chkSplitVar

def chkM0Basic : Bool :=
  (List.range 51).all fun v =>
    let d := degList.getD v 0
    (if d < 4 || v == 9 || v == 14 then decide (d / 2 ≤ m0Bound v) else true) &&
    decide (m0Bound v ≤ (d + 1) / 2) &&
    decide (m0Bound v ≤ (d + 2) / 2)

def gainVar (v t : ℕ) : ℕ :=
  (degList.getD v 0 + t) / 2 - m0Bound v

def addUnique (l : List ℕ) (x : ℕ) : List ℕ :=
  if l.contains x then l else x :: l

def sumGainSingleCl (c1 : List ℕ) : ℕ :=
  match c1 with
  | [l0, l1, l2] =>
    let vs := addUnique (addUnique [l0 / 2] (l1 / 2)) (l2 / 2)
    vs.foldl (fun s v => s + gainVar v 1) 0
  | _ => 999

def sumGainPairCl (c1 c2 : List ℕ) : ℕ :=
  match c1, c2 with
  | [a0, a1, a2], [b0, b1, b2] =>
    let vs :=
      addUnique (addUnique (addUnique (addUnique (addUnique [a0 / 2] (a1 / 2))
        (a2 / 2)) (b0 / 2)) (b1 / 2)) (b2 / 2)
    vs.foldl (fun s v =>
      let t := (if clHasVar c1 v then 1 else 0) + (if clHasVar c2 v then 1 else 0)
      s + gainVar v t) 0
  | _, _ => 999

def chkPairLoop : List (List ℕ) → Bool
  | [] => true
  | c1 :: rest =>
    decide (57 + sumGainSingleCl c1 < 74) &&
    decide (57 + sumGainPairCl c1 c1 < 75) &&
    (rest.all fun c2 => decide (57 + sumGainPairCl c1 c2 < 75)) &&
    chkPairLoop rest

def chkSumBounds : Bool :=
  ((List.range 51).foldl (fun s v => s + m0Bound v) 0 == 57) &&
  chkPairLoop clData

def mkMask (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mkMask P k ||| (if P k then 1 <<< k else 0)

lemma h_clShape : chkClShape = true := by decide +kernel
lemma h_dropWits : chkDropWits = true := by decide +kernel
lemma h_occList : chkOccList = true := by decide +kernel
lemma h_m0Basic : chkM0Basic = true := by decide +kernel
lemma h_sumBounds : chkSumBounds = true := by decide +kernel
lemma h_splitAll : chkSplitAll = true := by decide +kernel

lemma img'_div2 (f : ℕ → ℕ) (l : ℕ) : img' f l / 2 = f (l / 2) / 2 := by
  unfold img'; omega

lemma litVal_pullback (W : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    litVal (fun w => W (f w / 2) != (f w % 2 == 1)) l = litVal W (img' f l) := by
  simp only [litVal, img']
  have hdiv : (2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) / 2 = f (l / 2) / 2 := by omega
  have hmod : (2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) % 2 = (f (l / 2) % 2 + l % 2) % 2 := by omega
  rw [hdiv, hmod]
  have h1 : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    cases W (f (l / 2) / 2) <;> simp [h1, h2]

lemma testBit_one_shl (k i : ℕ) : (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

lemma mkMask_testBit (P : ℕ → Bool) : ∀ (d i : ℕ),
    (mkMask P d).testBit i = (decide (i < d) && P i)
  | 0, i => by simp [mkMask]
  | k + 1, i => by
    rw [mkMask, Nat.testBit_or, mkMask_testBit P k i]
    by_cases hik : i = k
    · subst hik
      cases hpk : P i <;> simp
    · by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        split_ifs
        · rw [testBit_one_shl]; have hne : k ≠ i := Ne.symm hik; simp [hlt, hlt', hne]
        · simp [hlt, hlt']
      · have hge : ¬ (i < k + 1) := by omega
        split_ifs
        · rw [testBit_one_shl]; have hne : k ≠ i := Ne.symm hik; simp [hlt, hge, hne]
        · simp [hlt, hge]

lemma mkMask_lt (P : ℕ → Bool) : ∀ d : ℕ, mkMask P d < 1 <<< d
  | 0 => by simp [mkMask]
  | k + 1 => by
    have ih := mkMask_lt P k
    simp only [Nat.shiftLeft_eq, Nat.one_mul] at ih ⊢
    rw [mkMask]
    have h1 : mkMask P k < 2 ^ (k + 1) := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    split_ifs
    · have h2 : 1 <<< k < 2 ^ (k + 1) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
        have : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      exact Nat.or_lt_two_pow h1 h2
    · rw [Nat.or_zero]; exact h1

lemma popc_eq_card_filter (mask d : ℕ) :
    popc mask d = ((Finset.range d).filter fun i => mask.testBit i = true).card := by
  induction d with
  | zero => simp [popc]
  | succ k ih =>
    rw [popc, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hb
    · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
      omega
    · omega

lemma clData_len : clData.length = 73 := by
  have h := h_clShape
  simp only [chkClShape, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

lemma clData_triple (d : ℕ) (hd : d < 73) :
    ∃ l0 l1 l2, clData.getD d [] = [l0, l1, l2] ∧
      l0 / 2 < 51 ∧ l1 / 2 < 51 ∧ l2 / 2 < 51 ∧
      l0 / 2 ≠ l1 / 2 ∧ l0 / 2 ≠ l2 / 2 ∧ l1 / 2 ≠ l2 / 2 := by
  have h := h_clShape
  simp only [chkClShape, Bool.and_eq_true, List.all_eq_true] at h
  have hmem : clData.getD d [] ∈ clData := by
    rw [List.getD_eq_getElem _ _ (by rw [clData_len]; exact hd)]
    exact List.getElem_mem _
  have hcl := h.2 _ hmem
  cases hce : clData.getD d [] with
  | nil => rw [hce] at hcl; cases hcl
  | cons a r1 =>
    cases r1 with
    | nil => rw [hce] at hcl; cases hcl
    | cons b r2 =>
      cases r2 with
      | nil => rw [hce] at hcl; cases hcl
      | cons c r3 =>
        cases r3 with
        | nil =>
          rw [hce] at hcl
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcl
          exact ⟨a, b, c, rfl, hcl.1.1.1.1.1, hcl.1.1.1.1.2, hcl.1.1.1.2,
            hcl.1.1.2, hcl.1.2, hcl.2⟩
        | cons _ _ => rw [hce] at hcl; cases hcl

lemma cl_clause_len (d : ℕ) (hd : d < 73) : (clData.getD d []).length = 3 := by
  obtain ⟨l0, l1, l2, heq, _⟩ := clData_triple d hd
  rw [heq]; rfl

lemma cl_var_lt51 (d p : ℕ) (hd : d < 73) (hp : p < 3) :
    (clData.getD d []).getD p 0 / 2 < 51 := by
  obtain ⟨l0, l1, l2, heq, h0, h1, h2, _⟩ := clData_triple d hd
  rw [heq]
  match p, hp with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

lemma cl_vars_distinct (d p q : ℕ) (hd : d < 73) (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) :
    (clData.getD d []).getD p 0 / 2 ≠ (clData.getD d []).getD q 0 / 2 := by
  obtain ⟨l0, l1, l2, heq, _, _, _, h01, h02, h12⟩ := clData_triple d hd
  rw [heq]
  match p, hp, q, hq with
  | 0, _, 0, _ => exact absurd rfl hpq
  | 0, _, 1, _ => exact h01
  | 0, _, 2, _ => exact h02
  | 1, _, 0, _ => exact h01.symm
  | 1, _, 1, _ => exact absurd rfl hpq
  | 1, _, 2, _ => exact h12
  | 2, _, 0, _ => exact h02.symm
  | 2, _, 1, _ => exact h12.symm
  | 2, _, 2, _ => exact absurd rfl hpq

lemma clHasVar_iff (d v : ℕ) (hd : d < 73) :
    clHasVar (clData.getD d []) v = true ↔ ∃ p < 3, (clData.getD d []).getD p 0 / 2 = v := by
  obtain ⟨l0, l1, l2, heq, _⟩ := clData_triple d hd
  rw [heq]
  simp only [clHasVar, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
  · rintro ⟨p, hp, h⟩
    match p, hp with
    | 0, _ => exact Or.inl (Or.inl h)
    | 1, _ => exact Or.inl (Or.inr h)
    | 2, _ => exact Or.inr h

lemma naeClause3_sound (cl : List ℕ) (W : ℕ) (h : naeClause3 cl W = true) :
    ∃ p : ℕ, p < cl.length ∧ ∃ q : ℕ, q < cl.length ∧
      litVal W.testBit (cl.getD p 0) ≠ litVal W.testBit (cl.getD q 0) := by
  cases cl with
  | nil => cases h
  | cons a r1 =>
    cases r1 with
    | nil => cases h
    | cons b r2 =>
      cases r2 with
      | nil => cases h
      | cons c r3 =>
        cases r3 with
        | nil =>
          simp only [naeClause3, Bool.or_eq_true, bne_iff_ne] at h
          rcases h with h01 | h02
          · exact ⟨0, by simp, 1, by simp, h01⟩
          · exact ⟨0, by simp, 2, by simp, h02⟩
        | cons _ _ => cases h

lemma naeClause3Ov_sound (cl : List ℕ) (W v : ℕ) (bv : Bool)
    (h : naeClause3Ov cl W v bv = true) :
    ∃ p : ℕ, p < cl.length ∧ ∃ q : ℕ, q < cl.length ∧
      litVal (fun u => if u = v then bv else W.testBit u) (cl.getD p 0) ≠
      litVal (fun u => if u = v then bv else W.testBit u) (cl.getD q 0) := by
  cases cl with
  | nil => cases h
  | cons a r1 =>
    cases r1 with
    | nil => cases h
    | cons b r2 =>
      cases r2 with
      | nil => cases h
      | cons c r3 =>
        cases r3 with
        | nil =>
          simp only [naeClause3Ov, Bool.or_eq_true, bne_iff_ne] at h
          have heq : ∀ l, ((if l / 2 == v then bv else W.testBit (l / 2)) != (l % 2 == 1)) =
              litVal (fun u => if u = v then bv else W.testBit u) l := by
            intro l; simp only [litVal, beq_iff_eq]
          rw [heq, heq, heq] at h
          rcases h with h01 | h02
          · exact ⟨0, by simp, 1, by simp, h01⟩
          · exact ⟨0, by simp, 2, by simp, h02⟩
        | cons _ _ => cases h

lemma dropLoop_goCl_sound (W d : ℕ) :
    ∀ (cs : List (List ℕ)) (base e : ℕ),
      chkDropLoop.goCl W d cs base = true → e < cs.length → base + e ≠ d →
      naeClause3 (cs.getD e []) W = true
  | [], _, _, _, he, _ => by cases he
  | cl :: rest, base, e, h, he, hne => by
    simp only [chkDropLoop.goCl, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    cases e with
    | zero =>
      rcases h.1 with heq | hnae
      · exact absurd (by omega) hne
      · simpa using hnae
    | succ e' =>
      have := dropLoop_goCl_sound W d rest (base + 1) e' h.2 (by simpa using he) (by omega)
      simpa using this

lemma dropLoop_sound :
    ∀ (ws : List ℕ) (base d e : ℕ),
      chkDropLoop ws base = true → d < ws.length → e < 73 → e ≠ base + d →
      naeClause3 (clData.getD e []) (ws.getD d 0) = true
  | [], _, _, _, _, hd, _, _ => by cases hd
  | W :: rest, base, d, e, h, hd, he, hne => by
    simp only [chkDropLoop, Bool.and_eq_true] at h
    cases d with
    | zero =>
      simp only [List.getD_cons_zero]
      exact dropLoop_goCl_sound W base clData 0 e h.1 (by rw [clData_len]; exact he) (by omega)
    | succ d' =>
      simp only [List.getD_cons_succ]
      exact dropLoop_sound rest (base + 1) d' e h.2 (by simpa using hd) he (by omega)

lemma dropWits_sound (d e : ℕ) (hd : d < 73) (he : e < 73) (hne : e ≠ d) :
    naeClause3 (clData.getD e []) (dropWits.getD d 0) = true := by
  have h := h_dropWits
  simp only [chkDropWits, Bool.and_eq_true, beq_iff_eq] at h
  exact dropLoop_sound dropWits 0 d e h.2 (by omega) he (by omega)

lemma nodup_of_isStrictlyInc : ∀ l : List ℕ, isStrictlyInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := nodup_of_isStrictlyInc (b :: rest) h.2
    have hgt : ∀ x ∈ b :: rest, a < x := by
      have aux : ∀ (l : List ℕ) (u : ℕ), isStrictlyInc (u :: l) = true → ∀ x ∈ u :: l, u ≤ x := by
        intro l
        induction l with
        | nil => intro u _ x hx; simp at hx; omega
        | cons y ys ih =>
          intro u hu x hx
          simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at hu
          rcases List.mem_cons.1 hx with rfl | hxy
          · exact le_refl _
          · have := ih y hu.2 x hxy; omega
      intro x hx
      have := aux rest b h.2 x hx
      omega
    exact List.nodup_cons.2 ⟨fun ha => by have := hgt a ha; omega, hrest⟩

lemma occLoop_goCl_sound (occ : List ℕ) (v : ℕ) :
    ∀ (cs : List (List ℕ)) (base d : ℕ),
      chkOccLoop.goCl occ v cs base = true → d < cs.length →
      occ.contains (base + d) = clHasVar (cs.getD d []) v
  | [], _, _, _, hd => by cases hd
  | cl :: rest, base, d, h, hd => by
    simp only [chkOccLoop.goCl, Bool.and_eq_true, beq_iff_eq] at h
    cases d with
    | zero => simpa using h.1
    | succ d' =>
      have := occLoop_goCl_sound occ v rest (base + 1) d' h.2 (by simpa using hd)
      have hidx : base + 1 + d' = base + (d' + 1) := by omega
      rw [hidx] at this
      simpa using this

lemma occLoop_sound :
    ∀ (occs : List (List ℕ)) (base v : ℕ),
      chkOccLoop occs base = true → v < occs.length →
      isStrictlyInc (occs.getD v []) = true ∧
      (∀ d ∈ occs.getD v [], d < 73) ∧
      (∀ d < 73, (occs.getD v []).contains d = clHasVar (clData.getD d []) (base + v))
  | [], _, _, _, hv => by cases hv
  | occ :: rest, base, v, h, hv => by
    simp only [chkOccLoop, Bool.and_eq_true] at h
    cases v with
    | zero =>
      refine ⟨h.1.1.1, ?_, ?_⟩
      · have hall := h.1.1.2
        simp only [List.all_eq_true, decide_eq_true_eq] at hall
        exact hall
      · intro d hd
        have := occLoop_goCl_sound occ base clData 0 d h.1.2 (by rw [clData_len]; exact hd)
        simpa using this
    | succ v' =>
      have := occLoop_sound rest (base + 1) v' h.2 (by simpa using hv)
      have hidx : base + 1 + v' = base + (v' + 1) := by omega
      rw [hidx] at this
      simpa using this

lemma occList_len : occList.length = 51 := by
  have h := h_occList
  simp only [chkOccList, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

lemma occList_nodup (v : ℕ) (hv : v < 51) : (occList.getD v []).Nodup := by
  have h := h_occList
  simp only [chkOccList, Bool.and_eq_true, beq_iff_eq] at h
  exact nodup_of_isStrictlyInc _ (occLoop_sound occList 0 v h.2 (by omega)).1

lemma occList_lt73 (v d : ℕ) (hv : v < 51) (hd : d ∈ occList.getD v []) : d < 73 := by
  have h := h_occList
  simp only [chkOccList, Bool.and_eq_true, beq_iff_eq] at h
  exact (occLoop_sound occList 0 v h.2 (by omega)).2.1 d hd

lemma occList_mem_iff (v d : ℕ) (hv : v < 51) (hd : d < 73) :
    d ∈ occList.getD v [] ↔ clHasVar (clData.getD d []) v = true := by
  have h := h_occList
  simp only [chkOccList, Bool.and_eq_true, beq_iff_eq] at h
  have heq := (occLoop_sound occList 0 v h.2 (by omega)).2.2 d hd
  simp only [Nat.zero_add] at heq
  rw [← List.contains_iff_mem, heq]

lemma degList_getD (v : ℕ) (hv : v < 51) : degList.getD v 0 = (occList.getD v []).length := by
  have hlt : v < occList.length := by rw [occList_len]; exact hv
  simp only [degList]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getD_eq_getElem _ _ hlt]

lemma badMaskAux_testBit (v W : ℕ) (bv : Bool) :
    ∀ (l : List ℕ) (k acc : ℕ) (i : ℕ), i < l.length →
      (badMaskAux v W bv l (1 <<< k) acc).testBit (k + i) =
        (acc.testBit (k + i) || !(naeClause3Ov (clData.getD (l.getD i 0) []) W v bv))
  | [], _, _, _, hi => by cases hi
  | d :: rest, k, acc, i, hi => by
    simp only [badMaskAux]
    have hsh : (1 <<< k) <<< 1 = 1 <<< (k + 1) := by
      simp only [Nat.shiftLeft_eq]
      ring
    rw [hsh]
    cases i with
    | zero =>
      have hclear : ∀ (r : List ℕ) (m a : ℕ), k < m →
          (badMaskAux v W bv r (1 <<< m) a).testBit k = a.testBit k := by
        intro r
        induction r with
        | nil => intro m a _; rfl
        | cons x xs ih =>
          intro m a hkm
          simp only [badMaskAux]
          have hs : (1 <<< m) <<< 1 = 1 <<< (m + 1) := by simp only [Nat.shiftLeft_eq]; ring
          rw [hs, ih (m + 1) _ (by omega)]
          split_ifs
          · rfl
          · rw [Nat.testBit_or, testBit_one_shl]
            have hne : m ≠ k := by omega
            simp [hne]
      simp only [Nat.add_zero]
      rw [hclear rest (k + 1) _ (by omega)]
      simp only [List.getD_cons_zero]
      cases hok : naeClause3Ov (clData.getD d []) W v bv
      · simp [Nat.testBit_or]
      · simp
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hstep : k + (j + 1) = (k + 1) + j := by omega
      rw [hstep, badMaskAux_testBit v W bv rest (k + 1) _ j hj]
      simp only [List.getD_cons_succ]
      split_ifs
      · rfl
      · rw [Nat.testBit_or, testBit_one_shl]
        have hne : k ≠ k + 1 + j := by omega
        simp [hne]

lemma badMask_sound (v W : ℕ) (bv : Bool) (occ : List ℕ) (i : ℕ) (hi : i < occ.length) :
    (badMaskAux v W bv occ 1 0).testBit i = !(naeClause3Ov (clData.getD (occ.getD i 0) []) W v bv) := by
  have h := badMaskAux_testBit v W bv occ 0 0 i hi
  simp only [Nat.shiftLeft_zero, Nat.zero_add, Nat.zero_testBit, Bool.false_or] at h
  exact h

lemma popc_le (m d : ℕ) : popc m d ≤ d := by
  induction d with
  | zero => simp [popc]
  | succ k ih => rw [popc]; split_ifs <;> omega

lemma popc_or_disj (a b : ℕ) : ∀ d : ℕ,
    (∀ i < d, a.testBit i = false ∨ b.testBit i = false) →
    popc (a ||| b) d = popc a d + popc b d
  | 0, _ => rfl
  | k + 1, h => by
    rw [popc, popc, popc, Nat.testBit_or, popc_or_disj a b k (fun i hi => h i (by omega))]
    rcases h k (by omega) with ha | hb
    · rw [ha]; cases b.testBit k <;> (simp; try omega)
    · rw [hb]; cases a.testBit k <;> (simp; try omega)

lemma popc_zero_of_all_false (a : ℕ) : ∀ d : ℕ,
    (∀ i < d, a.testBit i = false) → popc a d = 0
  | 0, _ => rfl
  | k + 1, h => by rw [popc, h k (by omega), popc_zero_of_all_false a k (fun i hi => h i (by omega))]; rfl

lemma popc_eq_of_high_false (b k d : ℕ) (hk : k ≤ d) (hb : b < 1 <<< k) :
    popc b d = popc b k := by
  induction d, hk using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    rw [popc, ih]
    have hlt : b < 2 ^ r := by
      have h1 : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h2 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      omega
    rw [Nat.testBit_eq_false_of_lt hlt]; simp

lemma checkMasksTree_sound (full : ℕ) (pairs : List (ℕ × ℕ)) (minP maxP d : ℕ) :
    ∀ (k base : ℕ), k ≤ d → (∀ i < k, base.testBit i = false) →
      checkMasksTree full pairs minP maxP k base (popc base d) = true →
      ∀ off < 1 <<< k, minP ≤ popc (base ||| off) d → popc (base ||| off) d ≤ maxP →
        ∃ p ∈ pairs,
          (((base ||| off) &&& p.1 == 0) && ((full ^^^ (base ||| off)) &&& p.2 == 0)) = true ∨
          (((base ||| off) &&& p.2 == 0) && ((full ^^^ (base ||| off)) &&& p.1 == 0)) = true
  | 0, base, _, _, h, off, hoff, hmin, hmax => by
    have hoff0 : off = 0 := by simp only [Nat.shiftLeft_zero] at hoff; omega
    subst hoff0
    rw [Nat.or_zero] at hmin hmax ⊢
    simp only [checkMasksTree] at h
    have hcond : (decide (popc base d < minP) || decide (maxP < popc base d)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hcond] at h
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.or_eq_true] at h
    exact h
  | k + 1, base, hk, hlow, h, off, hoff, hmin, hmax => by
    have hdisj_bo : ∀ i < d, base.testBit i = false ∨ off.testBit i = false := by
      intro i _
      by_cases hik : i < k + 1
      · exact Or.inl (hlow i hik)
      · right
        apply Nat.testBit_eq_false_of_lt
        have h1 : 1 <<< (k + 1) = 2 ^ (k + 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        have h2 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hps : popc (base ||| off) d = popc base d + popc off (k + 1) := by
      rw [popc_or_disj base off d hdisj_bo, popc_eq_of_high_false off (k + 1) d hk hoff]
    have hple := popc_le off (k + 1)
    have hnot_prune : (decide (maxP < popc base d) || decide (popc base d + (k + 1) < minP)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [checkMasksTree] at h
    rw [hnot_prune] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : off < 1 <<< k
    · exact checkMasksTree_sound full pairs minP maxP d k base (by omega) (fun i hi => hlow i (by omega)) h.1 off hlt hmin hmax
    · have hhalf : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      let off' := off - (1 <<< k)
      have hoff' : off' < 1 <<< k := by omega
      have hor_eq : (1 <<< k) ||| off' = off := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or, testBit_one_shl]
        have h1k : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hsum : 2 ^ k + off' = off := by omega
        by_cases hik : k = i
        · subst hik
          have htb : off.testBit k = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, ← hsum]
            have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
            have hlt' : off' < 2 ^ k := by omega
            have hd : (2 ^ k + off') / 2 ^ k = 1 := by
              rw [Nat.add_comm, Nat.add_div_right _ hp, Nat.div_eq_of_lt hlt']
            rw [hd]; decide
          simp [htb]
        · simp only [hik, decide_false, Bool.false_or]
          by_cases hlt_i : i < k
          · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, ← hsum]
            have h2k : 2 ^ k = 2 ^ (i + 1) * 2 ^ (k - (i + 1)) := by rw [← Nat.pow_add]; congr 1; omega
            have hstep : 2 ^ k / 2 ^ i = 2 * 2 ^ (k - (i + 1)) := by
              rw [h2k, Nat.pow_succ]
              have hp : 0 < 2 ^ i := Nat.pow_pos (by decide)
              have : 2 ^ i * 2 * 2 ^ (k - (i + 1)) = (2 * 2 ^ (k - (i + 1))) * 2 ^ i := by ring
              rw [this, Nat.mul_div_cancel _ hp]
            have hmod : (2 ^ k + off') / 2 ^ i = 2 * 2 ^ (k - (i + 1)) + off' / 2 ^ i := by
              have hdiv_i : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
              have hp : 0 < 2 ^ i := Nat.pow_pos (by decide)
              have hmul : 2 ^ k = 2 ^ i * (2 ^ k / 2 ^ i) := (Nat.mul_div_cancel' hdiv_i).symm
              conv_lhs => rw [hmul]
              rw [Nat.mul_add_div hp, hstep]
            rw [hmod]
            have : (2 * 2 ^ (k - (i + 1)) + off' / 2 ^ i) % 2 = (off' / 2 ^ i) % 2 := by omega
            rw [this]
          · have hgt : k < i := by omega
            have hlt1 : off' < 2 ^ i := by
              have : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega
            have hlt2 : off < 2 ^ i := by
              have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
              have h1k1 : 1 <<< (k + 1) = 2 ^ (k + 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
              omega
            rw [Nat.testBit_eq_false_of_lt hlt1, Nat.testBit_eq_false_of_lt hlt2]
      have hassoc : (base ||| (1 <<< k)) ||| off' = base ||| off := by
        rw [Nat.or_assoc, hor_eq]
      have hlow2 : ∀ i < k, (base ||| (1 <<< k)).testBit i = false := by
        intro i hi
        rw [Nat.testBit_or, hlow i (by omega), testBit_one_shl]
        have hne : k ≠ i := by omega
        simp [hne]
      have hpc1 : popc (base ||| (1 <<< k)) d = popc base d + 1 := by
        have hdisj_bk : ∀ i < d, base.testBit i = false ∨ (1 <<< k).testBit i = false := by
          intro i _
          by_cases hik : k = i
          · subst hik; exact Or.inl (hlow k (by omega))
          · right; rw [testBit_one_shl]; simp [hik]
        rw [popc_or_disj base (1 <<< k) d hdisj_bk]
        have hpk : popc (1 <<< k) d = 1 := by
          rw [popc_eq_of_high_false (1 <<< k) (k + 1) d hk (by omega)]
          have hlo_k : popc (1 <<< k) k = 0 := popc_zero_of_all_false (1 <<< k) k (fun i hi => by
            rw [testBit_one_shl]; exact decide_eq_false (by omega))
          rw [popc, testBit_one_shl, hlo_k]
          simp
        rw [hpk]
      rw [← hassoc] at hmin hmax ⊢
      have h2 := h.2
      rw [← hpc1] at h2
      exact checkMasksTree_sound full pairs minP maxP d k (base ||| (1 <<< k)) (by omega) hlow2 h2 off' hoff' hmin hmax

lemma pairLoop_sound :
    ∀ (cs : List (List ℕ)), chkPairLoop cs = true →
      (∀ c ∈ cs, 57 + sumGainSingleCl c < 74) ∧
      (∀ c1 ∈ cs, ∀ c2 ∈ cs, 57 + sumGainPairCl c1 c2 < 75 ∨ 57 + sumGainPairCl c2 c1 < 75)
  | [], _ => ⟨by simp, by simp⟩
  | c1 :: rest, h => by
    simp only [chkPairLoop, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨ih1, ih2⟩ := pairLoop_sound rest h.2
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hr
      · exact h.1.1.1
      · exact ih1 c hr
    · intro a ha b hb
      rcases List.mem_cons.1 ha with rfl | har <;> rcases List.mem_cons.1 hb with rfl | hbr
      · exact Or.inl h.1.1.2
      · exact Or.inl (h.1.2 b hbr)
      · exact Or.inr (h.1.2 a har)
      · exact ih2 a har b hbr

lemma addUnique_nodup (l : List ℕ) (x : ℕ) (h : l.Nodup) : (addUnique l x).Nodup := by
  unfold addUnique
  split_ifs with hc
  · exact h
  · exact List.nodup_cons.2 ⟨fun hm => hc (List.contains_iff_mem.2 hm), h⟩

lemma addUnique_mem (l : List ℕ) (x y : ℕ) : y ∈ addUnique l x ↔ y = x ∨ y ∈ l := by
  unfold addUnique
  split_ifs with hc
  · have hx : x ∈ l := List.contains_iff_mem.1 hc
    constructor
    · intro hy; exact Or.inr hy
    · rintro (rfl | hy); exact hx; exact hy
  · simp [List.mem_cons]

lemma foldl_add_eq_sum (l : List ℕ) (g : ℕ → ℕ) (hnodup : l.Nodup) :
    l.foldl (fun s v => s + g v) 0 = ∑ v ∈ l.toFinset, g v := by
  have aux : ∀ (xs : List ℕ) (init : ℕ), xs.Nodup →
      xs.foldl (fun s v => s + g v) init = init + ∑ v ∈ xs.toFinset, g v := by
    intro xs
    induction xs with
    | nil => intro init _; simp
    | cons a rest ih =>
      intro init hnd
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.1 hnd
      simp only [List.foldl_cons, List.toFinset_cons]
      rw [ih (init + g a) hnd', Finset.sum_insert (by simpa using ha)]
      omega
  simpa using aux l 0 hnodup

lemma foldl_m0Bound_eq :
    ∑ v : Fin 51, m0Bound v.val = 57 := by
  have h := h_sumBounds
  simp only [chkSumBounds, Bool.and_eq_true, beq_iff_eq] at h
  have h1 : (List.range 51).foldl (fun s v => s + m0Bound v) 0 = ∑ v ∈ (List.range 51).toFinset, m0Bound v :=
    foldl_add_eq_sum _ _ List.nodup_range
  rw [h1] at h
  have h2 : ∑ v : Fin 51, m0Bound v.val = ∑ v ∈ Finset.range 51, m0Bound v := by
    rw [Fin.sum_univ_eq_sum_range]
  have h3 : (List.range 51).toFinset = Finset.range 51 := by
    ext x; simp
  rw [h2, ← h3]
  exact h.1

lemma sumGainSingle_eq (d1 : Fin 73) :
    ∑ v : Fin 51, (if clHasVar (clData.getD d1.val []) v.val = true then gainVar v.val 1 else 0) =
      sumGainSingleCl (clData.getD d1.val []) := by
  obtain ⟨l0, l1, l2, heq, h0, h1, h2, _⟩ := clData_triple d1.val d1.isLt
  rw [heq]
  simp only [sumGainSingleCl]
  let vs := addUnique (addUnique [l0 / 2] (l1 / 2)) (l2 / 2)
  have hnd : vs.Nodup := addUnique_nodup _ _ (addUnique_nodup _ _ (List.nodup_singleton _))
  rw [foldl_add_eq_sum vs (fun v => gainVar v 1) hnd]
  have hmem : ∀ v : ℕ, v ∈ vs ↔ v = l0 / 2 ∨ v = l1 / 2 ∨ v = l2 / 2 := by
    intro v
    simp only [vs, addUnique_mem, List.mem_singleton]
    tauto
  have hcl : ∀ v : ℕ, clHasVar [l0, l1, l2] v = true ↔ v ∈ vs.toFinset := by
    intro v
    simp only [clHasVar, Bool.or_eq_true, beq_iff_eq, List.mem_toFinset, hmem]
    tauto
  rw [Fin.sum_univ_eq_sum_range (fun v => if clHasVar [l0, l1, l2] v = true then gainVar v 1 else 0)]
  have hsub : vs.toFinset ⊆ Finset.range 51 := by
    intro v hv
    rw [List.mem_toFinset, hmem] at hv
    rw [Finset.mem_range]
    rcases hv with rfl | rfl | rfl <;> omega
  calc ∑ v ∈ Finset.range 51, (if clHasVar [l0, l1, l2] v = true then gainVar v 1 else 0)
      = ∑ v ∈ Finset.range 51, (if v ∈ vs.toFinset then gainVar v 1 else 0) := by
        apply Finset.sum_congr rfl; intro v _; simp [hcl]
    _ = ∑ v ∈ (Finset.range 51).filter (fun v => v ∈ vs.toFinset), gainVar v 1 := by
        rw [Finset.sum_filter]
    _ = ∑ v ∈ vs.toFinset, gainVar v 1 := by
        congr 1; ext v; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

lemma sumGainPair_eq (d1 d2 : Fin 73) :
    ∑ v : Fin 51, (let t := (if clHasVar (clData.getD d1.val []) v.val then 1 else 0) +
                            (if clHasVar (clData.getD d2.val []) v.val then 1 else 0)
                   if t = 0 then 0 else gainVar v.val t) =
      sumGainPairCl (clData.getD d1.val []) (clData.getD d2.val []) := by
  obtain ⟨a0, a1, a2, heq1, ha0, ha1, ha2, _⟩ := clData_triple d1.val d1.isLt
  obtain ⟨b0, b1, b2, heq2, hb0, hb1, hb2, _⟩ := clData_triple d2.val d2.isLt
  rw [heq1, heq2]
  simp only [sumGainPairCl]
  let vs := addUnique (addUnique (addUnique (addUnique (addUnique [a0 / 2] (a1 / 2))
    (a2 / 2)) (b0 / 2)) (b1 / 2)) (b2 / 2)
  have hnd : vs.Nodup :=
    addUnique_nodup _ _ (addUnique_nodup _ _ (addUnique_nodup _ _ (addUnique_nodup _ _
      (addUnique_nodup _ _ (List.nodup_singleton _)))))
  let g (v : ℕ) : ℕ :=
    let t := (if clHasVar [a0, a1, a2] v then 1 else 0) + (if clHasVar [b0, b1, b2] v then 1 else 0)
    gainVar v t
  rw [foldl_add_eq_sum vs g hnd]
  have hmem : ∀ v : ℕ, v ∈ vs ↔
      v = a0 / 2 ∨ v = a1 / 2 ∨ v = a2 / 2 ∨ v = b0 / 2 ∨ v = b1 / 2 ∨ v = b2 / 2 := by
    intro v
    simp only [vs, addUnique_mem, List.mem_singleton]
    tauto
  have hne0 : ∀ v : ℕ, ((if clHasVar [a0, a1, a2] v then 1 else 0) +
      (if clHasVar [b0, b1, b2] v then 1 else 0) ≠ 0) ↔ v ∈ vs.toFinset := by
    intro v
    rw [List.mem_toFinset, hmem]
    have hca : clHasVar [a0, a1, a2] v = true ↔ v = a0 / 2 ∨ v = a1 / 2 ∨ v = a2 / 2 := by
      simp only [clHasVar, Bool.or_eq_true, beq_iff_eq]; tauto
    have hcb : clHasVar [b0, b1, b2] v = true ↔ v = b0 / 2 ∨ v = b1 / 2 ∨ v = b2 / 2 := by
      simp only [clHasVar, Bool.or_eq_true, beq_iff_eq]; tauto
    cases h1 : clHasVar [a0, a1, a2] v <;> cases h2 : clHasVar [b0, b1, b2] v
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ne_eq, not_true_eq_false, false_iff]
      intro hor
      rcases hor with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Bool.false_ne_true (h1 ▸ hca.2 (Or.inl rfl))
      · exact Bool.false_ne_true (h1 ▸ hca.2 (Or.inr (Or.inl rfl)))
      · exact Bool.false_ne_true (h1 ▸ hca.2 (Or.inr (Or.inr rfl)))
      · exact Bool.false_ne_true (h2 ▸ hcb.2 (Or.inl rfl))
      · exact Bool.false_ne_true (h2 ▸ hcb.2 (Or.inr (Or.inl rfl)))
      · exact Bool.false_ne_true (h2 ▸ hcb.2 (Or.inr (Or.inr rfl)))
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ne_eq, Nat.one_ne_zero,
        not_false_eq_true, true_iff]
      rcases hcb.1 h2 with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ne_eq, Nat.one_ne_zero,
        not_false_eq_true, true_iff]
      rcases hca.1 h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · refine ⟨fun _ => ?_, fun _ => by decide⟩
      rcases hca.1 h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  have hsub : vs.toFinset ⊆ Finset.range 51 := by
    intro v hv
    rw [List.mem_toFinset, hmem] at hv
    rw [Finset.mem_range]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [Fin.sum_univ_eq_sum_range (fun v =>
    let t := (if clHasVar [a0, a1, a2] v then 1 else 0) + (if clHasVar [b0, b1, b2] v then 1 else 0)
    if t = 0 then 0 else gainVar v t)]
  calc ∑ v ∈ Finset.range 51,
        (let t := (if clHasVar [a0, a1, a2] v then 1 else 0) + (if clHasVar [b0, b1, b2] v then 1 else 0)
         if t = 0 then 0 else gainVar v t)
      = ∑ v ∈ Finset.range 51, (if v ∈ vs.toFinset then g v else 0) := by
        apply Finset.sum_congr rfl; intro v _
        by_cases h : (if clHasVar [a0, a1, a2] v then 1 else 0) + (if clHasVar [b0, b1, b2] v then 1 else 0) = 0
        · have hn : v ∉ vs.toFinset := fun hm => (hne0 v).2 hm h
          simp only [h, hn, ↓reduceIte]
        · have hm : v ∈ vs.toFinset := (hne0 v).1 h
          simp only [h, hm, ↓reduceIte, g]
    _ = ∑ v ∈ (Finset.range 51).filter (fun v => v ∈ vs.toFinset), g v := by rw [Finset.sum_filter]
    _ = ∑ v ∈ vs.toFinset, g v := by
        congr 1; ext v; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

lemma sumGainPair_symm (d1 d2 : Fin 73) :
    sumGainPairCl (clData.getD d1.val []) (clData.getD d2.val []) =
    sumGainPairCl (clData.getD d2.val []) (clData.getD d1.val []) := by
  rw [← sumGainPair_eq d1 d2, ← sumGainPair_eq d2 d1]
  apply Finset.sum_congr rfl; intro v _
  simp only [Nat.add_comm]

lemma sumGainSingle_lt (d1 : Fin 73) : 57 + sumGainSingleCl (clData.getD d1.val []) < 74 := by
  have h := h_sumBounds
  simp only [chkSumBounds, Bool.and_eq_true] at h
  have h1 := (pairLoop_sound clData h.2).1
  apply h1
  rw [List.getD_eq_getElem _ _ (by rw [clData_len]; exact d1.isLt)]
  exact List.getElem_mem _

lemma sumGainPair_lt (d1 d2 : Fin 73) : 57 + sumGainPairCl (clData.getD d1.val []) (clData.getD d2.val []) < 75 := by
  have h := h_sumBounds
  simp only [chkSumBounds, Bool.and_eq_true] at h
  have h2 := (pairLoop_sound clData h.2).2
  have hm1 : clData.getD d1.val [] ∈ clData := by
    rw [List.getD_eq_getElem _ _ (by rw [clData_len]; exact d1.isLt)]; exact List.getElem_mem _
  have hm2 : clData.getD d2.val [] ∈ clData := by
    rw [List.getD_eq_getElem _ _ (by rw [clData_len]; exact d2.isLt)]; exact List.getElem_mem _
  rcases h2 _ hm1 _ hm2 with hlt | hlt
  · exact hlt
  · rwa [sumGainPair_symm d2 d1] at hlt

lemma main_refute :
    ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ),
      ((∀ c : ℕ, c < Cp.length → ∀ p : ℕ, p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 < Cp.length) ∧
       (∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v)) ∧
      (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → naeL' Cp A c) ∧
      (∀ c : ℕ, c < Cp.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cp.length → d ≠ c → naeL' Cp A d) ∧
      (∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < clData.length ∧ (Cp.getD c []).map (img' f) = clData.getD d []) ∧
      Cp.length ≤ 75 := by
  rintro ⟨Cp, f, ⟨hsq1, hsq2⟩, hbad, hminl, honto, hlen_le⟩
  set m := Cp.length

  have hd_ex : ∀ c : Fin m, ∃ j : Fin 73, (Cp.getD c.val []).map (img' f) = clData.getD j.val [] := by
    intro c
    obtain ⟨j, hj, heq⟩ := honto c.val c.isLt
    rw [clData_len] at hj
    exact ⟨⟨j, hj⟩, heq⟩
  let d : Fin m → Fin 73 := fun c => Classical.choose (hd_ex c)
  have hd_map : ∀ c : Fin m, (Cp.getD c.val []).map (img' f) = clData.getD (d c).val [] :=
    fun c => Classical.choose_spec (hd_ex c)
  have hCp_len : ∀ c : Fin m, (Cp.getD c.val []).length = 3 := by
    intro c
    have h1 := congrArg List.length (hd_map c)
    rw [List.length_map, cl_clause_len (d c).val (d c).isLt] at h1
    exact h1
  have hCp_getD : ∀ (c : Fin m) (p : ℕ), p < 3 →
      img' f ((Cp.getD c.val []).getD p 0) = (clData.getD (d c).val []).getD p 0 := by
    intro c p hp
    have h1 : p < (Cp.getD c.val []).length := by rw [hCp_len c]; exact hp
    have h3 := congrArg (fun l => l.getD p 0) (hd_map c)
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h1), List.getElem_map,
      ← List.getD_eq_getElem _ _ h1] at h3
    exact h3
  have hCp_var_map : ∀ (c : Fin m) (p : ℕ), p < 3 →
      f ((Cp.getD c.val []).getD p 0 / 2) / 2 = (clData.getD (d c).val []).getD p 0 / 2 := by
    intro c p hp
    rw [← img'_div2 f, hCp_getD c p hp]
  have hCp_vars_distinct : ∀ (c : Fin m) (p q : ℕ), p < 3 → q < 3 → p ≠ q →
      (Cp.getD c.val []).getD p 0 / 2 ≠ (Cp.getD c.val []).getD q 0 / 2 := by
    intro c p q hp hq hpq heq
    have h1 := hCp_var_map c p hp
    have h2 := hCp_var_map c q hq
    rw [heq] at h1
    exact cl_vars_distinct (d c).val p q (d c).isLt hp hq hpq (h1.symm.trans h2)

  have hd_surj : Function.Surjective d := by
    intro j
    by_contra hnot
    push Not at hnot
    let W := dropWits.getD j.val 0
    let A : ℕ → Bool := fun w => W.testBit (f w / 2) != (f w % 2 == 1)
    apply hbad
    refine ⟨A, ?_⟩
    intro c hc
    let cf : Fin m := ⟨c, hc⟩
    have hne : (d cf).val ≠ j.val := fun h => hnot cf (Fin.ext h)
    have hok := dropWits_sound j.val (d cf).val j.isLt (d cf).isLt hne
    obtain ⟨p, hp, q, hq, hneq⟩ := naeClause3_sound _ _ hok
    rw [cl_clause_len (d cf).val (d cf).isLt] at hp hq
    refine ⟨p, by rw [hCp_len cf]; exact hp, q, by rw [hCp_len cf]; exact hq, ?_⟩
    rw [litVal_pullback W.testBit f, litVal_pullback W.testBit f, hCp_getD cf p hp, hCp_getD cf q hq]
    exact hneq

  let mult (j : Fin 73) : ℕ := (Finset.univ.filter fun c : Fin m => d c = j).card
  have hmult_pos : ∀ j : Fin 73, 1 ≤ mult j := by
    intro j
    obtain ⟨c, hc⟩ := hd_surj j
    exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
  have hsum_mult : ∑ j : Fin 73, mult j = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin 73))) (f := d) (fun _ _ => Finset.mem_univ _)
    simpa [mult] using h1.symm
  have hm_ge73 : 73 ≤ m := by
    calc 73 = ∑ _j : Fin 73, 1 := by simp
      _ ≤ ∑ j : Fin 73, mult j := Finset.sum_le_sum fun j _ => hmult_pos j
      _ = m := hsum_mult
  set r := m - 73
  have hr_le2 : r ≤ 2 := by omega
  have hsum_extra : ∑ j : Fin 73, (mult j - 1) = r := by
    have h1 : (∑ j : Fin 73, (mult j - 1)) + 73 = ∑ j : Fin 73, mult j := by
      have : ∑ j : Fin 73, (mult j - 1 + 1) = (∑ j : Fin 73, (mult j - 1)) + ∑ _j : Fin 73, 1 :=
        Finset.sum_add_distrib
      have heq : ∑ j : Fin 73, (mult j - 1 + 1) = ∑ j : Fin 73, mult j := by
        apply Finset.sum_congr rfl; intro j _; have := hmult_pos j; omega
      simpa [heq] using this.symm
    omega

  have hvOf_lt : ∀ w : Fin m, f w.val / 2 < 51 := by
    intro w
    obtain ⟨c, hc, p, hp, heq⟩ := hsq2 w.val w.isLt
    let cf : Fin m := ⟨c, hc⟩
    rw [hCp_len cf] at hp
    rw [← heq, hCp_var_map cf p hp]
    exact cl_var_lt51 (d cf).val p (d cf).isLt hp
  let vOf : Fin m → Fin 51 := fun w => ⟨f w.val / 2, hvOf_lt w⟩
  let F (v : Fin 51) : Finset (Fin m) := Finset.univ.filter fun w => vOf w = v
  have hsum_F : ∑ v : Fin 51, (F v).card = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin 51))) (f := vOf) (fun _ _ => Finset.mem_univ _)
    simpa [F] using h1.symm

  let occCp (w : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun c =>
      (Cp.getD c.val []).getD 0 0 / 2 = w.val ∨
      (Cp.getD c.val []).getD 1 0 / 2 = w.val ∨
      (Cp.getD c.val []).getD 2 0 / 2 = w.val
  have hmem_occCp : ∀ (w c : Fin m),
      c ∈ occCp w ↔ ∃ p < 3, (Cp.getD c.val []).getD p 0 / 2 = w.val := by
    intro w c
    simp only [occCp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h0 | h1 | h2)
      · exact ⟨0, by omega, h0⟩
      · exact ⟨1, by omega, h1⟩
      · exact ⟨2, by omega, h2⟩
    · rintro ⟨p, hp, h⟩
      match p, hp with
      | 0, _ => exact Or.inl h
      | 1, _ => exact Or.inr (Or.inl h)
      | 2, _ => exact Or.inr (Or.inr h)
  have hoccCp_ge2 : ∀ w : Fin m, 2 ≤ (occCp w).card := by
    intro w
    obtain ⟨c0, hc0, p0, hp0, heq0⟩ := hsq2 w.val w.isLt
    let c0f : Fin m := ⟨c0, hc0⟩
    rw [hCp_len c0f] at hp0
    have hc0_mem : c0f ∈ occCp w := (hmem_occCp w c0f).2 ⟨p0, hp0, heq0⟩
    by_contra hlt2
    have hcard1 : (occCp w).card = 1 := by
      have hpos : 1 ≤ (occCp w).card := Finset.card_pos.2 ⟨c0f, hc0_mem⟩
      omega
    have huniq : ∀ c : Fin m, c ∈ occCp w → c = c0f := by
      intro c hc
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
      have h1 : c0f = x := Finset.mem_singleton.1 (hx ▸ hc0_mem)
      have h2 : c = x := Finset.mem_singleton.1 (hx ▸ hc)
      exact h2.trans h1.symm
    obtain ⟨A, hA⟩ := hminl c0 hc0
    let q0 : ℕ := if p0 = 0 then 1 else 0
    have hq0_lt : q0 < 3 := by simp only [q0]; split_ifs <;> omega
    have hq0_ne : q0 ≠ p0 := by simp only [q0]; split_ifs <;> omega
    let lp0 := (Cp.getD c0 []).getD p0 0
    let lq0 := (Cp.getD c0 []).getD q0 0
    let b : Bool := (!(litVal A lq0)) != (lp0 % 2 == 1)
    let A' : ℕ → Bool := Function.update A w.val b
    apply hbad
    refine ⟨A', ?_⟩
    intro c hc
    by_cases hcc0 : c = c0
    · subst hcc0
      refine ⟨p0, by rw [hCp_len c0f]; exact hp0, q0, by rw [hCp_len c0f]; exact hq0_lt, ?_⟩
      have hne_q0 : lq0 / 2 ≠ w.val := by
        rw [← heq0]
        exact hCp_vars_distinct c0f q0 p0 hq0_lt hp0 hq0_ne
      have hval_q0 : litVal A' lq0 = litVal A lq0 := by
        simp only [litVal, A', Function.update_of_ne hne_q0]
      have hval_p0 : litVal A' lp0 = !(litVal A lq0) := by
        simp only [litVal, A', lp0, heq0, Function.update_self, b]
        cases A (lq0 / 2) <;> cases (lq0 % 2 == 1) <;> cases (lp0 % 2 == 1) <;> rfl
      change litVal A' lp0 ≠ litVal A' lq0
      rw [hval_p0, hval_q0]
      cases litVal A lq0 <;> decide
    · obtain ⟨p, hp, q, hq, hneq⟩ := hA c hc hcc0
      let cf : Fin m := ⟨c, hc⟩
      have hnotmem : cf ∉ occCp w := fun hm => hcc0 (congrArg Fin.val (huniq cf hm))
      have hne_all : ∀ k < 3, (Cp.getD c []).getD k 0 / 2 ≠ w.val := by
        intro k hk heqk
        exact hnotmem ((hmem_occCp w cf).2 ⟨k, hk, heqk⟩)
      rw [hCp_len cf] at hp hq
      refine ⟨p, by rw [hCp_len cf]; exact hp, q, by rw [hCp_len cf]; exact hq, ?_⟩
      have h1 : litVal A' ((Cp.getD c []).getD p 0) = litVal A ((Cp.getD c []).getD p 0) := by
        simp only [litVal, A', Function.update_of_ne (hne_all p hp)]
      have h2 : litVal A' ((Cp.getD c []).getD q 0) = litVal A ((Cp.getD c []).getD q 0) := by
        simp only [litVal, A', Function.update_of_ne (hne_all q hq)]
      rw [h1, h2]; exact hneq

  let occClFin (v : Fin 51) : Finset (Fin 73) :=
    Finset.univ.filter fun j => clHasVar (clData.getD j.val []) v.val = true
  have hoccClFin_card : ∀ v : Fin 51, (occClFin v).card = degList.getD v.val 0 := by
    intro v
    rw [degList_getD v.val v.isLt]
    rw [← List.toFinset_card_of_nodup (occList_nodup v.val v.isLt)]
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj
      rw [List.mem_toFinset, occList_mem_iff v.val j.val v.isLt j.isLt]
      exact (Finset.mem_filter.1 hj).2
    · intro j1 _ j2 _ h; exact Fin.ext h
    · intro x hx
      rw [List.mem_toFinset] at hx
      have hx73 : x < 73 := occList_lt73 v.val x v.isLt hx
      refine ⟨⟨x, hx73⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (occList_mem_iff v.val x v.isLt hx73).1 hx⟩, rfl⟩
  let tOf (v : Fin 51) : ℕ := ∑ j ∈ occClFin v, (mult j - 1)
  have htOf_le : ∀ v : Fin 51, tOf v ≤ r := by
    intro v
    calc tOf v = ∑ j ∈ occClFin v, (mult j - 1) := rfl
      _ ≤ ∑ j : Fin 73, (mult j - 1) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = r := hsum_extra
  let clsOf (v : Fin 51) : Finset (Fin m) :=
    Finset.univ.filter fun c => d c ∈ occClFin v
  have hclsOf_card : ∀ v : Fin 51, (clsOf v).card = degList.getD v.val 0 + tOf v := by
    intro v
    have h1 := Finset.card_eq_sum_card_fiberwise (s := clsOf v) (t := occClFin v) (f := d)
      (fun c hc => (Finset.mem_filter.1 hc).2)
    have h2 : ∑ j ∈ occClFin v, (Finset.filter (fun c => d c = j) (clsOf v)).card =
        ∑ j ∈ occClFin v, mult j := by
      apply Finset.sum_congr rfl; intro j hj
      apply congrArg Finset.card; ext c
      simp only [clsOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
    rw [h1, h2, ← hoccClFin_card v]
    have h3 : ∑ j ∈ occClFin v, mult j = ∑ j ∈ occClFin v, (1 + (mult j - 1)) := by
      apply Finset.sum_congr rfl; intro j _; have := hmult_pos j; omega
    rw [h3, Finset.sum_add_distrib]
    simp [tOf]
  have hoccCp_disj : ∀ (v : Fin 51) (w1 w2 : Fin m), w1 ∈ F v → w2 ∈ F v → w1 ≠ w2 →
      Disjoint (occCp w1) (occCp w2) := by
    intro v w1 w2 hw1 hw2 hne
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨p1, hp1, heq1⟩ := (hmem_occCp w1 c).1 hc1
    obtain ⟨p2, hp2, heq2⟩ := (hmem_occCp w2 c).1 hc2
    have hv1 : (clData.getD (d c).val []).getD p1 0 / 2 = v.val := by
      rw [← hCp_var_map c p1 hp1, heq1]
      exact congrArg Fin.val (Finset.mem_filter.1 hw1).2
    have hv2 : (clData.getD (d c).val []).getD p2 0 / 2 = v.val := by
      rw [← hCp_var_map c p2 hp2, heq2]
      exact congrArg Fin.val (Finset.mem_filter.1 hw2).2
    have hp12 : p1 = p2 := by
      by_contra hne_p
      exact cl_vars_distinct (d c).val p1 p2 (d c).isLt hp1 hp2 hne_p (hv1.trans hv2.symm)
    subst hp12
    exact hne (Fin.ext (heq1.symm.trans heq2))
  have hclsOf_eq : ∀ v : Fin 51, clsOf v = (F v).biUnion occCp := by
    intro v
    ext c
    simp only [clsOf, occClFin, F, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, hmem_occCp]
    constructor
    · intro hhas
      obtain ⟨p, hp, heqp⟩ := (clHasVar_iff (d c).val v.val (d c).isLt).1 hhas
      have hwp : (Cp.getD c.val []).getD p 0 / 2 < m :=
        hsq1 c.val c.isLt p (by rw [hCp_len c]; exact hp)
      let w : Fin m := ⟨(Cp.getD c.val []).getD p 0 / 2, hwp⟩
      refine ⟨w, Fin.ext ?_, p, hp, rfl⟩
      exact (hCp_var_map c p hp).trans heqp
    · rintro ⟨w, hwv, p, hp, heqp⟩
      rw [clHasVar_iff (d c).val v.val (d c).isLt]
      refine ⟨p, hp, ?_⟩
      rw [← hCp_var_map c p hp, heqp]
      exact congrArg Fin.val hwv
  have hF_deg_bound : ∀ v : Fin 51, 2 * (F v).card ≤ degList.getD v.val 0 + tOf v := by
    intro v
    calc 2 * (F v).card
        = ∑ _w ∈ F v, 2 := by simp [mul_comm]
      _ ≤ ∑ w ∈ F v, (occCp w).card := Finset.sum_le_sum fun w _ => hoccCp_ge2 w
      _ = ((F v).biUnion occCp).card := by
          rw [Finset.card_biUnion]
          intro w1 hw1 w2 hw2 hne
          exact hoccCp_disj v w1 w2 hw1 hw2 hne
      _ = (clsOf v).card := by rw [hclsOf_eq v]
      _ = degList.getD v.val 0 + tOf v := hclsOf_card v

  have hF_t0_bound : ∀ v : Fin 51, tOf v = 0 → (F v).card ≤ m0Bound v.val := by
    intro v ht0
    have hdeg := degList_getD v.val v.isLt
    let occ := occList.getD v.val []
    set deg := occ.length
    have hdeg_le : 2 * (F v).card ≤ deg := by
      have := hF_deg_bound v
      rw [ht0, Nat.add_zero, hdeg] at this
      exact this
    by_cases hsimple : deg < 4 ∨ v.val = 9 ∨ v.val = 14
    · have hm0 := h_m0Basic
      simp only [chkM0Basic, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm0
      have h1 := (hm0 v.val v.isLt).1.1
      have hcond : (decide (degList.getD v.val 0 < 4) || (v.val == 9) || (v.val == 14)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hdeg]
        rcases hsimple with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
      rw [hcond] at h1
      simp only [↓reduceIte, decide_eq_true_eq, hdeg] at h1
      omega
    · push Not at hsimple
      obtain ⟨hdeg4, hv9, hv14⟩ := hsimple

      have hmult1 : ∀ j ∈ occClFin v, mult j = 1 := by
        intro j hj
        have hle : mult j - 1 ≤ tOf v :=
          Finset.single_le_sum (f := fun j => mult j - 1) (fun _ _ => Nat.zero_le _) hj
        have hpos := hmult_pos j
        omega
      have hd_inj_cls : ∀ c1 ∈ clsOf v, ∀ c2 ∈ clsOf v, d c1 = d c2 → c1 = c2 := by
        intro c1 hc1 c2 hc2 heq
        have hj : d c1 ∈ occClFin v := (Finset.mem_filter.1 hc1).2
        have h1 : mult (d c1) = 1 := hmult1 (d c1) hj
        obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
        have h1' : c1 = x := Finset.mem_singleton.1 (hx ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        have h2' : c2 = x := Finset.mem_singleton.1 (hx ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, heq.symm⟩)
        exact h1'.trans h2'.symm

      have hsp := h_splitAll
      simp only [chkSplitAll, List.all_eq_true, List.mem_range] at hsp
      have hspv := hsp v.val v.isLt
      have hcond_false : (decide (deg < 4) || (v.val == 9) || (v.val == 14)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        exact ⟨⟨by omega, hv9⟩, hv14⟩
      simp only [chkSplitVar] at hspv
      change (if (decide (deg < 4) || (v.val == 9) || (v.val == 14)) = true then true else _) = true at hspv
      rw [hcond_false] at hspv
      simp only [Bool.false_eq_true, ↓reduceIte] at hspv

      let mkM (w0 : Fin m) : ℕ :=
        mkMask (fun i => decide (∃ c ∈ occCp w0, (d c).val = occ.getD i 0)) deg
      have hmkM_bit : ∀ (w0 : Fin m) (i : ℕ), i < deg →
          ((mkM w0).testBit i = true ↔ ∃ c ∈ occCp w0, (d c).val = occ.getD i 0) := by
        intro w0 i hi_lt
        rw [show (mkM w0).testBit i = (decide (i < deg) && decide (∃ c ∈ occCp w0, (d c).val = occ.getD i 0)) from
          mkMask_testBit _ deg i, decide_eq_true hi_lt, Bool.true_and, decide_eq_true_eq]
      have hmkM_popc : ∀ w0 ∈ F v, popc (mkM w0) deg = (occCp w0).card := by
        intro w0 hw0
        rw [popc_eq_card_filter]
        apply Finset.card_bij (fun i hi =>
          Classical.choose ((hmkM_bit w0 i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)).1
            (Finset.mem_filter.1 hi).2))
        · intro i hi
          exact (Classical.choose_spec ((hmkM_bit w0 i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)).1
            (Finset.mem_filter.1 hi).2)).1
        · intro i1 hi1 i2 hi2 heq
          have hi1_lt : i1 < deg := Finset.mem_range.1 (Finset.mem_filter.1 hi1).1
          have hi2_lt : i2 < deg := Finset.mem_range.1 (Finset.mem_filter.1 hi2).1
          have hs1 := (Classical.choose_spec ((hmkM_bit w0 i1 hi1_lt).1 (Finset.mem_filter.1 hi1).2)).2
          have hs2 := (Classical.choose_spec ((hmkM_bit w0 i2 hi2_lt).1 (Finset.mem_filter.1 hi2).2)).2
          have hget : occ.getD i1 0 = occ.getD i2 0 := by rw [← hs1, ← hs2, heq]
          rw [List.getD_eq_getElem _ _ hi1_lt, List.getD_eq_getElem _ _ hi2_lt] at hget
          exact (List.Nodup.getElem_inj_iff (occList_nodup v.val v.isLt)).1 hget
        · intro c hc
          have hc_cls : c ∈ clsOf v := by
            rw [hclsOf_eq v]; exact Finset.mem_biUnion.2 ⟨w0, hw0, hc⟩
          have hd_occ : (d c).val ∈ occ :=
            (occList_mem_iff v.val (d c).val v.isLt (d c).isLt).2 (Finset.mem_filter.1 (Finset.mem_filter.1 hc_cls).2).2
          obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hd_occ
          have hget_i : occ.getD i 0 = (d c).val := by rw [List.getD_eq_getElem _ _ hi_lt]; exact hi_eq
          have hex : ∃ c' ∈ occCp w0, (d c').val = occ.getD i 0 := ⟨c, hc, hget_i.symm⟩
          have hi_mem : i ∈ (Finset.range deg).filter fun i => (mkM w0).testBit i = true :=
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hi_lt, (hmkM_bit w0 i hi_lt).2 hex⟩
          refine ⟨i, hi_mem, ?_⟩
          have hspec := Classical.choose_spec ((hmkM_bit w0 i hi_lt).1 (Finset.mem_filter.1 hi_mem).2)
          have hc'_cls : Classical.choose ((hmkM_bit w0 i hi_lt).1 (Finset.mem_filter.1 hi_mem).2) ∈ clsOf v := by
            rw [hclsOf_eq v]; exact Finset.mem_biUnion.2 ⟨w0, hw0, hspec.1⟩
          exact hd_inj_cls _ hc'_cls c hc_cls (Fin.ext (hspec.2.trans hget_i))

      have hkill : ∀ (w0 : Fin m), w0 ∈ F v →
          (∀ W ∈ splitWits.getD v.val [], ∀ cl ∈ clData, clHasVar cl v.val = true ∨ naeClause3 cl W = true) →
          (∃ W ∈ splitWits.getD v.val [],
            let b0 := badMaskAux v.val W false occ 1 0
            let b1 := badMaskAux v.val W true occ 1 0
            let full := (1 <<< deg) - 1
            ((mkM w0 &&& b0 == 0) && ((full ^^^ mkM w0) &&& b1 == 0)) = true ∨
            ((mkM w0 &&& b1 == 0) && ((full ^^^ mkM w0) &&& b0 == 0)) = true) →
          False := by
        intro w0 hw0 hwitsOut ⟨W, hWmem, hcov⟩
        have hstep : ∃ bw0 bw1 : Bool,
            mkM w0 &&& badMaskAux v.val W bw0 occ 1 0 = 0 ∧
            (((1 <<< deg) - 1) ^^^ mkM w0) &&& badMaskAux v.val W bw1 occ 1 0 = 0 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcov
          rcases hcov with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact ⟨false, true, h0, h1⟩
          · exact ⟨true, false, h0, h1⟩
        obtain ⟨bw0, bw1, hcov0, hcov1⟩ := hstep
        let A : ℕ → Bool := fun w =>
          (if f w / 2 = v.val then (if w = w0.val then bw0 else bw1) else W.testBit (f w / 2)) != (f w % 2 == 1)
        apply hbad
        refine ⟨A, ?_⟩
        intro c hc
        let cf : Fin m := ⟨c, hc⟩
        by_cases hhas : clHasVar (clData.getD (d cf).val []) v.val = true
        · have hcf_cls : cf ∈ clsOf v :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hhas⟩⟩
          have hd_mem : (d cf).val ∈ occ :=
            (occList_mem_iff v.val (d cf).val v.isLt (d cf).isLt).2 hhas
          obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hd_mem
          have hget_i : occ.getD i 0 = (d cf).val := by rw [List.getD_eq_getElem _ _ hi_lt]; exact hi_eq
          have hfull_bit : (((1 <<< deg) - 1)).testBit i = true := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true hi_lt
          by_cases hcw0 : cf ∈ occCp w0
          · have hbit_m : (mkM w0).testBit i = true :=
              (hmkM_bit w0 i hi_lt).2 ⟨cf, hcw0, hget_i.symm⟩
            have hbit_bad : (badMaskAux v.val W bw0 occ 1 0).testBit i = false := by
              have h0 := congrArg (fun x => x.testBit i) hcov0
              rw [Nat.testBit_and, hbit_m, Bool.true_and, Nat.zero_testBit] at h0
              exact h0
            have hnae_ov : naeClause3Ov (clData.getD (d cf).val []) W v.val bw0 = true := by
              have hb := badMask_sound v.val W bw0 occ i hi_lt
              rw [hget_i, hbit_bad] at hb
              cases hnv : naeClause3Ov (clData.getD (d cf).val []) W v.val bw0
              · rw [hnv] at hb; cases hb
              · rfl
            obtain ⟨p, hp, q, hq, hneq⟩ := naeClause3Ov_sound _ _ _ _ hnae_ov
            rw [cl_clause_len (d cf).val (d cf).isLt] at hp hq
            refine ⟨p, by rw [hCp_len cf]; exact hp, q, by rw [hCp_len cf]; exact hq, ?_⟩
            have hlit_eq : ∀ k < 3,
                litVal A ((Cp.getD c []).getD k 0) =
                litVal (fun u => if u = v.val then bw0 else W.testBit u) ((clData.getD (d cf).val []).getD k 0) := by
              intro k hk
              rw [← hCp_getD cf k hk, ← litVal_pullback (fun u => if u = v.val then bw0 else W.testBit u) f]
              simp only [litVal, A]
              let wv := (Cp.getD c []).getD k 0 / 2
              have hinner : (if f wv / 2 = v.val then (if wv = w0.val then bw0 else bw1) else W.testBit (f wv / 2)) =
                  (if f wv / 2 = v.val then bw0 else W.testBit (f wv / 2)) := by
                by_cases hv : f wv / 2 = v.val
                · simp only [hv, ↓reduceIte]
                  have hwk_lt : wv < m := hsq1 c hc k (by rw [hCp_len cf]; exact hk)
                  let wk : Fin m := ⟨wv, hwk_lt⟩
                  have hwk_F : wk ∈ F v := Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext hv⟩
                  have hcf_wk : cf ∈ occCp wk := (hmem_occCp wk cf).2 ⟨k, hk, rfl⟩
                  have hwk_eq : wk = w0 := by
                    by_contra hne
                    exact Finset.disjoint_left.1 (hoccCp_disj v wk w0 hwk_F hw0 hne) hcf_wk hcw0
                  have hval_eq : wv = w0.val := congrArg Fin.val hwk_eq
                  simp only [hval_eq, ↓reduceIte]
                · simp only [hv, ↓reduceIte]
              exact congrArg (fun x => (x != (f wv % 2 == 1)) != (((Cp.getD c []).getD k 0) % 2 == 1)) hinner
            rw [hlit_eq p hp, hlit_eq q hq]; exact hneq
          · have hbit_m : (mkM w0).testBit i = false := by
              cases hb : (mkM w0).testBit i
              · rfl
              · exfalso
                obtain ⟨c', hc', heq'⟩ := (hmkM_bit w0 i hi_lt).1 hb
                have hc'_cls : c' ∈ clsOf v := by
                  rw [hclsOf_eq v]; exact Finset.mem_biUnion.2 ⟨w0, hw0, hc'⟩
                have heqc : c' = cf := hd_inj_cls c' hc'_cls cf hcf_cls (Fin.ext (heq'.trans hget_i))
                exact hcw0 (heqc ▸ hc')
            have hbit_comp : (((1 <<< deg) - 1) ^^^ mkM w0).testBit i = true := by
              rw [Nat.testBit_xor, hfull_bit, hbit_m]; rfl
            have hbit_bad : (badMaskAux v.val W bw1 occ 1 0).testBit i = false := by
              have h0 := congrArg (fun x => x.testBit i) hcov1
              rw [Nat.testBit_and, hbit_comp, Bool.true_and, Nat.zero_testBit] at h0
              exact h0
            have hnae_ov : naeClause3Ov (clData.getD (d cf).val []) W v.val bw1 = true := by
              have hb := badMask_sound v.val W bw1 occ i hi_lt
              rw [hget_i, hbit_bad] at hb
              cases hnv : naeClause3Ov (clData.getD (d cf).val []) W v.val bw1
              · rw [hnv] at hb; cases hb
              · rfl
            obtain ⟨p, hp, q, hq, hneq⟩ := naeClause3Ov_sound _ _ _ _ hnae_ov
            rw [cl_clause_len (d cf).val (d cf).isLt] at hp hq
            refine ⟨p, by rw [hCp_len cf]; exact hp, q, by rw [hCp_len cf]; exact hq, ?_⟩
            have hlit_eq : ∀ k < 3,
                litVal A ((Cp.getD c []).getD k 0) =
                litVal (fun u => if u = v.val then bw1 else W.testBit u) ((clData.getD (d cf).val []).getD k 0) := by
              intro k hk
              rw [← hCp_getD cf k hk, ← litVal_pullback (fun u => if u = v.val then bw1 else W.testBit u) f]
              simp only [litVal, A]
              let wv := (Cp.getD c []).getD k 0 / 2
              have hinner : (if f wv / 2 = v.val then (if wv = w0.val then bw0 else bw1) else W.testBit (f wv / 2)) =
                  (if f wv / 2 = v.val then bw1 else W.testBit (f wv / 2)) := by
                by_cases hv : f wv / 2 = v.val
                · simp only [hv, ↓reduceIte]
                  have hne_w0 : wv ≠ w0.val := fun heq => hcw0 ((hmem_occCp w0 cf).2 ⟨k, hk, heq⟩)
                  simp only [hne_w0, ↓reduceIte]
                · simp only [hv, ↓reduceIte]
              exact congrArg (fun x => (x != (f wv % 2 == 1)) != (((Cp.getD c []).getD k 0) % 2 == 1)) hinner
            rw [hlit_eq p hp, hlit_eq q hq]; exact hneq
        · have hcl_mem : clData.getD (d cf).val [] ∈ clData := by
            rw [List.getD_eq_getElem _ _ (by rw [clData_len]; exact (d cf).isLt)]
            exact List.getElem_mem _
          have hok : naeClause3 (clData.getD (d cf).val []) W = true := by
            rcases hwitsOut W hWmem _ hcl_mem with h1 | h2
            · exact absurd h1 hhas
            · exact h2
          obtain ⟨p, hp, q, hq, hneq⟩ := naeClause3_sound _ _ hok
          rw [cl_clause_len (d cf).val (d cf).isLt] at hp hq
          refine ⟨p, by rw [hCp_len cf]; exact hp, q, by rw [hCp_len cf]; exact hq, ?_⟩
          have hlit_eq : ∀ k < 3,
              litVal A ((Cp.getD c []).getD k 0) =
              litVal W.testBit ((clData.getD (d cf).val []).getD k 0) := by
            intro k hk
            rw [← hCp_getD cf k hk, ← litVal_pullback W.testBit f]
            simp only [litVal, A]
            have hne_v : f ((Cp.getD c []).getD k 0 / 2) / 2 ≠ v.val := by
              rw [hCp_var_map cf k hk]
              intro heq
              exact hhas ((clHasVar_iff (d cf).val v.val (d cf).isLt).2 ⟨k, hk, heq⟩)
            simp only [hne_v, ↓reduceIte]
            rfl
          rw [hlit_eq p hp, hlit_eq q hq]; exact hneq

      by_cases hv15 : v.val = 15
      ·
        have hm015 : m0Bound v.val = 2 := by simp [m0Bound, hv15]
        rw [hm015]
        by_contra hgt2
        have hdeg6 : deg = 6 := by
          have hd15 : degList.getD 15 0 = 6 := by decide
          rw [← hdeg, hv15]; exact hd15
        have hF3 : (F v).card = 3 := by omega
        have hall2 : ∀ w ∈ F v, (occCp w).card = 2 := by
          have hsum_occ : ∑ w ∈ F v, (occCp w).card = 6 := by
            have h1 : (clsOf v).card = 6 := by rw [hclsOf_card v, ht0, Nat.add_zero, hdeg]; exact hdeg6
            rw [hclsOf_eq v, Finset.card_biUnion (fun w1 hw1 w2 hw2 hne => hoccCp_disj v w1 w2 hw1 hw2 hne)] at h1
            exact h1
          intro w hw
          have hsum_rest : ∑ u ∈ (F v).erase w, (occCp u).card ≥ 4 := by
            calc ∑ u ∈ (F v).erase w, (occCp u).card
                ≥ ∑ _u ∈ (F v).erase w, 2 := Finset.sum_le_sum fun u _ => hoccCp_ge2 u
              _ = ((F v).erase w).card * 2 := by simp
              _ = 4 := by rw [Finset.card_erase_of_mem hw, hF3]
          have hadd := Finset.add_sum_erase (F v) (fun u => (occCp u).card) hw
          have hw2 := hoccCp_ge2 w
          omega

        have h0_lt : 0 < deg := by omega
        have hd0_mem : occ.getD 0 0 ∈ occ := by
          rw [List.getD_eq_getElem _ _ h0_lt]; exact List.getElem_mem _
        have hd0_lt : occ.getD 0 0 < 73 := occList_lt73 v.val _ v.isLt hd0_mem
        obtain ⟨c0, hc0_eq⟩ := hd_surj ⟨occ.getD 0 0, hd0_lt⟩
        have hc0_cls : c0 ∈ clsOf v := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          rw [hc0_eq]
          exact (occList_mem_iff v.val _ v.isLt hd0_lt).1 hd0_mem
        rw [hclsOf_eq v, Finset.mem_biUnion] at hc0_cls
        obtain ⟨wFirst, hwFirst, hc0_occ⟩ := hc0_cls
        have hex_other : ∃ w0 ∈ F v, w0 ≠ wFirst := by
          have hne_em : ((F v).erase wFirst).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hwFirst, hF3]; omega
          obtain ⟨w0, hw0⟩ := hne_em
          exact ⟨w0, Finset.mem_of_mem_erase hw0, (Finset.mem_erase.1 hw0).1⟩
        obtain ⟨w0, hw0, hw0_ne⟩ := hex_other
        have hbit0_false : (mkM w0).testBit 0 = false := by
          cases hb : (mkM w0).testBit 0
          · rfl
          · exfalso
            obtain ⟨c', hc', heq'⟩ := (hmkM_bit w0 0 h0_lt).1 hb
            have hc'_cls : c' ∈ clsOf v := by
              rw [hclsOf_eq v]; exact Finset.mem_biUnion.2 ⟨w0, hw0, hc'⟩
            have hc0_cls' : c0 ∈ clsOf v := by
              rw [hclsOf_eq v]; exact Finset.mem_biUnion.2 ⟨wFirst, hwFirst, hc0_occ⟩
            have heqc : c' = c0 := hd_inj_cls c' hc'_cls c0 hc0_cls' (Fin.ext (by rw [hc0_eq]; exact heq'))
            exact Finset.disjoint_left.1 (hoccCp_disj v w0 wFirst hw0 hwFirst hw0_ne) (heqc ▸ hc') hc0_occ
        have hmkM_lt64 : mkM w0 < 64 := by
          have h1 := mkMask_lt (fun i => decide (∃ c ∈ occCp w0, (d c).val = occ.getD i 0)) deg
          change mkM w0 < 1 <<< deg at h1
          rw [hdeg6] at h1; exact h1
        have hmkM_even : mkM w0 % 2 = 0 := by
          have htz : decide (mkM w0 % 2 = 1) = false := by
            rw [← Nat.testBit_zero]; exact hbit0_false
          rw [decide_eq_false_iff_not] at htz
          omega
        let k := mkM w0 / 2
        have hk_lt32 : k < 32 := by omega
        have hk_shl : k <<< 1 = mkM w0 := by
          rw [Nat.shiftLeft_eq]; omega
        have hpop2 : popc (mkM w0) deg = 2 := by rw [hmkM_popc w0 hw0, hall2 w0 hw0]

        have hv15_beq : (v.val == 15) = true := beq_iff_eq.2 hv15
        rw [hv15_beq] at hspv
        simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hspv
        have hok15 := hspv.2 k hk_lt32
        rw [hk_shl] at hok15
        have hpop_bne : (popc (mkM w0) deg != 2) = false := by simp [hpop2]
        rw [hpop_bne] at hok15
        simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, witBadPairs, List.mem_map, Bool.or_eq_true] at hok15
        obtain ⟨p, ⟨W, hWmem, rfl⟩, hp_ok⟩ := hok15
        exact hkill w0 hw0 hspv.1 ⟨W, hWmem, hp_ok⟩
      ·
        have hm01 : m0Bound v.val = 1 := by simp [m0Bound, hv9, hv14, hv15]
        rw [hm01]
        by_contra hgt1

        have hlast_lt : deg - 1 < deg := by omega
        have hdlast_mem : occ.getD (deg - 1) 0 ∈ occ := by
          rw [List.getD_eq_getElem _ _ hlast_lt]; exact List.getElem_mem _
        have hdlast_lt : occ.getD (deg - 1) 0 < 73 := occList_lt73 v.val _ v.isLt hdlast_mem
        obtain ⟨cLast, hcLast_eq⟩ := hd_surj ⟨occ.getD (deg - 1) 0, hdlast_lt⟩
        have hcLast_cls : cLast ∈ clsOf v := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          rw [hcLast_eq]
          exact (occList_mem_iff v.val _ v.isLt hdlast_lt).1 hdlast_mem
        rw [hclsOf_eq v, Finset.mem_biUnion] at hcLast_cls
        obtain ⟨wLast, hwLast, hcLast_occ⟩ := hcLast_cls
        have hex_other : ∃ w0 ∈ F v, w0 ≠ wLast := by
          have hne_em : ((F v).erase wLast).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hwLast]; omega
          obtain ⟨w0, hw0⟩ := hne_em
          exact ⟨w0, Finset.mem_of_mem_erase hw0, (Finset.mem_erase.1 hw0).1⟩
        obtain ⟨w0, hw0, hw0_ne⟩ := hex_other
        have hbitLast_false : (mkM w0).testBit (deg - 1) = false := by
          cases hb : (mkM w0).testBit (deg - 1)
          · rfl
          · exfalso
            obtain ⟨c', hc', heq'⟩ := (hmkM_bit w0 (deg - 1) hlast_lt).1 hb
            have hc'_cls : c' ∈ clsOf v := by
              rw [hclsOf_eq v]; exact Finset.mem_biUnion.2 ⟨w0, hw0, hc'⟩
            have hcLast_cls' : cLast ∈ clsOf v := by
              rw [hclsOf_eq v]; exact Finset.mem_biUnion.2 ⟨wLast, hwLast, hcLast_occ⟩
            have heqc : c' = cLast := hd_inj_cls c' hc'_cls cLast hcLast_cls' (Fin.ext (by rw [hcLast_eq]; exact heq'))
            exact Finset.disjoint_left.1 (hoccCp_disj v w0 wLast hw0 hwLast hw0_ne) (heqc ▸ hc') hcLast_occ
        have hmkM_lt_half : mkM w0 < 1 <<< (deg - 1) := by
          have hdeg_eq : deg = (deg - 1) + 1 := by omega
          have hlt_full : mkM w0 < 2 ^ ((deg - 1) + 1) := by
            have := mkMask_lt (fun i => decide (∃ c ∈ occCp w0, (d c).val = occ.getD i 0)) deg
            rw [Nat.shiftLeft_eq, Nat.one_mul] at this
            rwa [← hdeg_eq]
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          by_contra hge
          have hge' : 2 ^ (deg - 1) ≤ mkM w0 := by omega
          have hdiv : mkM w0 / 2 ^ (deg - 1) = 1 := by
            have hpos : 0 < 2 ^ (deg - 1) := Nat.pow_pos (by decide)
            have hsub_lt : mkM w0 - 2 ^ (deg - 1) < 2 ^ (deg - 1) := by
              rw [Nat.pow_succ] at hlt_full; omega
            rw [← Nat.sub_add_cancel hge', Nat.add_div_right _ hpos, Nat.div_eq_of_lt hsub_lt]
          have htb : (mkM w0).testBit (deg - 1) = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
            decide
          rw [hbitLast_false] at htb; cases htb
        have hpop_lo : 2 ≤ popc (mkM w0) deg := by
          rw [hmkM_popc w0 hw0]; exact hoccCp_ge2 w0
        have hpop_hi : popc (mkM w0) deg ≤ deg - 2 := by
          rw [hmkM_popc w0 hw0]
          have hpair_sub : occCp w0 ∪ occCp wLast ⊆ clsOf v := by
            rw [hclsOf_eq v]
            intro c hc
            rcases Finset.mem_union.1 hc with h1 | h2
            · exact Finset.mem_biUnion.2 ⟨w0, hw0, h1⟩
            · exact Finset.mem_biUnion.2 ⟨wLast, hwLast, h2⟩
          have hcard_u : (occCp w0).card + (occCp wLast).card ≤ deg := by
            rw [← Finset.card_union_of_disjoint (hoccCp_disj v w0 wLast hw0 hwLast hw0_ne)]
            have := Finset.card_le_card hpair_sub
            rw [hclsOf_card v, ht0, Nat.add_zero, hdeg] at this
            exact this
          have hwl2 := hoccCp_ge2 wLast
          omega
        have hv15_beq : (v.val == 15) = false := beq_eq_false_iff_ne.2 hv15
        rw [hv15_beq] at hspv
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hspv
        have hpop0 : popc 0 deg = 0 := popc_zero_of_all_false 0 deg (fun _ _ => Nat.zero_testBit _)
        have htree : checkMasksTree ((1 <<< deg) - 1) (witBadPairs v.val occ (splitWits.getD v.val []))
            2 (deg - 2) (deg - 1) 0 (popc 0 deg) = true := by
          rw [hpop0]; exact hspv.2
        obtain ⟨p, hp_mem, hp_ok⟩ := checkMasksTree_sound _ _ 2 (deg - 2) deg (deg - 1) 0 (by omega)
          (fun _ _ => Nat.zero_testBit _) htree
          (mkM w0) hmkM_lt_half (by simpa using hpop_lo) (by simpa using hpop_hi)
        simp only [Nat.zero_or] at hp_ok
        simp only [witBadPairs, List.mem_map] at hp_mem
        obtain ⟨W, hWmem, rfl⟩ := hp_mem
        exact hkill w0 hw0 hspv.1 ⟨W, hWmem, hp_ok⟩

  have hF_bound : ∀ v : Fin 51,
      (F v).card ≤ m0Bound v.val + (if tOf v = 0 then 0 else gainVar v.val (tOf v)) := by
    intro v
    by_cases ht : tOf v = 0
    · simp only [ht, ↓reduceIte, Nat.add_zero]
      exact hF_t0_bound v ht
    · simp only [ht, ↓reduceIte, gainVar]
      have hdeg_b := hF_deg_bound v
      have hdiv : (F v).card ≤ (degList.getD v.val 0 + tOf v) / 2 := by omega
      have ht12 : tOf v = 1 ∨ tOf v = 2 := by have := htOf_le v; omega
      have hm0 := h_m0Basic
      simp only [chkM0Basic, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm0
      have hm0_le : m0Bound v.val ≤ (degList.getD v.val 0 + tOf v) / 2 := by
        rcases ht12 with h1 | h2
        · rw [h1]; exact (hm0 v.val v.isLt).1.2
        · rw [h2]; exact (hm0 v.val v.isLt).2
      omega

  have hsum_ub : m ≤ 57 + ∑ v : Fin 51, (if tOf v = 0 then 0 else gainVar v.val (tOf v)) := by
    calc m = ∑ v : Fin 51, (F v).card := hsum_F.symm
      _ ≤ ∑ v : Fin 51, (m0Bound v.val + (if tOf v = 0 then 0 else gainVar v.val (tOf v))) :=
          Finset.sum_le_sum fun v _ => hF_bound v
      _ = (∑ v : Fin 51, m0Bound v.val) + ∑ v : Fin 51, (if tOf v = 0 then 0 else gainVar v.val (tOf v)) :=
          Finset.sum_add_distrib
      _ = 57 + ∑ v : Fin 51, (if tOf v = 0 then 0 else gainVar v.val (tOf v)) := by rw [foldl_m0Bound_eq]

  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · have ht_all0 : ∀ v : Fin 51, tOf v = 0 := by
      intro v; have := htOf_le v; omega
    have hsum0 : ∑ v : Fin 51, (if tOf v = 0 then 0 else gainVar v.val (tOf v)) = 0 := by
      simp [ht_all0]
    omega
  ·
    have hex1 : ∃ j1 : Fin 73, mult j1 - 1 = 1 ∧ ∀ j : Fin 73, j ≠ j1 → mult j - 1 = 0 := by
      have hne0 : ∃ j1 : Fin 73, mult j1 - 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ j : Fin 73, (mult j - 1) = 0 := Finset.sum_eq_zero fun j _ => hall j
        omega
      obtain ⟨j1, hj1⟩ := hne0
      have hle1 : mult j1 - 1 ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => mult j - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j1)
        omega
      have heq1 : mult j1 - 1 = 1 := by omega
      have hrest0 : ∑ j ∈ Finset.univ.erase j1, (mult j - 1) = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ (fun j => mult j - 1) (Finset.mem_univ j1)
        omega
      refine ⟨j1, heq1, fun j hne => ?_⟩
      exact (Finset.sum_eq_zero_iff.1 hrest0) j (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩)
    obtain ⟨j1, hj1, hj1_rest⟩ := hex1
    have ht_eq : ∀ v : Fin 51, tOf v = if clHasVar (clData.getD j1.val []) v.val = true then 1 else 0 := by
      intro v
      dsimp only [tOf]
      by_cases hmem : j1 ∈ occClFin v
      · have h1 : clHasVar (clData.getD j1.val []) v.val = true := (Finset.mem_filter.1 hmem).2
        rw [← Finset.add_sum_erase _ _ hmem, hj1,
          Finset.sum_eq_zero fun j hj => hj1_rest j (Finset.mem_erase.1 hj).1]
        simp only [h1, ↓reduceIte, Nat.add_zero]
      · have h0 : clHasVar (clData.getD j1.val []) v.val ≠ true := fun h =>
          hmem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        rw [Finset.sum_eq_zero fun j hj => hj1_rest j (fun heq => hmem (heq ▸ hj))]
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hsum1 : ∑ v : Fin 51, (if tOf v = 0 then 0 else gainVar v.val (tOf v)) =
        sumGainSingleCl (clData.getD j1.val []) := by
      rw [← sumGainSingle_eq j1]
      apply Finset.sum_congr rfl; intro v _
      rw [ht_eq v]
      by_cases hhas : clHasVar (clData.getD j1.val []) v.val = true
      · simp only [hhas, ↓reduceIte, Nat.one_ne_zero]
      · simp only [hhas, Bool.false_eq_true, ↓reduceIte]
    have hlt := sumGainSingle_lt j1
    omega
  ·
    have hex2 : ∃ j1 j2 : Fin 73, ∀ j : Fin 73,
        mult j - 1 = (if j = j1 then 1 else 0) + (if j = j2 then 1 else 0) := by
      have hne0 : ∃ j1 : Fin 73, 1 ≤ mult j1 - 1 := by
        by_contra hall
        push Not at hall
        have : ∑ j : Fin 73, (mult j - 1) = 0 := Finset.sum_eq_zero fun j _ => by have := hall j; omega
        omega
      obtain ⟨j1, hj1⟩ := hne0
      have hle2 : mult j1 - 1 ≤ 2 := by
        have := Finset.single_le_sum (f := fun j => mult j - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j1)
        omega
      by_cases hj1_2 : mult j1 - 1 = 2
      · have hrest0 : ∑ j ∈ Finset.univ.erase j1, (mult j - 1) = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ (fun j => mult j - 1) (Finset.mem_univ j1)
          omega
        refine ⟨j1, j1, fun j => ?_⟩
        by_cases heq : j = j1
        · subst heq; simp [hj1_2]
        · have := (Finset.sum_eq_zero_iff.1 hrest0) j (Finset.mem_erase.2 ⟨heq, Finset.mem_univ j⟩)
          simp [heq, this]
      · have hj1_1 : mult j1 - 1 = 1 := by omega
        have hrest1 : ∑ j ∈ Finset.univ.erase j1, (mult j - 1) = 1 := by
          have hadd := Finset.add_sum_erase Finset.univ (fun j => mult j - 1) (Finset.mem_univ j1)
          omega
        have hex_j2 : ∃ j2 ∈ Finset.univ.erase j1, 1 ≤ mult j2 - 1 := by
          by_contra hall
          push Not at hall
          have : ∑ j ∈ Finset.univ.erase j1, (mult j - 1) = 0 :=
            Finset.sum_eq_zero fun j hj => by have := hall j hj; omega
          omega
        obtain ⟨j2, hj2_mem, hj2_ge1⟩ := hex_j2
        have hj2_ne : j2 ≠ j1 := (Finset.mem_erase.1 hj2_mem).1
        have hj2_le1 : mult j2 - 1 ≤ 1 := by
          have := Finset.single_le_sum (f := fun j => mult j - 1) (fun _ _ => Nat.zero_le _) hj2_mem
          omega
        have hj2_1 : mult j2 - 1 = 1 := by omega
        have hrest0 : ∑ j ∈ (Finset.univ.erase j1).erase j2, (mult j - 1) = 0 := by
          have hadd := Finset.add_sum_erase (Finset.univ.erase j1) (fun j => mult j - 1) hj2_mem
          omega
        refine ⟨j1, j2, fun j => ?_⟩
        by_cases h1 : j = j1
        · subst h1; simp [hj1_1, Ne.symm hj2_ne]
        · by_cases h2 : j = j2
          · subst h2; simp [hj2_1, hj2_ne]
          · have hm : j ∈ (Finset.univ.erase j1).erase j2 :=
              Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ j⟩⟩
            have hz := (Finset.sum_eq_zero_iff.1 hrest0) j hm
            simp [h1, h2, hz]
    obtain ⟨j1, j2, hmult_eq⟩ := hex2
    have ht_eq : ∀ v : Fin 51, tOf v =
        (if clHasVar (clData.getD j1.val []) v.val then 1 else 0) +
        (if clHasVar (clData.getD j2.val []) v.val then 1 else 0) := by
      intro v
      dsimp only [tOf]
      have h1 : ∑ j ∈ occClFin v, (mult j - 1) =
          (∑ j ∈ occClFin v, if j = j1 then 1 else 0) +
          (∑ j ∈ occClFin v, if j = j2 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; exact hmult_eq j
      rw [h1]
      have hterm : ∀ j0 : Fin 73, (∑ j ∈ occClFin v, if j = j0 then 1 else 0) =
          if clHasVar (clData.getD j0.val []) v.val then 1 else 0 := by
        intro j0
        rw [Finset.sum_ite_eq']
        by_cases hm : j0 ∈ occClFin v
        · have hhas : clHasVar (clData.getD j0.val []) v.val = true := (Finset.mem_filter.1 hm).2
          simp only [hm, hhas, ↓reduceIte]
        · have hnot : clHasVar (clData.getD j0.val []) v.val ≠ true := fun h =>
            hm (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          simp only [hm, hnot, Bool.false_eq_true, ↓reduceIte]
      rw [hterm j1, hterm j2]
    have hsum2 : ∑ v : Fin 51, (if tOf v = 0 then 0 else gainVar v.val (tOf v)) =
        sumGainPairCl (clData.getD j1.val []) (clData.getD j2.val []) := by
      rw [← sumGainPair_eq j1 j2]
      apply Finset.sum_congr rfl; intro v _
      rw [ht_eq v]
    have hlt := sumGainPair_lt j1 j2
    omega

end PEqualNP.Outside.L_lib_25879_aux

theorem PEqualNP.Outside.L_lib_25879 : ¬ (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 75
  ) := by
  intro h
  have h0 := h PEqualNP.Outside.L_lib_25879_aux.clData rfl
  obtain ⟨Cp, f, ⟨hsq, hbad, hminl, honto⟩, hlen⟩ := h0
  exact PEqualNP.Outside.L_lib_25879_aux.main_refute ⟨Cp, f, hsq, hbad, hminl, honto, hlen⟩
