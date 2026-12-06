import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_31002

abbrev N_adj : List (List ℕ) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [0, 25], [0, 1]]

def nV : Nat := 26
def sV : Nat := 0
def tV : Nat := 8
def allMask : Nat := 67108863
def isDefMask : Nat := 67108863
def basePacked : Nat := 16351787295388256292965816544849082292864745275930861422561127413211097566212490156624102956718631285052336367525599546764369440978301981902824894603225705106445006707779632316812082425938244009990
def initDom : Nat := 156764248421262855780628004760802599673432415806113539538377615389026022018392051386200442761386547519057604252610266896574409257953559970849678858349174118628622964485010650229049592333354201393255153656

def getDom (dom v : Nat) : Nat := (dom >>> (v * nV)) &&& allMask
def baseRow (u : Nat) : Nat := (basePacked >>> (u * nV)) &&& allMask

def restrictDom (dom v keep : Nat) : Nat :=
  dom ^^^ (((getDom dom v &&& (allMask ^^^ (keep &&& allMask))) <<< (v * nV)))

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

def closedU (dom x u : Nat) : Bool :=
  !x.testBit u || ((baseRow u &&& x) != 0) ||
    (isDefMask.testBit u && (let du := getDom dom u; (du &&& x) == du))

def closed (dom x : Nat) : Bool := allBelow nV (closedU dom x)

def closedExcept (dom v x : Nat) : Bool :=
  allBelow nV (fun u => u == v || closedU dom x u)

inductive PTree
  | win (a b : Nat)
  | abs (v : Nat)
  | shr (v a b : Nat) (k : PTree)
  | spl (v m : Nat) (l r : PTree)

def check (dom : Nat) : PTree → Bool
  | .win a b =>
      a.testBit sV && b.testBit tV && ((a &&& b) == 0) && closed dom a && closed dom b
  | .abs v =>
      (v < nV) && isDefMask.testBit v && (getDom dom v == 0)
  | .shr v a b k =>
      (v < nV) && isDefMask.testBit v && a.testBit sV && b.testBit tV && ((a &&& b) == 0) &&
      if a.testBit v then
        closedExcept dom v a && closed dom b &&
          check (restrictDom dom v (allMask ^^^ (a &&& allMask))) k
      else
        b.testBit v && closed dom a && closedExcept dom v b &&
          check (restrictDom dom v (allMask ^^^ (b &&& allMask))) k
  | .spl v m l r =>
      (v < nV) && isDefMask.testBit v &&
      check (restrictDom dom v (m &&& allMask)) l &&
      check (restrictDom dom v (allMask ^^^ (m &&& allMask))) r

def proofTree : PTree :=
  (.shr 1 3 67108860 (.shr 3 13 67108850 (.shr 5 53 67108810 (.shr 7 213 67108650 (.shr 9 67108011 852 
  (.shr 11 67105451 3412 (.shr 13 67095211 13652 (.shr 15 67054251 54612 (.shr 17 66890411 218452 
  (.shr 19 66235051 873812 (.shr 21 63613611 3495252 (.shr 23 53127851 13981012 (.shr 24 11184811 22369620 
  (.shr 25 11184811 55924052 (.shr 1 22369283 44739496 (.shr 3 22369293 44739570 (.shr 4 22369303 44739496 
  (.shr 5 22369333 44739530 (.shr 6 22369367 44739496 (.shr 6 33554517 27962282 (.shr 7 22369493 44739370 
  (.shr 12 44738731 5972 (.shr 22 44738731 5592916 (.shr 24 44738731 22370132 (.spl 6 32 (.shr 24 127 33554304 
  (.shr 25 127 67108736 (.shr 3 117 67108746 (.shr 5 44739285 22369578 (.shr 7 22369495 44739368 
  (.shr 7 181 55924042 (.shr 9 22368949 44739914 (.shr 11 22366901 44741962 (.shr 13 22358709 44750154 
  (.shr 15 22325941 44782922 (.shr 17 22194869 44913994 (.shr 19 21670581 45438282 (.shr 21 19573429 47535434 
  (.shr 23 11184821 55924042 (.shr 24 44739125 22369738 (.shr 5 36350667 30758196 (.shr 5 42642123 24466740 
  (.shr 5 44214987 22893876 (.shr 5 44608203 22500660 (.shr 5 44706507 22402356 (.shr 5 44731083 22377780 
  (.shr 5 44737227 22371636 (.shr 5 44738765 22370096 (.win 33554485 16777162)))))))))))))))))))))))) 
  (.shr 22 27961949 5592480 (.shr 24 44739165 22369696 (.spl 3 44040514 (.shr 9 22368949 44739914 
  (.shr 11 22366901 44741962 (.shr 13 22358709 44750154 (.shr 15 22325941 44782922 (.shr 17 22194869 44913994 
  (.shr 19 21670581 45438282 (.shr 7 22371509 44737354 (.shr 7 22376629 44731722 (.shr 7 22397109 44709194 
  (.shr 7 22479029 44619082 (.shr 7 22806709 44258634 (.shr 22 44040363 6291284 (.shr 24 42642091 24466772 
  (.shr 24 44040363 23068500 (.spl 3 33554754 (.shr 21 19573429 47535434 (.shr 23 11184821 55924042 
  (.shr 7 24117429 42816842 (.shr 7 29360309 37049674 (.shr 24 33554603 33554260 (.shr 4 44739221 22369642 
  (.shr 5 44739285 22369578 (.shr 3 44739125 22369738 (.shr 25 11184731 55924128 (.shr 6 44739157 22369706 
  (.shr 25 127 67108736 (.shr 1 125 67108738 (.shr 23 11184887 55923976 (.shr 24 33554445 33554418 
  (.shr 1 44739299 22369560 (.win 11184813 55924050)))))))))))))))) (.shr 19 34253557 28661002 
  (.spl 24 8388608 (.shr 19 34253567 30758144 (.shr 21 36350719 30758144 (.shr 3 19573429 47535434 (.win 39845903 26214384)))) 
  (.shr 6 44739157 22369706 (.shr 25 127 67108736 (.shr 1 93 67108770 (.shr 23 11184813 55924050 
  (.shr 25 11184731 55924128 (.shr 19 21670647 45438216 (.shr 19 699053 55924050 (.shr 21 53127853 13981010 
  (.shr 3 30059189 37049674 (.win 2796279 64312584))))))))))))))))))))))))))) (.shr 5 33554485 27962250 
  (.shr 7 33554645 27962154 (.spl 24 11184128 (.shr 6 127 33554304 (.shr 7 33554603 33554260 (.shr 9 33555199 27962624 
  (.shr 22 27961941 39146922 (.shr 23 11184725 55924138 (.shr 25 11184299 55924564 
  (.spl 3 655360 (.shr 9 22368949 44739914 (.shr 11 22366901 44741962 (.shr 13 22358709 44750154 
  (.shr 15 22325941 44782922 (.shr 5 22371381 44737354 (.shr 5 22376501 44731722 (.shr 5 22396981 44709194 
  (.shr 6 22371413 44737322 (.shr 6 22377557 44731178 (.shr 6 22402133 44706602 (.shr 7 22371509 44737354 
  (.shr 7 22376629 44731722 (.shr 7 22397109 44709194 (.shr 9 22377141 44731722 (.shr 9 22397621 44709194 
  (.shr 6 22478933 44619178 (.shr 15 27918933 33619370 (.shr 17 27830869 33772970 (.shr 25 11053739 56055124 
  (.shr 25 11141291 55967572 (.shr 1 22478851 44619176 (.shr 3 22500365 44608498 (.shr 17 22194869 44913994 
  (.shr 25 10660523 56448340 (.shr 1 22806531 44258728 (.win 22544397 44302322)))))))))))))))))))))))))) 
  (.spl 3 32768 (.shr 9 22368949 44739914 (.shr 11 22366901 44741962 (.shr 13 22358709 44750154 (.shr 5 22371381 44737354 
  (.shr 5 22376501 44731722 (.shr 6 22371413 44737322 (.shr 6 22377557 44731178 (.shr 9 22377141 44731722 
  (.shr 13 27951701 33570218 (.shr 23 22380557 11157488 (.shr 25 11152043 55956820 (.shr 25 11173899 55934964 
  (.shr 1 22396931 44709288 (.win 22380557 44711922)))))))))))))) (.spl 7 10485760 (.shr 24 44040363 23068500 
  (.shr 19 34253567 28660992 (.shr 21 30059149 3495280 (.shr 23 53127819 13981044 (.shr 25 10485931 56622932 
  (.shr 25 11184779 55924084 (.spl 24 2097152 (.shr 19 42642091 24466772 (.shr 1 21670403 45438376 
  (.shr 1 21670541 45438322 (.shr 3 21670413 45438338 (.shr 5 21670455 45438344 (.win 21670613 45438250)))))) 
  (.shr 21 36350719 30758144 (.shr 1 19573389 47535474 (.shr 5 19573461 47535402 (.shr 6 53127765 13981098 
  (.shr 23 19573301 13981120 (.shr 23 19573379 13981052 (.shr 25 19573461 47535360 (.win 8388727 58720136))))))))))))))) 
  (.spl 24 8388608 (.shr 21 36350719 30758144 (.shr 23 53127819 13981044 (.shr 25 11184779 55924084 
  (.shr 1 19573389 47535474 (.shr 5 19573461 47535402 (.shr 6 53127765 13981098 (.shr 23 19573301 13981120 
  (.shr 23 19573379 13981052 (.shr 25 19573461 47535360 (.win 8388727 58720136)))))))))) (.shr 6 41943167 23768320 
  (.shr 21 53127765 13981098 (.shr 20 6990421 60118442 (.spl 19 41943210 (.shr 6 24117333 42816938 
  (.shr 24 42642091 24466772 (.shr 18 1747541 65361322 (.shr 19 63613525 3495338 
  (.spl 1 336 (.shr 19 699053 55924050 (.shr 9 66409133 699730 (.shr 11 66407085 701778 (.shr 3 22372365 44732402 
  (.shr 11 27959981 33557842 (.shr 13 66398893 709970 (.shr 6 22397013 44709290 (.shr 13 27953805 33568114 
  (.shr 15 27929173 33609130 (.shr 15 66366125 742738 (.shr 6 22478933 44619178 (.shr 17 27830869 33772970 (.win 32680621 34428242))))))))))))) 
  (.spl 19 10 (.shr 23 698987 16078208 (.spl 15 11020971 (.shr 24 11053739 22500692 
  (.spl 17 10485930 (.shr 6 56361045 10704298 (.shr 17 27437653 34428330 (.shr 24 10660523 22893908 
  (.shr 6 44695679 22392064 (.shr 15 27830869 33772970 (.shr 16 436821 66672042 (.shr 14 109141 66999722 
  (.spl 13 44695722 (.shr 6 22397013 44709290 (.shr 13 27929173 33609130 (.shr 12 27221 67081642 
  (.shr 13 50342485 13981098 (.shr 24 11152043 22402388 (.shr 1 44728323 22375680 (.shr 9 44729087 22375680 
  (.spl 11 22364833 (.shr 1 22366901 44741954 (.shr 13 22366883 13660 (.shr 19 10915 1037660 (.shr 25 22366901 44741952 
  (.shr 25 698967 66409896 (.shr 9 22369023 44739840 (.win 8959 67099904))))))) (.shr 3 22377141 44731722 
  (.shr 5 22377173 44731690 (.shr 6 22377045 44731818 (.shr 9 22371413 44737322 (.shr 25 22369023 44739840 
  (.shr 19 698967 66409896 (.shr 1 21670541 45438322 (.shr 13 10915 1037660 (.shr 9 6229 67101610 
  (.shr 11 67095671 13192 (.shr 1 67105411 3432 (.win 22369021 44739842)))))))))))))))))))) (.shr 1 22358669 44750194 
  (.shr 5 22358741 44750122 (.shr 6 67054165 54698 (.shr 25 11182207 55926016 (.shr 11 22380629 44699562 
  (.shr 15 22358581 54720 (.shr 15 22358659 54652 (.shr 19 32855 1015720 (.shr 25 698967 66409896 
  (.shr 11 22366901 44741952 (.shr 25 22358741 44750080 (.win 35583 67073280)))))))))))))))))))) 
  (.shr 5 55749333 11359530 (.shr 6 66234965 873898 (.shr 17 22893653 44215082 (.shr 25 22194901 44913920 
  (.shr 25 524395 66584448 (.shr 19 698967 66409896 (.shr 1 21670541 45438322 (.shr 1 66235011 873832 (.win 22194941 44913922))))))))))) 
  (.shr 6 66366037 742826 (.shr 24 44695679 22392064 (.shr 15 33598207 28005632 (.shr 25 22325973 44782848 
  (.shr 25 655467 66453376 (.shr 19 698967 66409896 (.shr 1 21670541 45438322 (.shr 1 66366083 742760 (.win 22326013 44782850))))))))))) 
  (.shr 1 698549 66410306 (.shr 25 698531 66410332 (.spl 15 11020971 (.shr 22 11053739 5723476 (.shr 24 11053739 22500692 
  (.spl 24 43008 (.shr 6 44695679 22392064 (.shr 16 436821 66672042 (.shr 14 109141 66999722 (.shr 17 66234965 873898 
  (.shr 15 27830869 33772970 (.shr 15 66103903 873888 (.spl 6 32768 (.shr 13 22397013 44709290 (.shr 5 22358741 44750122 
  (.shr 15 22358581 54720 (.win 22358669 54640)))) (.shr 12 27221 67081642 (.shr 13 67054165 54698 
  (.shr 24 11152043 22402388 (.shr 7 44728575 22375680 (.shr 9 44729087 22375680 (.shr 13 66071135 873888 
  (.spl 25 160 (.spl 3 8192 (.shr 9 22368949 44739914 (.shr 11 22366901 44741962 (.shr 5 22371381 44737354 
  (.shr 6 22371413 44737322 (.win 22377045 44731818))))) (.spl 11 44728362 (.shr 6 22377045 44731818 
  (.shr 9 6229 67101610 (.shr 11 2141 63392 (.shr 3 22368949 44739914 (.shr 13 67095671 13192 (.win 22368909 11616)))))) 
  (.shr 1 22366861 44742002 (.shr 5 22366933 44741930 (.shr 13 22366861 13680 (.shr 15 22358669 54640 
  (.shr 19 66366083 742760 (.shr 21 30059149 3495280 (.shr 23 53127819 13981044 (.shr 25 11184779 55924084 
  (.shr 5 10453 67098410 (.shr 9 6197 67101632 (.win 22368981 44739882))))))))))))) (.shr 9 22369023 44739840 
  (.shr 25 8959 67099904 (.shr 6 6229 67101610 (.shr 11 22366901 44741952 (.win 22377045 44731818))))))))))))))))))) 
  (.shr 17 10660523 22893908 (.shr 6 66234965 873898 (.shr 15 44083967 22893824 (.shr 17 6858837 58939306 
  (.shr 1 22194829 44914034 (.shr 19 66235011 873832 (.shr 5 66234943 873856 (.win 22194901 44913962))))))))))) 
  (.shr 6 66366037 742826 (.shr 24 44695679 22392064 (.shr 15 33598207 28005632 (.shr 1 22325901 44782962 
  (.shr 19 66366083 742760 (.shr 5 66366015 742784 (.win 22325973 44782890)))))))))))))))) (.shr 1 21670541 45438322 
  (.shr 5 21670613 45438250 (.shr 6 63613525 3495338 (.shr 1 21670453 45438402 (.shr 25 21670403 45438376 
  (.shr 3 21670453 45438410 (.shr 21 30059021 3495408 (.win 2097279 65011584)))))))))))))))))))))) 
  (.shr 5 44739285 22369578 (.shr 3 44739125 22369738 (.shr 6 44739157 22369706 (.shr 1 93 67108770 
  (.shr 7 173 55924050 (.shr 9 685 55924050 (.shr 11 2733 55924050 (.shr 13 10925 55924050 (.shr 15 43693 55924050 
  (.shr 17 174765 55924050 (.shr 21 2796205 55924050 (.shr 23 53127819 13981044 (.shr 25 11184779 55924084 
  (.shr 25 127 67108736 (.shr 23 11184813 55924050 (.shr 3 11184339 55924492 (.shr 9 22368949 44739914 
  (.shr 3 22371341 44737362 (.shr 11 22366901 44741962 (.shr 3 22372365 44732402 (.shr 13 22358709 44750154 
  (.shr 3 22380557 44711922 (.shr 15 22325941 44782922 (.shr 3 22500365 44608498 (.shr 17 22544397 44302322 (.win 22194869 44913994)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def checkAll : Bool :=
  decide (sV < nV) && decide (tV < nV) && decide (allMask = 2 ^ nV - 1) &&
  allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) &&
  allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) &&
  allBelow nV (fun v => !isDefMask.testBit v ||
    allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) &&
  check initDom proofTree

theorem hCheckAll : checkAll = true := by decide +kernel

theorem allBelow_true : ∀ {k : Nat} {f : Nat → Bool}, allBelow k f = true → ∀ u < k, f u = true
  | 0, _, _, u, hu => absurd hu (Nat.not_lt_zero u)
  | _ + 1, _, h, u, hu =>
    let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    match Nat.lt_succ_iff_lt_or_eq.mp hu with
    | Or.inl hlt => allBelow_true h2 u hlt
    | Or.inr heq => heq ▸ h1

theorem hCheckParts :
    sV < nV ∧ tV < nV ∧ allMask = 2 ^ nV - 1 ∧
    allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v ||
      allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) = true ∧
    check initDom proofTree = true := by
  have h := hCheckAll
  unfold checkAll at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, h4, h5, h6, h7⟩

theorem testBit_allMask (w : Nat) : allMask.testBit w = decide (w < nV) := by
  rw [hCheckParts.2.2.1, Nat.testBit_two_pow_sub_one]

theorem testBit_getDom (dom v w : Nat) (hw : w < nV) :
    (getDom dom v).testBit w = dom.testBit (v * nV + w) := by
  rw [getDom, Nat.testBit_and, Nat.testBit_shiftRight, testBit_allMask, decide_eq_true hw, Bool.and_true]

theorem testBit_getDom_ge (dom v w : Nat) (hw : nV ≤ w) :
    (getDom dom v).testBit w = false := by
  rw [getDom, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_baseRow_ge (u w : Nat) (hw : nV ≤ w) :
    (baseRow u).testBit w = false := by
  rw [baseRow, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_restrictDom (dom v keep u w : Nat) (hw : w < nV) :
    (restrictDom dom v keep).testBit (u * nV + w) =
      if u = v then (dom.testBit (u * nV + w) && keep.testBit w) else dom.testBit (u * nV + w) := by
  unfold restrictDom
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h)]
    subst huv
    rw [decide_eq_true (Nat.le_add_right _ _), Bool.true_and, Nat.add_sub_cancel_left,
      Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and,
      testBit_getDom dom u w hw, testBit_allMask w, decide_eq_true hw, Bool.and_true]
    cases dom.testBit (u * nV + w) <;> cases keep.testBit w <;> rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]
    have hzero : (decide (u * nV + w ≥ v * nV) &&
        (getDom dom v &&& (allMask ^^^ (keep &&& allMask))).testBit (u * nV + w - v * nV)) = false := by
      rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
      · have h1 : ¬ (u * nV + w ≥ v * nV) := by
          have h2 : (u + 1) * nV ≤ v * nV := Nat.mul_le_mul_right nV hlt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw _) h2)
        rw [decide_eq_false h1, Bool.false_and]
      · have h1 : nV ≤ u * nV + w - v * nV := by
          have h2 : (v + 1) * nV ≤ u * nV := Nat.mul_le_mul_right nV hgt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.le_sub_of_add_le (Nat.le_trans (by rw [Nat.add_comm]; exact h2) (Nat.le_add_right _ _))
        rw [Nat.testBit_and, testBit_getDom_ge dom v _ h1, Bool.false_and, Bool.and_false]
    rw [hzero, Bool.xor_false]

theorem exists_bit_base (u x : Nat) (hne : (baseRow u &&& x) ≠ 0) :
    ∃ w < nV, (baseRow u).testBit w = true ∧ x.testBit w = true := by
  by_contra h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_cases hw : w < nV
  · cases hb : (baseRow u).testBit w
    · rfl
    · cases hx : x.testBit w
      · rfl
      · exact False.elim (h ⟨w, hw, hb, hx⟩)
  · rw [testBit_baseRow_ge u w (Nat.not_lt.mp hw)]; rfl

theorem walk_of_step {M : List (List ℕ)} {x : Nat}
    (hStep : ∀ u < nV, x.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true)
    (u0 : Nat) (hu0 : u0 < nV) (hx0 : x.testBit u0 = true) :
    ∃ p : Nat → Nat, p 0 = u0 ∧ ∀ i, p i < nV ∧ x.testBit (p i) = true ∧ p (i + 1) ∈ M.getD (p i) [] := by
  let f : {u : Nat // u < nV ∧ x.testBit u = true} → {u : Nat // u < nV ∧ x.testBit u = true} :=
    fun ⟨u, hu, hxu⟩ =>
      let h := hStep u hu hxu
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
  let g : Nat → {u : Nat // u < nV ∧ x.testBit u = true} :=
    Nat.rec ⟨u0, hu0, hx0⟩ (fun _ cur => f cur)
  refine ⟨fun i => (g i).1, rfl, fun i => ⟨(g i).2.1, (g i).2.2, ?_⟩⟩
  exact (Classical.choose_spec (hStep (g i).1 (g i).2.1 (g i).2.2)).2.1

theorem win_of_steps {M : List (List ℕ)} {a b : Nat}
    (has : a.testBit sV = true) (hbt : b.testBit tV = true) (hdisj : (a &&& b) = 0)
    (hA : ∀ u < nV, a.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ a.testBit w = true)
    (hB : ∀ u < nV, b.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ b.testBit w = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨p, hp0, hp⟩ := walk_of_step hA sV hCheckParts.1 has
  obtain ⟨q, hq0, hq⟩ := walk_of_step hB tV hCheckParts.2.1 hbt
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2.2, (hq i).2.2⟩, fun i j heq => ?_⟩
  have h1 : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (hp i).2.1, heq, (hq j).2.1]; rfl
  rw [hdisj, Nat.zero_testBit] at h1
  exact Bool.false_ne_true h1

theorem step_of_closedU {M : List (List ℕ)} {extra : Nat → Nat} {dom x u : Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hu : u < nV) (hxu : x.testBit u = true) (hc : closedU dom x u = true) :
    ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true := by
  unfold closedU at hc
  rw [hxu] at hc
  rcases Bool.or_eq_true_iff.mp hc with h1 | h2
  · rw [Bool.not_true, Bool.false_or] at h1
    obtain ⟨w, hw, hbw, hxw⟩ := exists_bit_base u x (bne_iff_ne.mp h1)
    exact ⟨w, hw, hBase u hu w hw hbw, hxw⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨hdef, hsub⟩
    obtain ⟨hexlt, hexM⟩ := hExM u hu hdef
    have hbit : (getDom dom u).testBit (extra u) = true := by
      rw [testBit_getDom dom u (extra u) hexlt]
      exact hDom u hu hdef
    have hbit2 : (getDom dom u &&& x).testBit (extra u) = true := by
      rw [beq_iff_eq.mp hsub]; exact hbit
    rw [Nat.testBit_and, hbit, Bool.true_and] at hbit2
    exact ⟨extra u, hexlt, hexM, hbit2⟩

theorem dom_restrict_sub {extra : Nat → Nat} {dom v mask : Nat}
    (hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV)
    (hDom : ∀ u < nV, isDefMask.testBit u = true → dom.testBit (u * nV + extra u) = true)
    (hkv : mask.testBit (extra v) = true) :
    ∀ u < nV, isDefMask.testBit u = true → (restrictDom dom v mask).testBit (u * nV + extra u) = true := by
  intro u hu hdu
  rw [testBit_restrictDom dom v mask u (extra u) (hExLt u hu hdu)]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h), hDom u hu hdu, huv, hkv]; rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]; exact hDom u hu hdu

theorem sound {M : List (List ℕ)} {extra : Nat → Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (dom : Nat) (tr : PTree)
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hc : check dom tr = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV :=
    fun u hu hd => (hExM u hu hd).1
  induction tr generalizing dom with
  | win a b =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcb⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hca⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨has, hbt⟩
    exact win_of_steps has hbt (beq_iff_eq.mp hdisj)
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu))
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
  | abs v =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hzero⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have h1 : (getDom dom v).testBit (extra v) = true := by
      rw [testBit_getDom dom v (extra v) (hExLt v hv' hdef)]; exact hDom v hv' hdef
    rw [beq_iff_eq.mp hzero, Nat.zero_testBit] at h1
    exact absurd h1 Bool.false_ne_true
  | shr v a b k ih =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbranch⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbt⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, has⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hdisj' := beq_iff_eq.mp hdisj
    obtain ⟨hexlt, hexM⟩ := hExM v hv' hdef
    cases hav : a.testBit v
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hceb⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨_, hca⟩
      cases hbx : b.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (b &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hbx]; rfl)
      · refine win_of_steps has hbt hdisj'
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu)) ?_
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hbx⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hceb u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hcea, hcb⟩
      cases hax : a.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (a &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hax]; rfl)
      · refine win_of_steps has hbt hdisj' ?_
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hax⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hcea u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
  | spl v m l r ihl ihr =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcr⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcl⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hexlt := hExLt v hv' hdef
    cases hmx : m.testBit (extra v)
    · apply ihr (restrictDom dom v (allMask ^^^ (m &&& allMask))) _ hcr
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)
    · apply ihl (restrictDom dom v (m &&& allMask)) _ hcl
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)

theorem main (M : List (List ℕ)) (_hLen : M.length = nV)
    (hM : ∀ v : ℕ, v < nV →
      (∀ w ∈ N_adj.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < nV ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hBaseM : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [] := by
    intro u hu w hw hbw
    have h1 := allBelow_true (allBelow_true hCheckParts.2.2.2.1 u hu) w hw
    rw [hbw, Bool.not_true, Bool.false_or] at h1
    exact (hM u hu).1 w (List.mem_of_elem_eq_true h1)
  have hEx : ∀ v < nV, isDefMask.testBit v = true →
      ∃ w, w < nV ∧ w ∈ M.getD v [] ∧ initDom.testBit (v * nV + w) = true := by
    intro v hv hdef
    have hlen : (N_adj.getD v []).length < 3 := by
      have h1 := allBelow_true hCheckParts.2.2.2.2.1 v hv
      rw [hdef, Bool.not_true, Bool.false_or] at h1
      exact of_decide_eq_true h1
    have hcard : (N_adj.getD v []).toFinset.card < 3 :=
      Nat.lt_of_le_of_lt (List.toFinset_card_le _) hlen
    have hnot : ¬ ((M.getD v []).toFinset ⊆ (N_adj.getD v []).toFinset) := by
      intro hsub
      exact Nat.not_lt.mpr (Nat.le_trans (hM v hv).2.2 (Finset.card_le_card hsub)) hcard
    have hexw : ∃ w, w ∈ (M.getD v []).toFinset ∧ w ∉ (N_adj.getD v []).toFinset := by
      by_contra hall
      apply hnot
      intro w hw
      by_contra hnw
      exact hall ⟨w, hw, hnw⟩
    obtain ⟨w, hwM, hwN⟩ := hexw
    rw [List.mem_toFinset] at hwM hwN
    obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
    have hi := allBelow_true hCheckParts.2.2.2.2.2.1 v hv
    rw [hdef, Bool.not_true, Bool.false_or] at hi
    have hi2 := allBelow_true hi w hwlt
    have hne_b : (w == v) = false := beq_false_of_ne hwne
    have hel_b : (N_adj.getD v []).elem w = false := by
      cases hel : (N_adj.getD v []).elem w
      · rfl
      · exact absurd (List.mem_of_elem_eq_true hel) hwN
    rw [hne_b, hel_b, Bool.false_or, Bool.false_or, testBit_getDom initDom v w hwlt] at hi2
    exact ⟨w, hwlt, hwM, hi2⟩
  let extra : Nat → Nat := fun v =>
    if h : v < nV ∧ isDefMask.testBit v = true then Classical.choose (hEx v h.1 h.2) else 0
  have hExSpec : ∀ v < nV, isDefMask.testBit v = true →
      extra v < nV ∧ extra v ∈ M.getD v [] ∧ initDom.testBit (v * nV + extra v) = true := by
    intro v hv hdef
    have hsp := Classical.choose_spec (hEx v hv hdef)
    have heq : extra v = Classical.choose (hEx v hv hdef) := by
      dsimp only [extra]; split
      · rfl
      · exact absurd (And.intro hv hdef) ‹_›
    rw [heq]; exact hsp
  exact sound hBaseM (fun v hv hd => ⟨(hExSpec v hv hd).1, (hExSpec v hv hd).2.1⟩)
    initDom proofTree (fun v hv hd => (hExSpec v hv hd).2.2) hCheckParts.2.2.2.2.2.2

end PEqualNP.Outside.L_lib_31002

theorem PEqualNP.Outside.L_lib_31002 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [0, 25], [0, 1]]
    ∀ M : List (List ℕ), M.length = 26 →
      (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro _ M hLen hM
  exact PEqualNP.Outside.L_lib_31002.main M hLen hM
