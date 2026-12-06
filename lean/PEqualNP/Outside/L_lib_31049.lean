import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_31049

abbrev N_adj : List (List ℕ) :=
  [[1, 3], [2, 5], [0, 23], [1, 4], [1, 2], [2, 6], [0, 7], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 1]]

def nV : Nat := 30
def sV : Nat := 27
def tV : Nat := 28
def allMask : Nat := 1073741823
def isDefMask : Nat := 1073741823
def basePacked : Nat := 27552706898478519383920958574580585348524485125633608315670425584590269299550246014839228885091212192620916749657252132528248540161396673706495712065336614105358363996870122106328320084137206716924638667186667794870746692906929728149190456843993580289554120704010
def initDom : Nat := 4226356219564564579853574632507663432194180553787043765048268870108570136965748577005753528561032543798401824516095569061717565654957337668792014145932750067662975228909691730115181223527064660995998235530409466503293586509045594471041743321425415639609076331984996794356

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
  (.shr 0 780140513 293601286 (.shr 3 780140521 293601286 (.shr 4 780140537 293601286 (.shr 22 134217757 939524066 
  (.shr 27 268435356 268435555 (.shr 29 134217735 805306368 (.spl 29 8388484 (.shr 2 134217827 813694876 
  (.shr 27 805306268 268435555 (.shr 22 209715170 864026649 (.shr 0 796917765 276824058 (.shr 2 209715182 864026641 
  (.shr 3 687865833 385875974 (.shr 0 159383782 847249153 (.shr 22 134217749 939524074 (.shr 3 184549389 880803826 (.win 159383782 847249161)))))))))) 
  (.spl 27 98 (.shr 22 209715170 864026649 (.shr 0 796917765 276824058 (.shr 0 159383782 847249153 
  (.shr 3 159383782 847249161 (.shr 22 134217749 939524074 (.shr 3 184549389 880803826 (.win 142606345 276824050))))))) 
  (.shr 4 805306360 268435463 (.shr 29 805306268 268435555 (.shr 22 134217735 813694968 (.win 679477216 394264607))))))))))))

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

end PEqualNP.Outside.L_lib_31049

theorem PEqualNP.Outside.L_lib_31049 :
    let N : List (List ℕ) := [[1, 3], [2, 5], [0, 23], [1, 4], [1, 2], [2, 6], [0, 7], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 1]]
    ∀ M : List (List ℕ), M.length = 30 →
      (∀ v : ℕ, v < 30 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 30 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 27 ∧ q 0 = 28 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro _ M hLen hM
  exact PEqualNP.Outside.L_lib_31049.main M hLen hM
