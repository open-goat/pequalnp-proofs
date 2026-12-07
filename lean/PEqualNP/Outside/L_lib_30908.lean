import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30908_aux

def base : List (List ℕ) := [[1, 2], [2, 13], [3, 14], [4, 5, 19], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 15], [11, 16], [12, 18], [0, 1], [2, 3], [3, 4, 19], [10, 11], [11, 17], [11, 12], [0, 12], [5, 6]]
def n : ℕ := 20
def s : ℕ := 0
def t : ℕ := 9

theorem completionFalse {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

abbrev Cnf := List (List ℕ)

def litval (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)

def negLit (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem negates (a : ℕ → Bool) (l : ℕ) : litval a (negLit l) = !(litval a l) := by
  unfold negLit litval
  have hp := Nat.mod_lt l (by decide : 0 < 2)
  by_cases h : l % 2 = 0
  · have hd : (l+1)/2 = l/2 := by omega
    have hm : (l+1)%2 = 1 := by omega
    rw [ite_eq_left h, hd, hm, h]
    cases a (l/2) <;> rfl
  · have hd : (l-1)/2 = l/2 := by omega
    have hm : (l-1)%2 = 0 := by omega
    have hm' : l%2 = 1 := by omega
    rw [ite_eq_right h, hd, hm, hm']
    cases a (l/2) <;> rfl

def Sat (a : ℕ → Bool) (C : List ℕ) : Prop := ∃ p∈C, litval a p = true

def falseKnown (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ p : ℕ, m.testBit p = true → litval a p = false

def mark (m p : ℕ) : ℕ := m ||| (1 <<< p)

theorem mark_spec (m p q : ℕ) : (mark m p).testBit q = true ↔ m.testBit q = true ∨ q = p := by
  have hs : (1 : ℕ) <<< p = 2 ^ p := by simp [Nat.shiftLeft_eq]
  simp only [mark, hs, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact Or.inl h
  · exact Or.inr h.symm

theorem mark_known {a : ℕ → Bool} {m p : ℕ} (hm : falseKnown a m)
    (hp : litval a p = false) : falseKnown a (mark m p) := by
  intro q hq
  rcases (mark_spec m p q).mp hq with hh | rfl
  · exact hm q hh
  · exact hp

theorem start_false {a : ℕ → Bool} (C : List ℕ) (h : ¬ Sat a C) :
    falseKnown a (C.foldl mark 0) := by
  have start : falseKnown a 0 := by simp [falseKnown]
  suffices H : ∀ (L : List ℕ) (m : ℕ), falseKnown a m →
      (∀ p∈L, litval a p = false) → falseKnown a (L.foldl mark m) by
    apply H C 0 start
    intro p hp
    exact completionFalse (fun htrue => h ⟨p,hp,htrue⟩)
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    intro m hm hL
    apply ih (mark m p) (mark_known hm (hL p (by simp)))
    exact fun u hu => hL u (List.mem_cons_of_mem _ hu)

abbrev Tape := ℕ → List ℕ

def clause (F : Tape) (i : ℕ) : List ℕ := F i

def steps (F : Tape) (cut : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | [(i,_)], m => decide (i < cut) && (clause F i).all (m.testBit)
  | (i,p) :: t, m =>
    decide (i < cut) && (clause F i).all (fun l => (l == p) || m.testBit l) &&
      steps F cut t (mark m (negLit p))

theorem steps_sound (F : Tape) (cut : ℕ) (a : ℕ → Bool)
    (hF : ∀ i < cut, Sat a (clause F i)) (hints : List (ℕ × ℕ)) (m : ℕ)
    (hm : falseKnown a m) (h : steps F cut hints m = true) : False := by
  induction hints generalizing m with
  | nil => simp [steps] at h
  | cons e rest ih =>
    rcases e with ⟨i,p⟩
    cases rest with
    | nil =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1
      have hf := hm _ (List.all_eq_true.mp h.2 l hl)
      exact Bool.false_ne_true (hf.symm.trans ht)
    | cons e t =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1.1
      have ch := List.all_eq_true.mp h.1.2 l hl
      simp only [Bool.or_eq_true, beq_iff_eq] at ch
      rcases ch with rfl | hf
      · have hn : litval a (negLit l) = false := by rw [negates, ht]; rfl
        exact ih _ (mark_known hm hn) h.2
      · exact Bool.false_ne_true ((hm _ hf).symm.trans ht)

theorem rup (F : Tape) (a : ℕ → Bool) (cut : ℕ) (hints : List (ℕ × ℕ))
    (hF : ∀ i < cut, Sat a (clause F i)) (h : steps F cut hints ((clause F cut).foldl mark 0) = true) :
    Sat a (clause F cut) := by
  classical
  by_contra hn
  exact steps_sound F cut a hF hints _ (start_false _ hn) h

abbrev Extends (M : List (List ℕ)) :=
  ∀ v : ℕ, v < n → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

abbrev Win (M : List (List ℕ)) :=
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def options (v : ℕ) : List ℕ :=
  (List.range n).filter (fun w => decide (w ≠ v ∧ w ∉ base.getD v []))

def deficient (v : ℕ) : Bool := decide (v < n ∧ (base.getD v []).toFinset.card < 3)

def assignment (pick : ℕ → ℕ) (x : ℕ) : Bool := pick (x / n) == x % n

def arcLit (v w : ℕ) : ℕ := 2 * (n * v + w)

theorem evalPos (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w) = (pick v == w) := by
  have a : (n * v + w) / n = v := by unfold n at *; omega
  have b : (n * v + w) % n = w := by unfold n at *; omega
  unfold litval arcLit assignment
  have c : 2 * (n * v + w) / 2 = n * v + w := by omega
  have d : 2 * (n * v + w) % 2 = 0 := by omega
  simp [a, b, c, d]

theorem evalNeg (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w + 1) = !(pick v == w) := by
  have e : negLit (arcLit v w) = arcLit v w + 1 := by
    have h : arcLit v w % 2 = 0 := by unfold arcLit; omega
    simp [negLit, h]
  rw [← e, negates, evalPos pick hw]

theorem optionBound {v w : ℕ} (hw : w ∈ options v) : w < n :=
  List.mem_range.mp (List.mem_filter.mp hw).1

theorem existsExtra (M : List (List ℕ)) (hM : Extends M) {v : ℕ}
    (h : deficient v = true) : ∃ w ∈ options v, w ∈ M.getD v [] := by
  classical
  obtain ⟨hv, low⟩ : v < n ∧ (base.getD v []).toFinset.card < 3 := of_decide_eq_true h
  have legal := hM v hv
  by_contra missing
  have inc : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra noBase
    obtain ⟨lt, neq⟩ := legal.2.1 w hw
    have allowed : w ∈ options v := List.mem_filter.mpr
      ⟨List.mem_range.mpr lt, decide_eq_true ⟨neq, noBase⟩⟩
    exact missing ⟨w, allowed, hw⟩
  have big := legal.2.2
  have le := Finset.card_le_card inc
  omega

def SoundPick (M : List (List ℕ)) (pick : ℕ → ℕ) : Prop :=
  ∀ v, deficient v = true → pick v ∈ options v ∧ pick v ∈ M.getD v []

theorem chooseExtra (M : List (List ℕ)) (hM : Extends M) :
    ∃ pick : ℕ → ℕ, SoundPick M pick := by
  classical
  have all (v : ℕ) : ∃ w, deficient v = true → w ∈ options v ∧ w ∈ M.getD v [] := by
    by_cases h : deficient v = true
    · obtain ⟨w, hw, hm⟩ := existsExtra M hM h
      exact ⟨w, fun _ => ⟨hw,hm⟩⟩
    · exact ⟨0, fun e => (h e).elim⟩
  exact ⟨fun v => Classical.choose (all v), fun v => Classical.choose_spec (all v)⟩

theorem chain (M : List (List ℕ)) (P : List ℕ) (a : ℕ) (ha : a ∈ P)
    (next : ∀ v ∈ P, ∃ w ∈ P, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ P) ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) := by
  let f (x : {v : ℕ // v ∈ P}) : {v : ℕ // v ∈ P} :=
    ⟨Classical.choose (next x.val x.prop), (Classical.choose_spec (next x.val x.prop)).1⟩
  let p : ℕ → {v : ℕ // v ∈ P} := fun i => Nat.rec ⟨a,ha⟩ (fun _ x => f x) i
  refine ⟨fun i => (p i).val, rfl, fun i => (p i).prop, ?_⟩
  intro i
  exact (Classical.choose_spec (next (p i).val (p i).prop)).2

def baseHits (c v : ℕ) : Bool :=
  (base.getD v []).any (fun w => c.testBit w == c.testBit v)

def colorOK (c : ℕ) : Bool :=
  (c.testBit s && !c.testBit t) &&
    (List.range n).all (fun v => baseHits c v || deficient v)

def blocker (c : ℕ) : List ℕ :=
  (List.range n).flatMap (fun v => if baseHits c v then [] else
    ((options v).filter (fun w => c.testBit w != c.testBit v)).map (arcLit v))

theorem covering (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ) (selected : SoundPick M pick)
    {c : ℕ} (ok : colorOK c = true) (outside : ¬ Sat (assignment pick) (blocker c)) : Win M := by
  classical
  obtain ⟨starts, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hS, hT⟩ := Bool.and_eq_true_iff.mp starts
  have step (v : ℕ) (hv : v < n) :
      ∃ w, w < n ∧ c.testBit w = c.testBit v ∧ w ∈ M.getD v [] := by
    by_cases baseYes : baseHits c v = true
    · obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp baseYes
      have edge := (hM v hv).1 w hw
      exact ⟨w, ((hM v hv).2.1 w edge).1, beq_iff_eq.mp hc, edge⟩
    · have hb : baseHits c v = false := completionFalse baseYes
      have axes := List.all_eq_true.mp all v (List.mem_range.mpr hv)
      have hd : deficient v = true := by simpa only [hb, Bool.false_or] using axes
      obtain ⟨possible, edge⟩ := selected v hd
      have lt := optionBound possible
      refine ⟨pick v, lt, ?_, edge⟩
      by_contra different
      apply outside
      refine ⟨arcLit v (pick v), ?_, ?_⟩
      · unfold blocker
        apply List.mem_flatMap.mpr
        refine ⟨v, List.mem_range.mpr hv, ?_⟩
        simp only [hb, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨pick v,
          List.mem_filter.mpr ⟨possible, bne_iff_ne.mpr different⟩, rfl⟩
      · rw [evalPos pick lt]
        exact beq_iff_eq.mpr rfl
  let P := (List.range n).filter c.testBit
  let Q := (List.range n).filter (fun v => !c.testBit v)
  have sMem : s ∈ P := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hS⟩
  have tMem : t ∈ Q := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hT⟩
  obtain ⟨p, hP, pin, pe⟩ := chain M P s sMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, eq.trans color⟩, e⟩)
  obtain ⟨q, hQ, qin, qe⟩ := chain M Q t tMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, by rw [eq]; exact color⟩, e⟩)
  refine ⟨p,q,hP,hQ,fun i => ⟨pe i, qe i⟩, ?_⟩
  intro i j eq
  have h1 : c.testBit (p i) = true := (List.mem_filter.mp (pin i)).2
  have h2 : (!c.testBit (q j)) = true := (List.mem_filter.mp (qin j)).2
  rw [← eq, h1] at h2
  contradiction

abbrev Key := ℕ × ℕ × ℕ × ℕ

def keyEntry : Key → List ℕ
  | (0,v,_,_) => (options v).map (arcLit v)
  | (1,v,a,b) => [arcLit v a+1, arcLit v b+1]
  | (2,c,_,_) => blocker c
  | _ => []

def keyOK : Key → Bool
  | (0,v,_,_) => deficient v
  | (1,_,a,b) => decide (a < n ∧ b < n ∧ a ≠ b)
  | (2,c,_,_) => colorOK c
  | _ => false

theorem inputSound (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ)
    (selected : SoundPick M pick) (noWin : ¬ Win M) (k : Key)
    (ok : keyOK k = true) : Sat (assignment pick) (keyEntry k) := by
  classical
  rcases k with ⟨tag,v,a,b⟩
  cases tag with
  | zero =>
    obtain ⟨p, _⟩ := selected v ok
    refine ⟨arcLit v (pick v), List.mem_map.mpr ⟨pick v,p,rfl⟩, ?_⟩
    rw [evalPos pick (optionBound p)]
    exact beq_iff_eq.mpr rfl
  | succ tag =>
    cases tag with
    | zero =>
      obtain ⟨ha,hb,diff⟩ : a < n ∧ b < n ∧ a ≠ b := of_decide_eq_true ok
      by_cases h : pick v = a
      · refine ⟨arcLit v b+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick hb, beq_eq_false_iff_ne.mpr (fun e => diff (h.symm.trans e))]
        rfl
      · refine ⟨arcLit v a+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick ha, beq_eq_false_iff_ne.mpr h]
        rfl
    | succ tag =>
      cases tag with
      | zero =>
        change Sat (assignment pick) (blocker v)
        by_contra hn
        exact noWin (covering M hM pick selected ok hn)
      | succ tag => simp [keyOK] at ok

def seedCheck (k : Key) (C : List ℕ) : Bool := keyOK k && decide (keyEntry k = C)

def replayCheck (F : Tape) (H : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  steps F j (H j) ((F j).foldl mark 0)

theorem replayChecked (M : List (List ℕ)) (hM : Extends M)
    (F : Tape) (K : ℕ → Key) (H : ℕ → List (ℕ × ℕ)) (initial root : ℕ)
    (inputs : ∀ j < initial, seedCheck (K j) (F j) = true)
    (derived : ∀ j, initial ≤ j → j ≤ root → replayCheck F H j = true)
    (last : F root = []) : Win M := by
  classical
  by_contra noWin
  obtain ⟨pick, selected⟩ := chooseExtra M hM
  have all (j : ℕ) (bound : j ≤ root) : Sat (assignment pick) (F j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases first : j < initial
      · obtain ⟨legal, same⟩ := Bool.and_eq_true_iff.mp (inputs j first)
        rw [← of_decide_eq_true same]
        exact inputSound M hM pick selected noWin _ legal
      · exact rup F (assignment pick) j (H j) (fun i hi => ih i hi (hi.le.trans bound))
          (derived j (Nat.le_of_not_lt first) bound)
  have h := all root le_rfl
  rw [last] at h
  simp [Sat] at h

def rowsAtPart0 : Array (List ℕ) := #[
  [201,203],
  [201,207],
  [201,217],
  [201,219],
  [201,221],
  [201,225],
  [201,227],
  [201,233],
  [201,235],
  [205,217],
  [205,221],
  [205,231],
  [205,233],
  [207,201],
  [207,205],
  [207,209],
  [207,229],
  [207,237],
  [209,203],
  [209,207]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [209,217],
  [209,219],
  [209,221],
  [209,225],
  [209,227],
  [209,233],
  [209,235],
  [209,239],
  [219,201],
  [219,205],
  [219,229],
  [219,237],
  [223,203],
  [223,207],
  [223,209],
  [223,217],
  [223,219],
  [223,221],
  [223,225],
  [223,227]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [223,233],
  [223,235],
  [227,201],
  [227,205],
  [227,209],
  [227,229],
  [227,237],
  [229,203],
  [229,207],
  [229,209],
  [229,217],
  [229,219],
  [229,221],
  [229,225],
  [229,227],
  [229,233],
  [229,235],
  [231,201],
  [231,205],
  [231,229]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [237,203],
  [237,207],
  [237,217],
  [237,221],
  [237,225],
  [237,227],
  [237,233],
  [237,235],
  [237,239],
  [283,285],
  [283,289],
  [283,309],
  [283,311],
  [283,317],
  [287,285],
  [287,309],
  [289,287],
  [289,307],
  [289,311],
  [289,313]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [289,319],
  [293,283],
  [293,287],
  [293,291],
  [293,301],
  [293,305],
  [293,307],
  [293,311],
  [293,313],
  [293,315],
  [293,319],
  [301,283],
  [301,287],
  [301,289],
  [301,307],
  [301,311],
  [303,283],
  [303,287],
  [303,289],
  [303,293]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [303,301],
  [303,305],
  [303,307],
  [303,313],
  [303,315],
  [307,285],
  [307,289],
  [307,309],
  [311,287],
  [311,305],
  [311,307],
  [311,313],
  [311,315],
  [317,283],
  [317,287],
  [317,289],
  [317,293],
  [317,301],
  [317,305],
  [317,307]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [317,313],
  [317,315],
  [327,351],
  [327,357],
  [331,335],
  [331,351],
  [331,353],
  [331,357],
  [335,351],
  [335,353],
  [335,355],
  [335,357],
  [343,323],
  [343,327],
  [343,331],
  [343,335],
  [343,345],
  [343,347],
  [343,353],
  [343,355]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [351,323],
  [351,327],
  [351,331],
  [351,335],
  [351,345],
  [351,347],
  [351,353],
  [353,323],
  [353,327],
  [353,331],
  [353,345],
  [353,347],
  [353,351],
  [353,355],
  [353,359],
  [355,323],
  [355,327],
  [355,329],
  [355,331],
  [355,345]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [355,347],
  [355,351],
  [355,353],
  [355,357],
  [357,323],
  [357,331],
  [357,345],
  [357,347],
  [357,353],
  [401,415],
  [401,419],
  [403,401],
  [403,405],
  [405,415],
  [405,419],
  [407,401],
  [407,405],
  [407,409],
  [407,413],
  [409,403]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [409,415],
  [409,419],
  [411,401],
  [411,405],
  [411,409],
  [411,413],
  [413,403],
  [413,415],
  [413,419],
  [417,403],
  [417,407],
  [417,411],
  [417,415],
  [417,419],
  [425,401],
  [425,405],
  [425,409],
  [425,413],
  [425,417],
  [425,431]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [425,439],
  [427,401],
  [427,405],
  [427,409],
  [427,413],
  [427,417],
  [429,403],
  [429,407],
  [429,411],
  [429,415],
  [429,419],
  [429,425],
  [429,427],
  [429,431],
  [429,435],
  [431,401],
  [431,403],
  [431,405],
  [431,407],
  [431,409]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [431,411],
  [431,413],
  [431,417],
  [431,425],
  [431,427],
  [431,435],
  [431,439],
  [435,401],
  [435,405],
  [435,409],
  [435,413],
  [435,417],
  [435,439],
  [437,403],
  [437,407],
  [437,411],
  [437,415],
  [437,419],
  [437,425],
  [437,427]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [437,431],
  [437,435],
  [439,401],
  [439,405],
  [439,409],
  [439,413],
  [439,417],
  [659,641],
  [659,643],
  [659,645],
  [659,653],
  [659,657],
  [659,667],
  [659,669],
  [659,679],
  [665,645],
  [665,651],
  [665,655],
  [665,659],
  [665,669]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [665,677],
  [665,679],
  [671,641],
  [671,643],
  [671,645],
  [671,653],
  [671,657],
  [671,665],
  [671,667],
  [671,669],
  [671,677],
  [671,679],
  [677,643],
  [677,647],
  [677,651],
  [677,655],
  [677,659],
  [677,667],
  [677,671],
  [723,725]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [723,729],
  [723,733],
  [723,737],
  [723,741],
  [723,749],
  [723,753],
  [723,755],
  [725,723],
  [725,727],
  [725,741],
  [725,747],
  [725,759],
  [727,725],
  [727,733],
  [727,737],
  [727,741],
  [727,753],
  [727,755],
  [729,723],
  [729,727]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [729,733],
  [729,737],
  [729,741],
  [729,747],
  [729,749],
  [729,753],
  [729,755],
  [729,759],
  [733,725],
  [733,731],
  [733,735],
  [733,741],
  [733,747],
  [733,759],
  [737,725],
  [737,731],
  [737,735],
  [737,741],
  [737,747],
  [737,753]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [737,755],
  [737,759],
  [741,729],
  [741,731],
  [741,735],
  [741,747],
  [741,749],
  [741,759],
  [747,729],
  [749,725],
  [749,727],
  [749,733],
  [749,737],
  [749,741],
  [749,747],
  [749,753],
  [749,755],
  [753,725],
  [753,729],
  [753,731]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [753,733],
  [753,735],
  [753,737],
  [753,747],
  [753,749],
  [753,755],
  [753,759],
  [755,725],
  [755,731],
  [755,733],
  [755,735],
  [755,741],
  [755,747],
  [755,759],
  [759,729],
  [759,749],
  [644,650,654,658,668,670,676,678,722,726,728,732,736,740,746,752],
  [282,286,292,300,302,306,310,312,316,318,724,728,730,734,748,754],
  [724,728,732,736,740,748,752,754],
  [200,204,208,222,228,236,282,286,290,300,304,306,310,312,314,318]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [202,206,216,218,220,224,226,232,234,238],
  [322,326,330,334,344,346,358,400,404,408,412,416,428,430,434,436],
  [342,350,352,354,356,722,724,726,728,730,732,734,736,746,748,758],
  [658,670,676,722,724,726,728,730,732,734,736,740,746,748,752,758],
  [208,216,218,220,222,230,232,236,722,724,726,730,746,748,754,758],
  [334,342,350,352,356,722,724,726,728,730,732,736,746,748,754,758],
  [284,288,292,300,302,308,310,316,722,726,730,734,746,752,754,758],
  [722,726,732,736,740,746,752,754,758],
  [282,286,288,292,302,306,310,316,724,730,734,740,748,752,754,758],
  [206,208,218,222,226,230,236,722,724,730,736,740,748,752,754,758],
  [330,334,342,350,356,722,724,726,728,732,736,746,748,752,754,758],
  [402,406,410,414,418,424,426,430,434],
  [202,206,208,216,218,220,224,226,232,234],
  [282,286,288,292,300,304,306,312,314],
  [322,326,330,334,344,346,352,354],
  [642,646,650,654,658,664,666,670],
  [322,326,330,334,344,346,354,400,404,408,412,416,428,430,436,438],
  [326,328,330,334,350,352,640,642,644,652,656,664,666,668,676,678],
  [334,350,400,402,404,406,408,410,412,416,424,426,428,434,436,438],
  [725,732,736,740,746,752,754,758]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [732,736,740,746,748,752,754,758],
  [723],
  [724,732,736,740,752,754,759],
  [724,732,736,740,748,752,754],
  [724,732,736,740,752,754],
  [343],
  [322,330,334,344,346,352,354,724,726,728,730,732,734,736,746,748,758],
  [322,330,334,344,346,352,724,726,728,730,732,734,736,746,748,754,758],
  [322,326,330,334,344,346,354,425,428,430,436,438],
  [437],
  [402,405,406,410,424,426,430,434],
  [334,350,402,406,408,410,412,416,424,426,428,430,434,438],
  [322,326,330,334,344,346,354,406,408,410,412,416,424,426,428,430,434,438],
  [406,410,413,424,426,430,434],
  [322,326,330,334,344,346,354,406,410,416,424,426,428,430,434,438],
  [322,326,330,334,344,346,354,407,416,428,430,438],
  [322,326,330,334,344,346,354,416,424,426,428,430,434,438],
  [322,326,330,334,344,346,354,424,426,428,430,434,438],
  [322,326,330,334,344,346,354,424,428,430,434,438],
  [322,326,330,334,344,346,354,424,428,430,434]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [429],
  [727],
  [330,334,350,354,724,732,736,752,754],
  [330,334,350,352,354,724,732,736,754],
  [322,326,330,334,344,346,354,425],
  [322,326,330,334,344,346,354,430],
  [330,334,350,354,724,732,736,754],
  [330,334,354,724,732,736,754],
  [334,350,431],
  [223],
  [200,204,208,228,236,293],
  [292,300,302,307,310,316,730,734,746,752,754,758],
  [303],
  [729],
  [749],
  [282,286,292,300,306,312,317],
  [282,286,288,292,300,306,311,312],
  [284,288,292,300,308,310,316,737],
  [283,292,300,724,740,752,754],
  [288,292,300,306,310,316,724,730,734,740,746,752,754,758]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [317],
  [331,724,730,732,736,746,754,758],
  [334,724,730,732,734,736,746,754,758],
  [753],
  [724,732,736,754],
  [732,736,754],
  [288,292,300,310,724,730,734,740,746,754,758],
  [288,292,300,724,730,734,740,746,754,758],
  [292,300,724,730,734,740,746,754,758],
  [292,724,730,734,740,746,754,758],
  [206,208,218,226,236,736,754],
  [207,282,286,290,300,304,306,310,312,314,318],
  [229,724,730,758],
  [227,293],
  [208,236,736,754],
  [209],
  [201],
  [335,724,730,732,734,736,746,758],
  [350,352,354,736,755],
  [352,354,736,755]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [326,328,330,334,350,352,671],
  [326,328,330,350,352,664,676,724,730,732,734,736,740,746,758],
  [326,328,330,350,352,664,724,730,732,734,736,740,746,758],
  [352,736,755],
  [236,736],
  [206,218,226,236],
  [206,218,226],
  [219],
  [293],
  [737],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i-0]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 340 then (if i < 280 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))) else (if i < 400 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1,5,0,1),
  (1,5,0,3),
  (1,5,0,8),
  (1,5,0,9),
  (1,5,0,10),
  (1,5,0,12),
  (1,5,0,13),
  (1,5,0,16),
  (1,5,0,17),
  (1,5,2,8),
  (1,5,2,10),
  (1,5,2,15),
  (1,5,2,16),
  (1,5,3,0),
  (1,5,3,2),
  (1,5,3,4),
  (1,5,3,14),
  (1,5,3,18),
  (1,5,4,1),
  (1,5,4,3)
]

def keysAtPart1 : Array (Key) := #[
  (1,5,4,8),
  (1,5,4,9),
  (1,5,4,10),
  (1,5,4,12),
  (1,5,4,13),
  (1,5,4,16),
  (1,5,4,17),
  (1,5,4,19),
  (1,5,9,0),
  (1,5,9,2),
  (1,5,9,14),
  (1,5,9,18),
  (1,5,11,1),
  (1,5,11,3),
  (1,5,11,4),
  (1,5,11,8),
  (1,5,11,9),
  (1,5,11,10),
  (1,5,11,12),
  (1,5,11,13)
]

def keysAtPart2 : Array (Key) := #[
  (1,5,11,16),
  (1,5,11,17),
  (1,5,13,0),
  (1,5,13,2),
  (1,5,13,4),
  (1,5,13,14),
  (1,5,13,18),
  (1,5,14,1),
  (1,5,14,3),
  (1,5,14,4),
  (1,5,14,8),
  (1,5,14,9),
  (1,5,14,10),
  (1,5,14,12),
  (1,5,14,13),
  (1,5,14,16),
  (1,5,14,17),
  (1,5,15,0),
  (1,5,15,2),
  (1,5,15,14)
]

def keysAtPart3 : Array (Key) := #[
  (1,5,18,1),
  (1,5,18,3),
  (1,5,18,8),
  (1,5,18,10),
  (1,5,18,12),
  (1,5,18,13),
  (1,5,18,16),
  (1,5,18,17),
  (1,5,18,19),
  (1,7,1,2),
  (1,7,1,4),
  (1,7,1,14),
  (1,7,1,15),
  (1,7,1,18),
  (1,7,3,2),
  (1,7,3,14),
  (1,7,4,3),
  (1,7,4,13),
  (1,7,4,15),
  (1,7,4,16)
]

def keysAtPart4 : Array (Key) := #[
  (1,7,4,19),
  (1,7,6,1),
  (1,7,6,3),
  (1,7,6,5),
  (1,7,6,10),
  (1,7,6,12),
  (1,7,6,13),
  (1,7,6,15),
  (1,7,6,16),
  (1,7,6,17),
  (1,7,6,19),
  (1,7,10,1),
  (1,7,10,3),
  (1,7,10,4),
  (1,7,10,13),
  (1,7,10,15),
  (1,7,11,1),
  (1,7,11,3),
  (1,7,11,4),
  (1,7,11,6)
]

def keysAtPart5 : Array (Key) := #[
  (1,7,11,10),
  (1,7,11,12),
  (1,7,11,13),
  (1,7,11,16),
  (1,7,11,17),
  (1,7,13,2),
  (1,7,13,4),
  (1,7,13,14),
  (1,7,15,3),
  (1,7,15,12),
  (1,7,15,13),
  (1,7,15,16),
  (1,7,15,17),
  (1,7,18,1),
  (1,7,18,3),
  (1,7,18,4),
  (1,7,18,6),
  (1,7,18,10),
  (1,7,18,12),
  (1,7,18,13)
]

def keysAtPart6 : Array (Key) := #[
  (1,7,18,16),
  (1,7,18,17),
  (1,8,3,15),
  (1,8,3,18),
  (1,8,5,7),
  (1,8,5,15),
  (1,8,5,16),
  (1,8,5,18),
  (1,8,7,15),
  (1,8,7,16),
  (1,8,7,17),
  (1,8,7,18),
  (1,8,11,1),
  (1,8,11,3),
  (1,8,11,5),
  (1,8,11,7),
  (1,8,11,12),
  (1,8,11,13),
  (1,8,11,16),
  (1,8,11,17)
]

def keysAtPart7 : Array (Key) := #[
  (1,8,15,1),
  (1,8,15,3),
  (1,8,15,5),
  (1,8,15,7),
  (1,8,15,12),
  (1,8,15,13),
  (1,8,15,16),
  (1,8,16,1),
  (1,8,16,3),
  (1,8,16,5),
  (1,8,16,12),
  (1,8,16,13),
  (1,8,16,15),
  (1,8,16,17),
  (1,8,16,19),
  (1,8,17,1),
  (1,8,17,3),
  (1,8,17,4),
  (1,8,17,5),
  (1,8,17,12)
]

def keysAtPart8 : Array (Key) := #[
  (1,8,17,13),
  (1,8,17,15),
  (1,8,17,16),
  (1,8,17,18),
  (1,8,18,1),
  (1,8,18,5),
  (1,8,18,12),
  (1,8,18,13),
  (1,8,18,16),
  (1,10,0,7),
  (1,10,0,9),
  (1,10,1,0),
  (1,10,1,2),
  (1,10,2,7),
  (1,10,2,9),
  (1,10,3,0),
  (1,10,3,2),
  (1,10,3,4),
  (1,10,3,6),
  (1,10,4,1)
]

def keysAtPart9 : Array (Key) := #[
  (1,10,4,7),
  (1,10,4,9),
  (1,10,5,0),
  (1,10,5,2),
  (1,10,5,4),
  (1,10,5,6),
  (1,10,6,1),
  (1,10,6,7),
  (1,10,6,9),
  (1,10,8,1),
  (1,10,8,3),
  (1,10,8,5),
  (1,10,8,7),
  (1,10,8,9),
  (1,10,12,0),
  (1,10,12,2),
  (1,10,12,4),
  (1,10,12,6),
  (1,10,12,8),
  (1,10,12,15)
]

def keysAtPart10 : Array (Key) := #[
  (1,10,12,19),
  (1,10,13,0),
  (1,10,13,2),
  (1,10,13,4),
  (1,10,13,6),
  (1,10,13,8),
  (1,10,14,1),
  (1,10,14,3),
  (1,10,14,5),
  (1,10,14,7),
  (1,10,14,9),
  (1,10,14,12),
  (1,10,14,13),
  (1,10,14,15),
  (1,10,14,17),
  (1,10,15,0),
  (1,10,15,1),
  (1,10,15,2),
  (1,10,15,3),
  (1,10,15,4)
]

def keysAtPart11 : Array (Key) := #[
  (1,10,15,5),
  (1,10,15,6),
  (1,10,15,8),
  (1,10,15,12),
  (1,10,15,13),
  (1,10,15,17),
  (1,10,15,19),
  (1,10,17,0),
  (1,10,17,2),
  (1,10,17,4),
  (1,10,17,6),
  (1,10,17,8),
  (1,10,17,19),
  (1,10,18,1),
  (1,10,18,3),
  (1,10,18,5),
  (1,10,18,7),
  (1,10,18,9),
  (1,10,18,12),
  (1,10,18,13)
]

def keysAtPart12 : Array (Key) := #[
  (1,10,18,15),
  (1,10,18,17),
  (1,10,19,0),
  (1,10,19,2),
  (1,10,19,4),
  (1,10,19,6),
  (1,10,19,8),
  (1,16,9,0),
  (1,16,9,1),
  (1,16,9,2),
  (1,16,9,6),
  (1,16,9,8),
  (1,16,9,13),
  (1,16,9,14),
  (1,16,9,19),
  (1,16,12,2),
  (1,16,12,5),
  (1,16,12,7),
  (1,16,12,9),
  (1,16,12,14)
]

def keysAtPart13 : Array (Key) := #[
  (1,16,12,18),
  (1,16,12,19),
  (1,16,15,0),
  (1,16,15,1),
  (1,16,15,2),
  (1,16,15,6),
  (1,16,15,8),
  (1,16,15,12),
  (1,16,15,13),
  (1,16,15,14),
  (1,16,15,18),
  (1,16,15,19),
  (1,16,18,1),
  (1,16,18,3),
  (1,16,18,5),
  (1,16,18,7),
  (1,16,18,9),
  (1,16,18,13),
  (1,16,18,15),
  (1,18,1,2)
]

def keysAtPart14 : Array (Key) := #[
  (1,18,1,4),
  (1,18,1,6),
  (1,18,1,8),
  (1,18,1,10),
  (1,18,1,14),
  (1,18,1,16),
  (1,18,1,17),
  (1,18,2,1),
  (1,18,2,3),
  (1,18,2,10),
  (1,18,2,13),
  (1,18,2,19),
  (1,18,3,2),
  (1,18,3,6),
  (1,18,3,8),
  (1,18,3,10),
  (1,18,3,16),
  (1,18,3,17),
  (1,18,4,1),
  (1,18,4,3)
]

def keysAtPart15 : Array (Key) := #[
  (1,18,4,6),
  (1,18,4,8),
  (1,18,4,10),
  (1,18,4,13),
  (1,18,4,14),
  (1,18,4,16),
  (1,18,4,17),
  (1,18,4,19),
  (1,18,6,2),
  (1,18,6,5),
  (1,18,6,7),
  (1,18,6,10),
  (1,18,6,13),
  (1,18,6,19),
  (1,18,8,2),
  (1,18,8,5),
  (1,18,8,7),
  (1,18,8,10),
  (1,18,8,13),
  (1,18,8,16)
]

def keysAtPart16 : Array (Key) := #[
  (1,18,8,17),
  (1,18,8,19),
  (1,18,10,4),
  (1,18,10,5),
  (1,18,10,7),
  (1,18,10,13),
  (1,18,10,14),
  (1,18,10,19),
  (1,18,13,4),
  (1,18,14,2),
  (1,18,14,3),
  (1,18,14,6),
  (1,18,14,8),
  (1,18,14,10),
  (1,18,14,13),
  (1,18,14,16),
  (1,18,14,17),
  (1,18,16,2),
  (1,18,16,4),
  (1,18,16,5)
]

def keysAtPart17 : Array (Key) := #[
  (1,18,16,6),
  (1,18,16,7),
  (1,18,16,8),
  (1,18,16,13),
  (1,18,16,14),
  (1,18,16,17),
  (1,18,16,19),
  (1,18,17,2),
  (1,18,17,5),
  (1,18,17,6),
  (1,18,17,7),
  (1,18,17,10),
  (1,18,17,13),
  (1,18,17,19),
  (1,18,19,4),
  (1,18,19,14),
  (2,79195,0,0),
  (2,151733,0,0),
  (2,218453,0,0),
  (2,280789,0,0)
]

def keysAtPart18 : Array (Key) := #[
  (2,313397,0,0),
  (2,510293,0,0),
  (2,553471,0,0),
  (2,620031,0,0),
  (2,684079,0,0),
  (2,684415,0,0),
  (2,733355,0,0),
  (2,734539,0,0),
  (2,742565,0,0),
  (2,742695,0,0),
  (2,749919,0,0),
  (2,804181,0,0),
  (2,837669,0,0),
  (2,837797,0,0),
  (2,837973,0,0),
  (2,869717,0,0),
  (2,903509,0,0),
  (2,948551,0,0),
  (2,1014143,0,0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i-0]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(287,723),(288,727),(367,0)],
  [(379,725),(358,728),(298,723),(299,727),(367,0)],
  [(279,725),(280,729),(281,733),(282,737),(283,741),(284,749),(285,753),(286,755),(358,0)],
  [(354,729),(355,749),(358,0)],
  [(382,759),(380,746),(358,728),(328,0)],
  [(381,723),(382,759),(383,748),(330,727),(334,747),(367,0)],
  [(132,323),(133,327),(134,331),(135,335),(136,345),(137,347),(138,353),(139,355),(374,0)],
  [(381,723),(385,343),(374,326),(122,351),(123,357),(362,0)],
  [(381,723),(385,343),(386,354),(161,351),(163,357),(365,0)],
  [(194,401),(195,405),(196,409),(197,413),(198,417),(376,0)],
  [(233,403),(234,407),(235,411),(236,415),(237,419),(238,425),(239,427),(240,431),(241,435),(371,0)],
  [(173,415),(174,419),(371,0)],
  [(389,437),(390,405),(378,400),(169,415),(170,419),(371,0)],
  [(389,437),(374,352),(152,351),(154,359),(391,402),(171,401),(172,405),(361,0)],
  [(186,403),(187,415),(188,419),(371,0)],
  [(393,413),(392,408),(179,403),(180,415),(181,419),(371,0)],
  [(389,437),(175,401),(176,405),(177,409),(178,413),(376,0)],
  [(389,437),(395,407),(394,410),(182,401),(183,405),(184,409),(185,413),(376,0)],
  [(396,416),(189,403),(190,407),(191,411),(192,415),(193,419),(371,0)],
  [(389,437),(397,426),(201,401),(202,405),(203,409),(204,413),(205,417),(376,0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(389,437),(398,438),(374,352),(242,401),(243,405),(244,409),(245,413),(246,417),(154,359),(361,0)],
  [(206,403),(207,407),(208,411),(209,415),(210,419),(211,425),(212,427),(213,431),(214,435),(371,0)],
  [(292,725),(293,733),(294,737),(295,741),(296,753),(297,755),(384,0)],
  [(381,723),(385,343),(401,727),(384,740),(322,729),(323,731),(324,735),(325,747),(326,749),(327,759),(370,356),(164,323),(166,345),(167,347),(168,353),(386,0)],
  [(381,723),(385,343),(401,727),(402,752),(338,729),(339,731),(341,735),(343,747),(344,749),(346,759),(365,356),(164,323),(166,345),(167,347),(386,0)],
  [(389,437),(400,429),(199,431),(200,439),(388,0)],
  [(389,437),(400,429),(404,425),(399,434),(227,401),(228,405),(229,409),(230,413),(231,417),(232,439),(376,0)],
  [(389,437),(400,429),(403,352),(147,323),(148,327),(150,345),(151,347),(405,430),(404,425),(215,401),(216,403),(217,405),(218,407),(219,409),(220,411),(221,413),(222,417),(224,427),(225,435),(226,439),(378,0)],
  [(406,350),(140,323),(141,327),(144,345),(145,347),(146,353),(374,0)],
  [(389,437),(400,429),(215,401),(216,403),(217,405),(218,407),(219,409),(220,411),(221,413),(222,417),(223,425),(224,427),(225,435),(226,439),(378,0)],
  [(32,203),(33,207),(34,209),(35,217),(36,219),(37,221),(38,225),(39,227),(40,233),(41,235),(372,0)],
  [(409,223),(81,283),(82,287),(83,291),(84,301),(85,305),(86,307),(87,311),(88,313),(89,315),(90,319),(359,0)],
  [(381,723),(401,727),(105,285),(106,289),(107,309),(366,0)],
  [(96,283),(97,287),(98,289),(99,293),(100,301),(101,305),(102,307),(103,313),(104,315),(373,0)],
  [(300,733),(301,737),(302,741),(303,747),(304,749),(305,753),(306,755),(307,759),(380,0)],
  [(329,725),(331,733),(332,737),(333,741),(335,753),(336,755),(384,0)],
  [(115,289),(118,305),(121,315),(373,0)],
  [(109,305),(112,315),(373,0)],
  [(381,723),(401,727),(412,303),(315,731),(316,735),(318,747),(319,753),(320,755),(321,759),(366,0)],
  [(381,723),(401,727),(412,303),(413,729),(414,749),(69,285),(70,289),(71,309),(72,311),(73,317),(417,737),(358,732),(309,731),(310,735),(312,747),(313,759),(366,0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(381,723),(401,727),(412,303),(414,749),(418,283),(368,286),(74,285),(75,309),(366,0)],
  [(113,283),(114,287),(116,293),(117,301),(119,307),(120,313),(415,0)],
  [(381,723),(385,343),(401,727),(413,729),(414,749),(124,335),(125,351),(126,353),(127,357),(365,0)],
  [(401,727),(413,729),(414,749),(421,331),(407,354),(155,323),(159,345),(160,347),(162,353),(387,0)],
  [(381,723),(385,343),(401,727),(413,729),(414,749),(337,725),(339,731),(340,733),(341,735),(342,737),(343,747),(345,755),(346,759),(422,334),(128,351),(129,353),(130,355),(131,357),(362,0)],
  [(381,723),(385,343),(401,727),(413,729),(414,749),(423,753),(383,740),(323,731),(324,735),(325,747),(327,759),(422,334),(128,351),(129,353),(130,355),(131,357),(362,0)],
  [(423,753),(424,724),(289,741),(290,747),(291,759),(379,0)],
  [(412,303),(420,317),(423,753),(411,307),(419,0)],
  [(423,753),(426,310),(418,283),(108,287),(110,307),(111,313),(416,0)],
  [(412,303),(413,729),(414,749),(420,317),(423,753),(418,283),(427,288),(76,287),(77,307),(78,311),(79,313),(80,319),(357,0)],
  [(412,303),(414,749),(420,317),(423,753),(428,300),(91,283),(92,287),(93,289),(94,307),(95,311),(368,0)],
  [(381,723),(409,223),(414,749),(423,753),(425,732),(308,725),(309,731),(310,735),(311,741),(312,747),(313,759),(369,230),(429,292),(57,201),(58,205),(59,229),(410,0)],
  [(409,223),(13,201),(14,205),(15,209),(16,229),(17,237),(359,0)],
  [(47,203),(48,207),(49,209),(50,217),(51,219),(52,221),(53,225),(54,227),(55,233),(56,235),(372,0)],
  [(42,201),(43,205),(44,209),(45,229),(46,237),(410,0)],
  [(425,732),(308,725),(309,731),(310,735),(311,741),(312,747),(313,759),(429,292),(432,229),(81,283),(82,287),(83,291),(84,301),(85,305),(86,307),(87,311),(88,313),(89,315),(90,319),(433,227),(431,207),(430,218),(28,201),(29,205),(410,0)],
  [(18,203),(19,207),(20,217),(21,219),(22,221),(23,225),(24,227),(25,233),(26,235),(27,239),(360,0)],
  [(435,209),(0,203),(1,207),(2,217),(3,219),(4,221),(5,225),(6,227),(7,233),(8,235),(372,0)],
  [(381,723),(385,343),(401,727),(413,729),(414,749),(128,351),(129,353),(130,355),(131,357),(362,0)],
  [(381,723),(385,343),(401,727),(413,729),(414,749),(347,725),(348,731),(349,733),(350,735),(352,747),(353,759),(362,356),(437,335),(164,323),(165,331),(166,345),(167,347),(386,0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(401,727),(413,729),(414,749),(438,350),(347,725),(348,731),(349,733),(350,735),(352,747),(353,759),(140,323),(142,331),(143,335),(144,345),(145,347),(386,0)],
  [(262,641),(263,643),(264,645),(265,653),(266,657),(267,665),(268,667),(269,669),(270,677),(271,679),(377,0)],
  [(381,723),(401,727),(413,729),(414,749),(423,753),(437,335),(440,671),(363,658),(247,641),(248,643),(249,645),(250,653),(251,657),(252,667),(253,669),(254,679),(377,0)],
  [(441,676),(272,643),(273,647),(274,651),(275,655),(276,659),(277,667),(278,671),(375,0)],
  [(381,723),(401,727),(413,729),(423,753),(347,725),(348,731),(349,733),(350,735),(351,741),(352,747),(353,759),(439,354),(437,335),(156,327),(157,329),(158,331),(161,351),(440,671),(442,664),(255,645),(256,651),(257,655),(258,659),(259,669),(260,677),(261,679),(356,0)],
  [(435,209),(434,754),(347,725),(348,731),(349,733),(350,735),(352,747),(353,759),(443,352),(437,335),(147,323),(148,327),(149,331),(150,345),(151,347),(152,351),(153,355),(408,431),(405,0)],
  [(381,723),(401,727),(409,223),(414,749),(435,209),(436,201),(444,736),(314,725),(315,731),(316,735),(317,741),(318,747),(320,755),(321,759),(429,292),(432,229),(410,204),(9,217),(10,221),(11,231),(12,233),(364,0)],
  [(445,236),(60,203),(62,217),(63,221),(64,225),(66,233),(67,235),(68,239),(360,0)],
  [(435,209),(436,201),(29,205),(30,229),(31,237),(444,736),(410,293),(314,725),(315,731),(316,735),(317,741),(318,747),(320,755),(321,759),(429,0)],
  [(447,219),(81,283),(82,287),(83,291),(84,301),(85,305),(86,307),(87,311),(88,313),(89,315),(90,319),(433,227),(446,206),(431,0)],
  [(448,293),(314,725),(315,731),(316,735),(317,741),(318,747),(320,755),(321,759),(429,0)],
  [(447,219),(449,737),(444,236),(61,207),(65,227),(446,0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 419 then (if i < 399 then hintsAtPart0[i-379]?.getD [] else hintsAtPart1[i-399]?.getD []) else (if i < 439 then hintsAtPart2[i-419]?.getD [] else hintsAtPart3[i-439]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (379+i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk0 : (List.range' 0 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk16 : (List.range' 16 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk32 : (List.range' 32 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk48 : (List.range' 48 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk64 : (List.range' 64 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk80 : (List.range' 80 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk96 : (List.range' 96 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk112 : (List.range' 112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk128 : (List.range' 128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk144 : (List.range' 144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk160 : (List.range' 160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk176 : (List.range' 176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk192 : (List.range' 192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk208 : (List.range' 208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk224 : (List.range' 224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk240 : (List.range' 240 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk256 : (List.range' 256 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk272 : (List.range' 272 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk288 : (List.range' 288 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk304 : (List.range' 304 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk320 : (List.range' 320 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk336 : (List.range' 336 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk352 : (List.range' 352 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk368 : (List.range' 368 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 379) : testSeed i = true := by
  have partition : List.range 379 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 11) := by decide +kernel
  have all : (List.range 379).all testSeed = true := by
    simp only [partition, List.all_append, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk36 : (List.range' 36 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk48 : (List.range' 48 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk60 : (List.range' 60 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 72) : testRup i = true := by
  have partition : List.range 72 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) := by decide +kernel
  have all : (List.range 72).all testRup = true := by
    simp only [partition, List.all_append, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 379 450 allSeeds
  · intro j lo hi
    have check := allRup (j-379) (by omega)
    have e : 379+(j-379) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30908_aux

theorem PEqualNP.Outside.L_lib_30908 : (
  let N : List (List ℕ) := [[1, 2], [2, 13], [3, 14], [4, 5, 19], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 15], [11, 16], [12, 18], [0, 1], [2, 3], [3, 4, 19], [10, 11], [11, 17], [11, 12], [0, 12], [5, 6]]
  ∀ M : List (List ℕ), M.length = 20 →
    (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30908_aux.verified M hM
