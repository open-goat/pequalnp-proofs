import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_16319_aux

open PEqualNP.UniformTemplate

private abbrev Rel (n : ℕ) := Fin n → Fin n → Prop

private def tuple {n : ℕ} (a b : Fin n) : ℕ := a.val + n * b.val

private lemma tupleBound {n : ℕ} (a b : Fin n) : tuple a b < n ^ 2 := by
  calc
    tuple a b < n + n * b.val := Nat.add_lt_add_right a.isLt _
    _ = n * (b.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ b.isLt

private lemma tupleCovers {n i : ℕ} (hn : 0 < n) (hi : i < n ^ 2) :
    ∃ a b : Fin n, tuple a b = i := by
  have hb : i / n < n := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [pow_two] using hi)
  exact ⟨⟨i % n, Nat.mod_lt _ hn⟩, ⟨i / n, hb⟩, Nat.mod_add_div _ _⟩

private lemma digFirst {n : ℕ} (a b : Fin n) : dig n (tuple a b) 1 = a.val := by
  simp [dig, tuple, Nat.mod_eq_of_lt a.isLt]

private lemma digSecond {n : ℕ} (hn : 0 < n) (a b : Fin n) : dig n (tuple a b) 2 = b.val := by
  simp [dig, tuple, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

private lemma setFirst {n : ℕ} (a b v : Fin n) : setDig n (tuple a b) 1 v.val = tuple v b := by
  rw [setDig, digFirst a b]
  simp only [Nat.reduceSubDiff, pow_zero, Nat.mul_one, tuple]
  omega

private lemma setSecond {n : ℕ} (hn : 0 < n) (a b v : Fin n) :
    setDig n (tuple a b) 2 v.val = tuple a v := by
  rw [setDig, digSecond hn a b]
  simp only [Nat.reduceSubDiff, pow_one, tuple]
  rw [Nat.mul_comm b.val n, Nat.mul_comm v.val n]
  omega

private lemma maskFoldBit (p : ℕ → Bool) (i : ℕ) (range : List ℕ) (start : ℕ) :
    (range.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) start).testBit i = true ↔
      start.testBit i = true ∨ (i ∈ range ∧ p i = true) := by
  induction range generalizing start with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hp : p k = true <;> by_cases he : k = i
    · subst k
      simp [hp, Nat.one_shiftLeft]
    · simp [hp, Nat.one_shiftLeft, he, Ne.symm he]
    · subst k
      simp [hp]
    · simp [hp, ne_comm.mp he]

private lemma maskBit (width : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf width p).testBit i = true ↔ i < width ∧ p i = true := by
  simp [maskOf, maskFoldBit, List.mem_range]

private lemma withinFromHigh (w x : ℕ) (h : ∀ i, w ≤ i → x.testBit i = false) : x < 2^w := by
  have he : x % 2^w = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < w
    · simp [hi]
    · simp [hi, h i (Nat.le_of_not_lt hi)]
  rw [← he]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

private lemma noHigh {w x : ℕ} (hx : x < 2^w) (i : ℕ) (hi : w ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))

private lemma maskWithin (w : ℕ) (p : ℕ → Bool) : maskOf w p < 2^w := by
  apply withinFromHigh
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro ht
  exact (not_lt_of_ge hi) ((maskBit w p i).mp ht).1

private structure WireRel {n : ℕ} (R : Rel n) (bits : ℕ) : Prop where
  within : bits < 2^(n^2)
  holds : ∀ a b : Fin n, bits.testBit (tuple a b) = true ↔ R a b

private lemma equalWire {n : ℕ} (hn : 0 < n) {R : Rel n} {a b : ℕ}
    (ha : WireRel R a) (hb : WireRel R b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n^2
  · obtain ⟨u, v, rfl⟩ := tupleCovers hn hi
    exact Bool.eq_iff_iff.mpr ((ha.holds u v).trans (hb.holds u v).symm)
  · rw [noHigh ha.within i (Nat.le_of_not_lt hi), noHigh hb.within i (Nat.le_of_not_lt hi)]

private lemma wireAnd {n : ℕ} {R S : Rel n} {a b : ℕ} (ha : WireRel R a) (hb : WireRel S b) :
    WireRel (fun x y => R x y ∧ S x y) (a &&& b) := by
  constructor
  · apply withinFromHigh
    intro i hi
    simp [noHigh ha.within i hi]
  · intro x y
    simp [ha.holds x y, hb.holds x y]

private lemma wireOr {n : ℕ} {R S : Rel n} {a b : ℕ} (ha : WireRel R a) (hb : WireRel S b) :
    WireRel (fun x y => R x y ∨ S x y) (a ||| b) := by
  constructor
  · apply withinFromHigh
    intro i hi
    simp [noHigh ha.within i hi, noHigh hb.within i hi]
  · intro x y
    simp [ha.holds x y, hb.holds x y]

private lemma wireNot {n : ℕ} {R : Rel n} {a : ℕ} (ha : WireRel R a) :
    WireRel (fun x y => ¬ R x y) ((2^(n^2)-1) ^^^ a) := by
  constructor
  · apply withinFromHigh
    intro i hi
    simp [not_lt_of_ge hi, noHigh ha.within i hi]
  · intro x y
    simp [tupleBound x y]
    exact Bool.eq_false_iff.trans (not_congr (ha.holds x y))

private def relGet {n : ℕ} (rs : List (Rel n)) (i : ℕ) : Rel n :=
  rs.getD (i - 1) (fun _ _ => False)

private def relRule {n : ℕ} (m : ℕ) (prev : ℕ → Rel n) (cur : List (Rel n)) : Rule → Rel n
  | .E a b => fun x y => adj m (dig n (tuple x y) a) (dig n (tuple x y) b) = true
  | .eq a b => fun x y => dig n (tuple x y) a = dig n (tuple x y) b
  | .lt a b => fun x y => dig n (tuple x y) a < dig n (tuple x y) b
  | .and a b => fun x y => relGet cur a x y ∧ relGet cur b x y
  | .or a b => fun x y => relGet cur a x y ∨ relGet cur b x y
  | .not a => fun x y => ¬ relGet cur a x y
  | .ex a j => if a = 1 then (fun _ y => ∃ x, relGet cur j x y)
      else (fun x _ => ∃ y, relGet cur j x y)
  | .prev j => prev j

private def ScopeOK : Rule → Prop
  | .ex a _ => a = 1 ∨ a = 2
  | _ => True

private def relRound {n : ℕ} (m : ℕ) (rs : List Rule) (prev : ℕ → Rel n) : List (Rel n) :=
  rs.foldl (fun mem r => mem ++ [relRule m prev mem r]) []

private structure Agree {n : ℕ} (raw : List ℕ) (sem : List (Rel n)) : Prop where
  length : raw.length = sem.length
  rels : ∀ i, WireRel (relGet sem i) (getRel raw i)

private lemma falseWire (n : ℕ) : WireRel (fun (_ _ : Fin n) => False) 0 := by
  exact ⟨Nat.two_pow_pos _, fun _ _ => by simp⟩

private lemma agreeInit (n : ℕ) : Agree ([] : List ℕ) ([] : List (Rel n)) :=
  ⟨rfl, fun _ => falseWire n⟩

private lemma agreeSnoc {n : ℕ} {raw : List ℕ} {sem : List (Rel n)} {v : ℕ} {R : Rel n}
    (h : Agree raw sem) (hv : WireRel R v) : Agree (raw ++ [v]) (sem ++ [R]) := by
  refine ⟨by simp [h.length], ?_⟩
  intro i
  by_cases hi : i - 1 < raw.length
  · change WireRel ((sem ++ [R]).getD (i - 1) (fun _ _ => False)) ((raw ++ [v]).getD (i - 1) 0)
    rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by simpa only [h.length] using hi)]
    exact h.rels i
  · change WireRel ((sem ++ [R]).getD (i - 1) (fun _ _ => False)) ((raw ++ [v]).getD (i - 1) 0)
    have hr := Nat.le_of_not_lt hi
    have hs : sem.length ≤ i - 1 := by simpa only [h.length] using hr
    rw [List.getD_append_right _ _ _ _ hr, List.getD_append_right _ _ _ _ hs, h.length]
    cases i - 1 - sem.length with
    | zero => exact hv
    | succ k => exact falseWire n

private lemma evalSound {n m : ℕ} (hn : 0 < n) (rawPrev rawCur : List ℕ)
    (prev : ℕ → Rel n) (cur : List (Rel n)) (rule : Rule) (hScope : ScopeOK rule)
    (hCur : Agree rawCur cur) (hPrev : ∀ i, rule = .prev i → WireRel (prev i) (getRel rawPrev i)) :
    WireRel (relRule m prev cur rule) (evalRule n 2 m rawPrev rawCur rule) := by
  cases rule with
  | E a b =>
    refine ⟨maskWithin _ _, ?_⟩
    intro x y
    simp only [evalRule, relRule, maskBit, tupleBound x y, true_and]
  | eq a b =>
    refine ⟨maskWithin _ _, ?_⟩
    intro x y
    simp only [evalRule, relRule, maskBit, tupleBound x y, true_and, beq_iff_eq]
  | lt a b =>
    refine ⟨maskWithin _ _, ?_⟩
    intro x y
    simp only [evalRule, relRule, maskBit, tupleBound x y, true_and, decide_eq_true_eq]
  | and a b => exact wireAnd (hCur.rels a) (hCur.rels b)
  | or a b => exact wireOr (hCur.rels a) (hCur.rels b)
  | not a => exact wireNot (hCur.rels a)
  | prev a => exact hPrev a rfl
  | ex a j =>
    rcases hScope with rfl | rfl
    · refine ⟨maskWithin _ _, ?_⟩
      intro x y
      simp only [evalRule, relRule, maskBit, tupleBound x y, true_and,
        List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨v, hv, he⟩
        let z : Fin n := ⟨v, hv⟩
        change (getRel rawCur j).testBit (setDig n (tuple x y) 1 z.val) = true at he
        exact ⟨z, (hCur.rels j).holds z y |>.mp (by simpa only [setFirst x y z] using he)⟩
      · rintro ⟨z, hz⟩
        refine ⟨z.val, z.isLt, ?_⟩
        rw [setFirst x y z]
        exact ((hCur.rels j).holds z y).mpr hz
    · refine ⟨maskWithin _ _, ?_⟩
      intro x y
      simp only [evalRule, relRule, show ¬((2 : ℕ) = 1) by decide, ite_false, maskBit,
        tupleBound x y, true_and, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨v, hv, he⟩
        let z : Fin n := ⟨v, hv⟩
        change (getRel rawCur j).testBit (setDig n (tuple x y) 2 z.val) = true at he
        exact ⟨z, (hCur.rels j).holds x z |>.mp (by simpa only [setSecond hn x y z] using he)⟩
      · rintro ⟨z, hz⟩
        refine ⟨z.val, z.isLt, ?_⟩
        rw [setSecond hn x y z]
        exact ((hCur.rels j).holds x z).mpr hz

private lemma roundSound {n m : ℕ} (hn : 0 < n) (rules : List Rule) (rawPrev : List ℕ)
    (semPrev : ℕ → Rel n) (hScope : ∀ rule ∈ rules, ScopeOK rule)
    (hPrev : ∀ i, Rule.prev i ∈ rules → WireRel (semPrev i) (getRel rawPrev i)) :
    Agree (PEqualNP.UniformTemplate.round n 2 m rules rawPrev) (relRound m rules semPrev) := by
  unfold PEqualNP.UniformTemplate.round relRound
  suffices core : ∀ raw sem, Agree raw sem →
      Agree (rules.foldl (fun cur r => cur ++ [evalRule n 2 m rawPrev cur r]) raw)
        (rules.foldl (fun cur r => cur ++ [relRule m semPrev cur r]) sem) from core [] [] (agreeInit n)
  induction rules with
  | nil => exact fun _ _ h => h
  | cons r rs ih =>
    intro raw sem h
    simp only [List.foldl_cons]
    apply ih (fun r hr => hScope r (List.mem_cons_of_mem _ hr))
      (fun i hi => hPrev i (List.mem_cons_of_mem _ hi))
    apply agreeSnoc h
    exact evalSound hn rawPrev raw semPrev sem r (hScope r (by simp)) h
      (fun i he => hPrev i (by simp [he]))

private abbrev Marks (n : ℕ) := Finset (Fin n)

private structure State (n : ℕ) where
  accepted : Bool
  seen : Bool
  reference : Marks n
  tried : Marks n
  first : Marks n
  second : Marks n
  third : Marks n

private def initial (n : ℕ) : State n := ⟨false, false, ∅, ∅, ∅, ∅, ∅⟩

private def least {n : ℕ} (s : Marks n) : Marks n := s.filter fun a => ∀ b ∈ s, a ≤ b

private lemma leastSubset {n : ℕ} (s : Marks n) : least s ⊆ s := Finset.filter_subset _ _

private lemma leastNonempty {n : ℕ} {s : Marks n} (h : s.Nonempty) : (least s).Nonempty :=
  ⟨s.min' h, Finset.mem_filter.mpr ⟨s.min'_mem h, fun _ h => s.min'_le _ h⟩⟩

private def covered {n : ℕ} (s : State n) : Marks n := s.first ∪ s.second ∪ s.third

private def pending {n : ℕ} (s : State n) : Marks n := Finset.univ \ covered s

private def choices {n : ℕ} (s : State n) : Marks n := Finset.univ \ s.tried

private def available {n : ℕ} (near : Marks n → Marks n) (s : State n) : Marks n :=
  Finset.univ \ (s.first ∪ near s.first)

private def valid {n : ℕ} (near : Marks n → Marks n) (s : State n) : Bool :=
  decide (pending s = ∅ ∧ Disjoint s.first (near s.first) ∧
    Disjoint s.second (near s.second) ∧ Disjoint s.third (near s.third))

private def withColors {n : ℕ} (near : Marks n → Marks n) (s : State n)
    (a b c : Marks n) : State n :=
  let s' := {s with first := a, second := b, third := c}
  {s' with accepted := valid near s'}

private def reset {n : ℕ} (s : State n) : State n :=
  if s.seen then
    { s with
      seen := true
      tried := s.tried ∪ least (choices s)
      first := ∅
      second := ∅
      third := ∅ }
  else
    { s with
      seen := true
      reference := s.reference ∪ s.first
      tried := s.tried ∪ s.first
      first := ∅
      second := ∅
      third := ∅ }

private def advance {n : ℕ} (near : Marks n → Marks n) (s : State n) : State n :=
  if s.accepted then s else
  if pending s = ∅ then reset s else
  if s.seen = true ∧ s.first = ∅ then
    let start := least (choices s)
    if start = ∅ then s else withColors near s (start ∪ (s.reference \ near start)) ∅ ∅
  else if (available near s).Nonempty then
    withColors near s (s.first ∪ least (available near s)) ∅ ∅
  else
    let addSecond := pending s ∩ near s.third
    let addThird := pending s ∩ near s.second
    let seed := if addSecond ∪ addThird = ∅ then least (pending s) else ∅
    withColors near s s.first (s.second ∪ addSecond ∪ seed) (s.third ∪ addThird)

private def Invariant {n : ℕ} (near : Marks n → Marks n) (s : State n) : Prop :=
  (s.seen = false → s.tried = ∅) ∧
  (s.tried = Finset.univ → s.seen = true ∧ s.first = ∅ ∧ s.second = ∅ ∧ s.third = ∅) ∧
  ((available near s).Nonempty → s.second = ∅ ∧ s.third = ∅)

private def budget {n : ℕ} (s : State n) : ℕ :=
  if (choices s).Nonempty then ((choices s).card - 1) * (n + 1) + (pending s).card + 1 else 0

private lemma availEmptyColors {n : ℕ} {near : Marks n → Marks n} (hnear : near ∅ = ∅)
    (hn : 0 < n) {s : State n} (h : Invariant near s) (hf : s.first = ∅) :
    s.second = ∅ ∧ s.third = ∅ := by
  apply h.2.2
  simp only [available, hf, hnear, Finset.empty_union, Finset.sdiff_empty]
  exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma choicesEmpty {n : ℕ} (s : State n) : choices s = ∅ ↔ s.tried = Finset.univ :=
  ⟨fun h => Finset.Subset.antisymm (Finset.subset_univ _) (Finset.sdiff_eq_empty_iff_subset.mp h),
    fun h => by simp [choices, h]⟩

private lemma pendingCard {n : ℕ} (s : State n) : (pending s).card ≤ n :=
  Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin n)

private lemma startsBefore {n : ℕ} (hn : 0 < n) (near : Marks n → Marks n) :
    Invariant near (initial n) := by
  refine ⟨fun _ => rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
  intro h
  have hm : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Marks n) := Finset.mem_univ _
  rw [← h] at hm
  simp [initial] at hm

private lemma colorUpdate {n : ℕ} {near : Marks n → Marks n} {s : State n}
    (hinv : Invariant near s) (htry : s.tried ≠ Finset.univ)
    (a b c : Marks n) (hphase : (available near (withColors near s a b c)).Nonempty → b = ∅ ∧ c = ∅) :
    Invariant near (withColors near s a b c) := by
  refine ⟨hinv.1, fun h => (htry h).elim, hphase⟩

private lemma strictPendingBudget {n : ℕ} {s t : State n} (hchoices : (choices s).Nonempty)
    (htried : t.tried = s.tried) (hcard : (pending t).card < (pending s).card) : budget t < budget s := by
  have he : choices t = choices s := by simp [choices, htried]
  simp only [budget, he, ite_eq_left hchoices]
  omega

private lemma strictChoicesBudget {n : ℕ} {s t : State n} (hcomplete : pending s = ∅)
    (hcard : (choices t).card < (choices s).card) : budget t < budget s := by
  have hs : (choices s).Nonempty := Finset.card_pos.mp (by omega)
  by_cases ht : (choices t).Nonempty
  · have htp := Finset.card_pos.mpr ht
    have hc : (choices t).card - 1 < (choices s).card - 1 := by omega
    have hstep : ((choices t).card - 1) * (n + 1) + (n + 1) ≤
        ((choices s).card - 1) * (n + 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hpend := pendingCard t
    simp only [budget, ite_eq_left hs, ite_eq_left ht, hcomplete, Finset.card_empty]
    omega
  · simp [budget, ht, hs, hcomplete]

private lemma complementShrinks {n : ℕ} {s t : Marks n} (hsub : s ⊆ t)
    (extra : ∃ i ∈ t, i ∉ s) : (Finset.univ \ t).card < (Finset.univ \ s).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_def.mpr
  constructor
  · intro i hi
    have hd := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hd.1, fun h => hd.2 (hsub h)⟩
  · intro hrev
    obtain ⟨i, ht, hs⟩ := extra
    exact (Finset.mem_sdiff.mp (hrev (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hs⟩))).2 ht

private lemma givenEmptyFirst {n : ℕ} {near : Marks n → Marks n} (hn : 0 < n)
    (hnear : near ∅ = ∅) {s : State n} (hi : Invariant near s) (he : s.first = ∅) :
    covered s = ∅ ∧ (pending s).Nonempty := by
  obtain ⟨h₂, h₃⟩ := availEmptyColors hnear hn hi he
  have hclear : covered s = ∅ := by simp [covered, he, h₂, h₃]
  refine ⟨hclear, ?_⟩
  exact ⟨⟨0, hn⟩, by simp [pending, hclear]⟩

private lemma progress {n : ℕ} (near : Marks n → Marks n) (hnear : near ∅ = ∅)
    (hn : 0 < n) (s : State n) (hi : Invariant near s) :
    Invariant near (advance near s) ∧ (advance near s = s ∨ budget (advance near s) < budget s) := by
  by_cases ha : s.accepted = true
  · simpa [advance, ha] using hi
  by_cases hfinish : s.tried = Finset.univ
  · obtain ⟨hseen, h₁, h₂, h₃⟩ := hi.2.1 hfinish
    have hp := (givenEmptyFirst hn hnear hi h₁).2.ne_empty
    have ht := (choicesEmpty s).mpr hfinish
    simpa [advance, ha, hp, hseen, h₁, least, ht] using hi
  have hu : (choices s).Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt (choicesEmpty s).mp hfinish)
  by_cases hp : pending s = ∅
  · simp only [advance, ite_eq_right ha, ite_eq_left hp]
    have grow : s.tried ⊆ (reset s).tried := by
      by_cases h : s.seen = true <;> simp [reset, h]
    have extra : ∃ i ∈ (reset s).tried, i ∉ s.tried := by
      by_cases h : s.seen = true
      · obtain ⟨i, hmin⟩ := leastNonempty hu
        have hf : i ∉ s.tried := (Finset.mem_sdiff.mp (leastSubset _ hmin)).2
        exact ⟨i, by simp [reset, h, hmin], hf⟩
      · have hseen : s.seen = false := Bool.eq_false_iff.mpr h
        have htried := hi.1 hseen
        have hne : s.first ≠ ∅ := fun he => (givenEmptyFirst hn hnear hi he).2.ne_empty hp
        obtain ⟨i, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact ⟨i, by simp [reset, h, hf], by simp [htried]⟩
    refine ⟨?_, Or.inr (strictChoicesBudget hp (complementShrinks grow extra))⟩
    by_cases h : s.seen = true <;> simp [Invariant, reset, h]
  · simp only [advance, ite_eq_right ha, ite_eq_right hp]
    by_cases hstart : s.seen = true ∧ s.first = ∅
    · rw [ite_eq_left hstart]
      let start := least (choices s)
      let t := withColors near s (start ∪ (s.reference \ near start)) ∅ ∅
      have hs : start.Nonempty := leastNonempty hu
      change Invariant near (if start = ∅ then s else t) ∧ _
      rw [ite_eq_right hs.ne_empty]
      refine ⟨colorUpdate hi hfinish _ _ _ (fun _ => ⟨rfl, rfl⟩), Or.inr ?_⟩
      apply strictPendingBudget hu (show t.tried = s.tried by rfl)
      have hcover := (givenEmptyFirst hn hnear hi hstart.2).1
      apply complementShrinks (s := covered s) (t := covered t)
      · simp [hcover]
      · obtain ⟨i, hi⟩ := hs
        exact ⟨i, by simp [t, covered, withColors, hi], by simp [hcover]⟩
    · rw [ite_eq_right hstart]
      by_cases hfree : (available near s).Nonempty
      · rw [ite_eq_left hfree]
        let added := least (available near s)
        let t := withColors near s (s.first ∪ added) ∅ ∅
        have hclose : covered s = s.first := by
          obtain ⟨h₂, h₃⟩ := hi.2.2 hfree
          simp [covered, h₂, h₃]
        refine ⟨colorUpdate hi hfinish _ _ _ (fun _ => ⟨rfl, rfl⟩), Or.inr ?_⟩
        change budget t < budget s
        apply strictPendingBudget hu (show t.tried = s.tried by rfl)
        apply complementShrinks (s := covered s) (t := covered t)
        · intro i hi
          rw [hclose] at hi
          change i ∈ s.first ∪ added ∪ ∅ ∪ ∅
          simp [hi]
        · obtain ⟨i, hi⟩ := leastNonempty hfree
          have hav := (Finset.mem_sdiff.mp (leastSubset _ hi)).2
          refine ⟨i, ?_, ?_⟩
          · have hm : i ∈ added := hi
            simp [t, covered, withColors, hm]
          · rw [hclose]
            exact fun hm => hav (Finset.mem_union_left _ hm)
      · rw [ite_eq_right hfree]
        let a := pending s ∩ near s.third
        let b := pending s ∩ near s.second
        let c := if a ∪ b = ∅ then least (pending s) else ∅
        let t := withColors near s s.first (s.second ∪ a ∪ c) (s.third ∪ b)
        change Invariant near t ∧ (t = s ∨ budget t < budget s)
        refine ⟨colorUpdate hi hfinish _ _ _ (fun h => (hfree h).elim), Or.inr ?_⟩
        apply strictPendingBudget hu (show t.tried = s.tried by rfl)
        apply complementShrinks (s := covered s) (t := covered t)
        · intro i hm
          simp only [t, covered, withColors, Finset.mem_union] at hm ⊢
          tauto
        · have next : ∃ i ∈ a ∪ b ∪ c, i ∈ pending s := by
            by_cases hz : a ∪ b = ∅
            · obtain ⟨i, hi⟩ := leastNonempty (Finset.nonempty_iff_ne_empty.mpr hp)
              exact ⟨i, by simpa [c, hz] using hi, leastSubset _ hi⟩
            · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hz
              refine ⟨i, Finset.mem_union_left _ hi, ?_⟩
              rcases Finset.mem_union.mp hi with h | h
              · exact (Finset.mem_inter.mp h).1
              · exact (Finset.mem_inter.mp h).1
          obtain ⟨i, hi, hs⟩ := next
          refine ⟨i, ?_, (Finset.mem_sdiff.mp hs).2⟩
          change i ∈ s.first ∪ (s.second ∪ a ∪ c) ∪ (s.third ∪ b)
          simp only [Finset.mem_union] at hi ⊢
          tauto

private lemma afterBudget {α : Type*} (f : α → α) (inv : α → Prop) (rank : α → ℕ)
    (preserve : ∀ s, inv s → inv (f s))
    (decrease : ∀ s, inv s → f s ≠ s → rank (f s) < rank s) :
    ∀ k s, inv s → rank s ≤ k → f ((f^[k]) s) = (f^[k]) s := by
  intro k
  induction k with
  | zero =>
    intro s hi hk
    change f s = s
    by_contra h
    have := decrease s hi h
    omega
  | succ k ih =>
    intro s hi hk
    by_cases h : f s = s
    · have hsame : ∀ j, (f^[j]) s = s := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => rw [Function.iterate_succ_apply', hj, h]
      simpa only [hsame] using h
    · have hsm := decrease s hi h
      have hf := ih (f s) (preserve s hi) (by omega)
      simpa only [Function.iterate_succ_apply] using hf

private def gateSet {n : ℕ} (p : Prop) [Decidable p] (s : Marks n) : Marks n :=
  if p then s else ∅

private lemma memGateSet {n : ℕ} (p : Prop) [Decidable p] (s : Marks n) (x : Fin n) :
    x ∈ gateSet p s ↔ p ∧ x ∈ s := by
  by_cases h : p <;> simp [gateSet, h]

private def rawStep {n : ℕ} (near : Marks n → Marks n) (s : State n) : State n :=
  let failed := s.accepted = false ∧ pending s = ∅
  let newRef := failed ∧ s.seen = false
  let newTried := failed ∧ s.seen = true
  let start := least (choices s)
  let awake := s.accepted = false ∧ pending s ≠ ∅ ∧ ¬ (s.seen = true ∧ s.first = ∅)
  let doFirst := awake ∧ (available near s).Nonempty
  let doRest := awake ∧ ¬ (available near s).Nonempty
  let resume := s.accepted = false ∧ pending s ≠ ∅ ∧ s.seen = true ∧ s.first = ∅ ∧ start.Nonempty
  let addSecond := pending s ∩ near s.third
  let addThird := pending s ∩ near s.second
  let seed := gateSet (addSecond ∪ addThird = ∅) (least (pending s))
  let base := {s with
    seen := decide (s.seen = true ∨ failed)
    reference := s.reference ∪ gateSet newRef s.first
    tried := s.tried ∪ gateSet newRef s.first ∪ gateSet newTried start }
  withColors near base
    (gateSet (s.accepted = true ∨ doRest ∨ doFirst) s.first ∪
      gateSet doFirst (least (available near s)) ∪ gateSet resume ((s.reference \ near start) ∪ start))
    (gateSet (s.accepted = true ∨ doRest) s.second ∪ gateSet doRest (addSecond ∪ seed))
    (gateSet (s.accepted = true ∨ doRest) s.third ∪ gateSet doRest addThird)

private lemma withColorsSame {n : ℕ} {near : Marks n → Marks n} {s : State n}
    (h : s.accepted = valid near s) : withColors near s s.first s.second s.third = s := by
  change {s with accepted := valid near s} = s
  rw [← h]

private lemma resetValid {n : ℕ} (near : Marks n → Marks n) (hn : 0 < n) (s : State n) :
    valid near (reset s) = false := by
  have cleared : covered (reset s) = ∅ := by by_cases hs : s.seen = true <;> simp [reset, covered, hs]
  have hnonempty : (Finset.univ : Marks n).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp [valid, pending, cleared, hnonempty.ne_empty]

private lemma rawStepCorrect {n : ℕ} (near : Marks n → Marks n) (hnear : near ∅ = ∅) (hn : 0 < n)
    (s : State n) (hi : Invariant near s) (ha : s.accepted = valid near s) :
    rawStep near s = advance near s := by
  by_cases hA : s.accepted = true
  · simpa [rawStep, advance, gateSet, hA, withColors] using withColorsSame ha
  have hFalse : s.accepted = false := Bool.eq_false_iff.mpr hA
  by_cases hFull : pending s = ∅
  · have hr : (reset s).accepted = valid near (reset s) := by
      rw [resetValid near hn s]
      by_cases hs : s.seen = true <;> simp [reset, hs, hFalse]
    have clearF : (reset s).first = ∅ := by by_cases hs : s.seen = true <;> simp [reset, hs]
    have clearS : (reset s).second = ∅ := by by_cases hs : s.seen = true <;> simp [reset, hs]
    have clearT : (reset s).third = ∅ := by by_cases hs : s.seen = true <;> simp [reset, hs]
    have cleared := withColorsSame hr
    rw [clearF, clearS, clearT] at cleared
    by_cases hs : s.seen = true
    · simpa [rawStep, advance, gateSet, hFalse, hFull, hs, reset, withColors] using cleared
    · have hs' := Bool.eq_false_iff.mpr hs
      simpa [rawStep, advance, gateSet, hFalse, hFull, hs', reset, withColors] using cleared
  · by_cases hs : s.seen = true ∧ s.first = ∅
    · by_cases hc : (least (choices s)).Nonempty
      · simp [rawStep, advance, gateSet, hFalse, hFull, hs, hc, hc.ne_empty, withColors,
          Finset.union_comm]
      · have he := Finset.not_nonempty_iff_eq_empty.mp hc
        obtain ⟨h₂, h₃⟩ := availEmptyColors hnear hn hi hs.2
        have same := withColorsSame ha
        rw [hs.2, h₂, h₃] at same
        simpa [rawStep, advance, gateSet, hFalse, hFull, hs, hs.1, hs.2, he, hc, withColors] using same
    · have noResume : ¬ (s.seen = true ∧ s.first = ∅ ∧ (least (choices s)).Nonempty) :=
        fun h => hs ⟨h.1, h.2.1⟩
      by_cases hf : (available near s).Nonempty <;>
        simp [rawStep, advance, gateSet, hFalse, hFull, hs, hf, noResume, withColors, Finset.union_assoc]

private lemma settled {n : ℕ} (near : Marks n → Marks n) (hnear : near ∅ = ∅) (hn : 0 < n) :
    let stop := n * (n + 1)
    advance near ((advance near)^[stop] (initial n)) = (advance near)^[stop] (initial n) := by
  have hu : (Finset.univ : Marks n).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have bound : budget (initial n) ≤ n * (n + 1) := by
    simp only [budget, choices, pending, covered, initial, Finset.sdiff_empty, Finset.empty_union,
      ite_eq_left hu, Finset.card_univ, Fintype.card_fin]
    have he : (n - 1 + 1) * (n + 1) = n * (n + 1) := by rw [show n - 1 + 1 = n by omega]
    rw [Nat.add_mul, Nat.one_mul] at he
    omega
  exact afterBudget (advance near) (Invariant near) budget
    (fun s hs => (progress near hnear hn s hs).1)
    (fun s hs hne => (progress near hnear hn s hs).2.resolve_left hne)
    _ _ (startsBefore hn near) bound

open PEqualNP.UniformTemplate

private def clockTemplate : List Rule := [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119]

private def prevRel {n : ℕ} (s : State n) : ℕ → Rel n
  | 120 => fun _ _ => s.accepted = true
  | 79 => fun _ _ => s.seen = true
  | 83 => fun x _ => x ∈ s.reference
  | 86 => fun x _ => x ∈ s.tried
  | 93 => fun x _ => x ∈ s.first
  | 96 => fun x _ => x ∈ s.second
  | 99 => fun x _ => x ∈ s.third
  | _ => fun _ _ => False

private def relAt {n : ℕ} (m : ℕ) (s : State n) (i : ℕ) : Rel n :=
  relGet (relRound m clockTemplate (prevRel s)) i

private def localIndex (k i : ℕ) : Prop := 0 < i ∧ i ≤ k

private def localScope (k : ℕ) : Rule → Prop
  | .and a b => localIndex k a ∧ localIndex k b
  | .or a b => localIndex k a ∧ localIndex k b
  | .not a => localIndex k a
  | .ex _ a => localIndex k a
  | _ => True

private instance (k : ℕ) (r : Rule) : Decidable (localScope k r) := by
  cases r <;> simp only [localScope, localIndex] <;> infer_instance

set_option maxRecDepth 3000 in
private lemma earlierRules : ∀ i : Fin clockTemplate.length, localScope i.val (clockTemplate.get i) := by
  decide +kernel

private lemma relCong {n m k : ℕ} (prev : ℕ → Rel n) (a b : List (Rel n)) (r : Rule)
    (hr : localScope k r) (h : ∀ i, localIndex k i → relGet a i = relGet b i) :
    relRule m prev a r = relRule m prev b r := by
  cases r <;> try rfl
  case and i j => exact congrArg₂ (fun a b x y => a x y ∧ b x y) (h i hr.1) (h j hr.2)
  case or i j => exact congrArg₂ (fun a b x y => a x y ∨ b x y) (h i hr.1) (h j hr.2)
  case not i => exact congrArg (fun a x y => ¬ a x y) (h i hr)
  case ex i j => simp only [relRule, h j hr]

private def snocRel {n : ℕ} (m : ℕ) (prev : ℕ → Rel n) (cur : List (Rel n)) (r : Rule) : List (Rel n) :=
  cur ++ [relRule m prev cur r]

private lemma snocRelLength {n : ℕ} (m : ℕ) (prev : ℕ → Rel n) (rl : List Rule) (cur : List (Rel n)) :
    (rl.foldl (snocRel m prev) cur).length = cur.length + rl.length := by
  induction rl generalizing cur with
  | nil => simp
  | cons r rl ih => rw [List.foldl_cons, ih]; simp [snocRel]; omega

private lemma snocRelOld {n : ℕ} (m : ℕ) (prev : ℕ → Rel n) (rl : List Rule)
    (cur : List (Rel n)) (i : ℕ) (hi : i < cur.length) :
    (rl.foldl (snocRel m prev) cur).getD i (fun _ _ => False) = cur.getD i (fun _ _ => False) := by
  induction rl generalizing cur with
  | nil => rfl
  | cons r rl ih =>
    rw [List.foldl_cons, ih _ (by simp [snocRel]; omega)]
    exact List.getD_append _ _ _ _ hi

private lemma atRule {n : ℕ} (m : ℕ) (s : State n) (k : ℕ) (hk : k < clockTemplate.length) :
    relAt m s (k + 1) = relRule m (prevRel s) (relRound m clockTemplate (prevRel s)) clockTemplate[k] := by
  let cur := (clockTemplate.take k).foldl (snocRel m (prevRel s)) []
  let r := clockTemplate[k]
  let new := snocRel m (prevRel s) cur r
  have hlen : cur.length = k := by
    simp [cur, snocRelLength, Nat.min_eq_left hk.le]
  have hnew : new.length = k + 1 := by simp [new, snocRel, hlen]
  have unfoldRound : relRound m clockTemplate (prevRel s) =
      (clockTemplate.drop (k + 1)).foldl (snocRel m (prevRel s)) new := by
    change clockTemplate.foldl (snocRel m (prevRel s)) [] = _
    conv_lhs => rw [← List.take_append_drop k clockTemplate, List.foldl_append,
      List.drop_eq_getElem_cons hk, List.foldl_cons]
  have hold (i) (hi : localIndex k i) : relGet cur i = relGet (relRound m clockTemplate (prevRel s)) i := by
    have hil : i - 1 < k := by have := hi.1; have := hi.2; omega
    unfold relGet
    rw [unfoldRound]
    conv_rhs => rw [snocRelOld m (prevRel s) (clockTemplate.drop (k+1)) new (i-1) (by rw [hnew]; omega)]
    exact (List.getD_append _ _ _ _ (by rw [hlen]; exact hil)).symm
  calc
    relAt m s (k + 1) = relRule m (prevRel s) cur r := by
      change (relRound m clockTemplate (prevRel s)).getD (k + 1 - 1) (fun _ _ => False) = _
      simp only [Nat.add_sub_cancel, unfoldRound]
      rw [snocRelOld _ _ _ _ _ (by rw [hnew]; omega)]
      change (cur ++ [_]).getD k (fun _ _ => False) = _
      rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
      simp [hlen]
    _ = _ := relCong _ _ _ r (earlierRules ⟨k, hk⟩) hold

private lemma at1 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 1 x y ↔ (prevRel s 120 x y) := by
  rw [atRule m s 0 (by decide +kernel)]
  exact Iff.rfl

private lemma at2 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 2 x y ↔ (prevRel s 79 x y) := by
  rw [atRule m s 1 (by decide +kernel)]
  exact Iff.rfl

private lemma at3 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 3 x y ↔ (prevRel s 83 x y) := by
  rw [atRule m s 2 (by decide +kernel)]
  exact Iff.rfl

private lemma at4 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 4 x y ↔ (prevRel s 86 x y) := by
  rw [atRule m s 3 (by decide +kernel)]
  exact Iff.rfl

private lemma at5 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 5 x y ↔ (prevRel s 93 x y) := by
  rw [atRule m s 4 (by decide +kernel)]
  exact Iff.rfl

private lemma at6 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 6 x y ↔ (prevRel s 96 x y) := by
  rw [atRule m s 5 (by decide +kernel)]
  exact Iff.rfl

private lemma at7 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 7 x y ↔ (prevRel s 99 x y) := by
  rw [atRule m s 6 (by decide +kernel)]
  exact Iff.rfl

private lemma at8 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 8 x y ↔ (dig n (tuple x y) 1 = dig n (tuple x y) 2) := by
  rw [atRule m s 7 (by decide +kernel)]
  exact Iff.rfl

private lemma at9 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 9 x y ↔ (dig n (tuple x y) 2 < dig n (tuple x y) 1) := by
  rw [atRule m s 8 (by decide +kernel)]
  exact Iff.rfl

private lemma at10 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 10 x y ↔ (adj m (dig n (tuple x y) 1) (dig n (tuple x y) 2) = true) := by
  rw [atRule m s 9 (by decide +kernel)]
  exact Iff.rfl

private lemma at11 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 11 x y ↔ (¬ relAt m s 1 x y) := by
  rw [atRule m s 10 (by decide +kernel)]
  exact Iff.rfl

private lemma at12 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 12 x y ↔ (¬ relAt m s 2 x y) := by
  rw [atRule m s 11 (by decide +kernel)]
  exact Iff.rfl

private lemma at13 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 13 x y ↔ (∃ z : Fin n, relAt m s 5 z y) := by
  rw [atRule m s 12 (by decide +kernel)]
  exact Iff.rfl

private lemma at14 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 14 x y ↔ (relAt m s 5 x y ∨ relAt m s 6 x y) := by
  rw [atRule m s 13 (by decide +kernel)]
  exact Iff.rfl

private lemma at15 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 15 x y ↔ (relAt m s 14 x y ∨ relAt m s 7 x y) := by
  rw [atRule m s 14 (by decide +kernel)]
  exact Iff.rfl

private lemma at16 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 16 x y ↔ (¬ relAt m s 15 x y) := by
  rw [atRule m s 15 (by decide +kernel)]
  exact Iff.rfl

private lemma at17 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 17 x y ↔ (∃ z : Fin n, relAt m s 16 z y) := by
  rw [atRule m s 16 (by decide +kernel)]
  exact Iff.rfl

private lemma at18 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 18 x y ↔ (¬ relAt m s 17 x y) := by
  rw [atRule m s 17 (by decide +kernel)]
  exact Iff.rfl

private lemma at19 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 19 x y ↔ (relAt m s 8 x y ∧ relAt m s 5 x y) := by
  rw [atRule m s 18 (by decide +kernel)]
  exact Iff.rfl

private lemma at20 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 20 x y ↔ (∃ z : Fin n, relAt m s 19 z y) := by
  rw [atRule m s 19 (by decide +kernel)]
  exact Iff.rfl

private lemma at21 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 21 x y ↔ (relAt m s 10 x y ∧ relAt m s 20 x y) := by
  rw [atRule m s 20 (by decide +kernel)]
  exact Iff.rfl

private lemma at22 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 22 x y ↔ (∃ z : Fin n, relAt m s 21 x z) := by
  rw [atRule m s 21 (by decide +kernel)]
  exact Iff.rfl

private lemma at23 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 23 x y ↔ (relAt m s 5 x y ∨ relAt m s 22 x y) := by
  rw [atRule m s 22 (by decide +kernel)]
  exact Iff.rfl

private lemma at24 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 24 x y ↔ (¬ relAt m s 23 x y) := by
  rw [atRule m s 23 (by decide +kernel)]
  exact Iff.rfl

private lemma at25 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 25 x y ↔ (∃ z : Fin n, relAt m s 24 z y) := by
  rw [atRule m s 24 (by decide +kernel)]
  exact Iff.rfl

private lemma at26 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 26 x y ↔ (relAt m s 11 x y ∧ relAt m s 18 x y) := by
  rw [atRule m s 25 (by decide +kernel)]
  exact Iff.rfl

private lemma at27 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 27 x y ↔ (relAt m s 11 x y ∧ relAt m s 17 x y) := by
  rw [atRule m s 26 (by decide +kernel)]
  exact Iff.rfl

private lemma at28 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 28 x y ↔ (relAt m s 12 x y ∨ relAt m s 13 x y) := by
  rw [atRule m s 27 (by decide +kernel)]
  exact Iff.rfl

private lemma at29 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 29 x y ↔ (relAt m s 27 x y ∧ relAt m s 28 x y) := by
  rw [atRule m s 28 (by decide +kernel)]
  exact Iff.rfl

private lemma at30 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 30 x y ↔ (relAt m s 29 x y ∧ relAt m s 25 x y) := by
  rw [atRule m s 29 (by decide +kernel)]
  exact Iff.rfl

private lemma at31 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 31 x y ↔ (¬ relAt m s 25 x y) := by
  rw [atRule m s 30 (by decide +kernel)]
  exact Iff.rfl

private lemma at32 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 32 x y ↔ (relAt m s 29 x y ∧ relAt m s 31 x y) := by
  rw [atRule m s 31 (by decide +kernel)]
  exact Iff.rfl

private lemma at33 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 33 x y ↔ (¬ relAt m s 4 x y) := by
  rw [atRule m s 32 (by decide +kernel)]
  exact Iff.rfl

private lemma at34 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 34 x y ↔ (relAt m s 8 x y ∧ relAt m s 33 x y) := by
  rw [atRule m s 33 (by decide +kernel)]
  exact Iff.rfl

private lemma at35 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 35 x y ↔ (∃ z : Fin n, relAt m s 34 z y) := by
  rw [atRule m s 34 (by decide +kernel)]
  exact Iff.rfl

private lemma at36 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 36 x y ↔ (relAt m s 9 x y ∧ relAt m s 35 x y) := by
  rw [atRule m s 35 (by decide +kernel)]
  exact Iff.rfl

private lemma at37 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 37 x y ↔ (∃ z : Fin n, relAt m s 36 x z) := by
  rw [atRule m s 36 (by decide +kernel)]
  exact Iff.rfl

private lemma at38 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 38 x y ↔ (¬ relAt m s 37 x y) := by
  rw [atRule m s 37 (by decide +kernel)]
  exact Iff.rfl

private lemma at39 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 39 x y ↔ (relAt m s 33 x y ∧ relAt m s 38 x y) := by
  rw [atRule m s 38 (by decide +kernel)]
  exact Iff.rfl

private lemma at40 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 40 x y ↔ (∃ z : Fin n, relAt m s 39 z y) := by
  rw [atRule m s 39 (by decide +kernel)]
  exact Iff.rfl

private lemma at41 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 41 x y ↔ (relAt m s 27 x y ∧ relAt m s 2 x y) := by
  rw [atRule m s 40 (by decide +kernel)]
  exact Iff.rfl

private lemma at42 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 42 x y ↔ (¬ relAt m s 13 x y) := by
  rw [atRule m s 41 (by decide +kernel)]
  exact Iff.rfl

private lemma at43 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 43 x y ↔ (relAt m s 42 x y ∧ relAt m s 40 x y) := by
  rw [atRule m s 42 (by decide +kernel)]
  exact Iff.rfl

private lemma at44 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 44 x y ↔ (relAt m s 41 x y ∧ relAt m s 43 x y) := by
  rw [atRule m s 43 (by decide +kernel)]
  exact Iff.rfl

private lemma at45 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 45 x y ↔ (relAt m s 8 x y ∧ relAt m s 39 x y) := by
  rw [atRule m s 44 (by decide +kernel)]
  exact Iff.rfl

private lemma at46 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 46 x y ↔ (∃ z : Fin n, relAt m s 45 z y) := by
  rw [atRule m s 45 (by decide +kernel)]
  exact Iff.rfl

private lemma at47 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 47 x y ↔ (relAt m s 10 x y ∧ relAt m s 46 x y) := by
  rw [atRule m s 46 (by decide +kernel)]
  exact Iff.rfl

private lemma at48 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 48 x y ↔ (∃ z : Fin n, relAt m s 47 x z) := by
  rw [atRule m s 47 (by decide +kernel)]
  exact Iff.rfl

private lemma at49 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 49 x y ↔ (¬ relAt m s 48 x y) := by
  rw [atRule m s 48 (by decide +kernel)]
  exact Iff.rfl

private lemma at50 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 50 x y ↔ (relAt m s 3 x y ∧ relAt m s 49 x y) := by
  rw [atRule m s 49 (by decide +kernel)]
  exact Iff.rfl

private lemma at51 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 51 x y ↔ (relAt m s 50 x y ∨ relAt m s 39 x y) := by
  rw [atRule m s 50 (by decide +kernel)]
  exact Iff.rfl

private lemma at52 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 52 x y ↔ (relAt m s 8 x y ∧ relAt m s 24 x y) := by
  rw [atRule m s 51 (by decide +kernel)]
  exact Iff.rfl

private lemma at53 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 53 x y ↔ (∃ z : Fin n, relAt m s 52 z y) := by
  rw [atRule m s 52 (by decide +kernel)]
  exact Iff.rfl

private lemma at54 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 54 x y ↔ (relAt m s 9 x y ∧ relAt m s 53 x y) := by
  rw [atRule m s 53 (by decide +kernel)]
  exact Iff.rfl

private lemma at55 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 55 x y ↔ (∃ z : Fin n, relAt m s 54 x z) := by
  rw [atRule m s 54 (by decide +kernel)]
  exact Iff.rfl

private lemma at56 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 56 x y ↔ (¬ relAt m s 55 x y) := by
  rw [atRule m s 55 (by decide +kernel)]
  exact Iff.rfl

private lemma at57 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 57 x y ↔ (relAt m s 24 x y ∧ relAt m s 56 x y) := by
  rw [atRule m s 56 (by decide +kernel)]
  exact Iff.rfl

private lemma at58 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 58 x y ↔ (relAt m s 8 x y ∧ relAt m s 6 x y) := by
  rw [atRule m s 57 (by decide +kernel)]
  exact Iff.rfl

private lemma at59 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 59 x y ↔ (∃ z : Fin n, relAt m s 58 z y) := by
  rw [atRule m s 58 (by decide +kernel)]
  exact Iff.rfl

private lemma at60 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 60 x y ↔ (relAt m s 10 x y ∧ relAt m s 59 x y) := by
  rw [atRule m s 59 (by decide +kernel)]
  exact Iff.rfl

private lemma at61 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 61 x y ↔ (∃ z : Fin n, relAt m s 60 x z) := by
  rw [atRule m s 60 (by decide +kernel)]
  exact Iff.rfl

private lemma at62 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 62 x y ↔ (relAt m s 16 x y ∧ relAt m s 61 x y) := by
  rw [atRule m s 61 (by decide +kernel)]
  exact Iff.rfl

private lemma at63 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 63 x y ↔ (relAt m s 8 x y ∧ relAt m s 7 x y) := by
  rw [atRule m s 62 (by decide +kernel)]
  exact Iff.rfl

private lemma at64 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 64 x y ↔ (∃ z : Fin n, relAt m s 63 z y) := by
  rw [atRule m s 63 (by decide +kernel)]
  exact Iff.rfl

private lemma at65 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 65 x y ↔ (relAt m s 10 x y ∧ relAt m s 64 x y) := by
  rw [atRule m s 64 (by decide +kernel)]
  exact Iff.rfl

private lemma at66 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 66 x y ↔ (∃ z : Fin n, relAt m s 65 x z) := by
  rw [atRule m s 65 (by decide +kernel)]
  exact Iff.rfl

private lemma at67 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 67 x y ↔ (relAt m s 16 x y ∧ relAt m s 66 x y) := by
  rw [atRule m s 66 (by decide +kernel)]
  exact Iff.rfl

private lemma at68 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 68 x y ↔ (relAt m s 62 x y ∨ relAt m s 67 x y) := by
  rw [atRule m s 67 (by decide +kernel)]
  exact Iff.rfl

private lemma at69 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 69 x y ↔ (∃ z : Fin n, relAt m s 68 z y) := by
  rw [atRule m s 68 (by decide +kernel)]
  exact Iff.rfl

private lemma at70 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 70 x y ↔ (¬ relAt m s 69 x y) := by
  rw [atRule m s 69 (by decide +kernel)]
  exact Iff.rfl

private lemma at71 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 71 x y ↔ (relAt m s 8 x y ∧ relAt m s 16 x y) := by
  rw [atRule m s 70 (by decide +kernel)]
  exact Iff.rfl

private lemma at72 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 72 x y ↔ (∃ z : Fin n, relAt m s 71 z y) := by
  rw [atRule m s 71 (by decide +kernel)]
  exact Iff.rfl

private lemma at73 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 73 x y ↔ (relAt m s 9 x y ∧ relAt m s 72 x y) := by
  rw [atRule m s 72 (by decide +kernel)]
  exact Iff.rfl

private lemma at74 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 74 x y ↔ (∃ z : Fin n, relAt m s 73 x z) := by
  rw [atRule m s 73 (by decide +kernel)]
  exact Iff.rfl

private lemma at75 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 75 x y ↔ (¬ relAt m s 74 x y) := by
  rw [atRule m s 74 (by decide +kernel)]
  exact Iff.rfl

private lemma at76 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 76 x y ↔ (relAt m s 16 x y ∧ relAt m s 75 x y) := by
  rw [atRule m s 75 (by decide +kernel)]
  exact Iff.rfl

private lemma at77 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 77 x y ↔ (relAt m s 70 x y ∧ relAt m s 76 x y) := by
  rw [atRule m s 76 (by decide +kernel)]
  exact Iff.rfl

private lemma at78 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 78 x y ↔ (relAt m s 67 x y ∨ relAt m s 77 x y) := by
  rw [atRule m s 77 (by decide +kernel)]
  exact Iff.rfl

private lemma at79 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 79 x y ↔ (relAt m s 2 x y ∨ relAt m s 26 x y) := by
  rw [atRule m s 78 (by decide +kernel)]
  exact Iff.rfl

private lemma at80 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 80 x y ↔ (relAt m s 26 x y ∧ relAt m s 12 x y) := by
  rw [atRule m s 79 (by decide +kernel)]
  exact Iff.rfl

private lemma at81 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 81 x y ↔ (relAt m s 26 x y ∧ relAt m s 2 x y) := by
  rw [atRule m s 80 (by decide +kernel)]
  exact Iff.rfl

private lemma at82 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 82 x y ↔ (relAt m s 80 x y ∧ relAt m s 5 x y) := by
  rw [atRule m s 81 (by decide +kernel)]
  exact Iff.rfl

private lemma at83 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 83 x y ↔ (relAt m s 3 x y ∨ relAt m s 82 x y) := by
  rw [atRule m s 82 (by decide +kernel)]
  exact Iff.rfl

private lemma at84 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 84 x y ↔ (relAt m s 81 x y ∧ relAt m s 39 x y) := by
  rw [atRule m s 83 (by decide +kernel)]
  exact Iff.rfl

private lemma at85 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 85 x y ↔ (relAt m s 82 x y ∨ relAt m s 84 x y) := by
  rw [atRule m s 84 (by decide +kernel)]
  exact Iff.rfl

private lemma at86 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 86 x y ↔ (relAt m s 4 x y ∨ relAt m s 85 x y) := by
  rw [atRule m s 85 (by decide +kernel)]
  exact Iff.rfl

private lemma at87 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 87 x y ↔ (relAt m s 1 x y ∨ relAt m s 32 x y) := by
  rw [atRule m s 86 (by decide +kernel)]
  exact Iff.rfl

private lemma at88 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 88 x y ↔ (relAt m s 87 x y ∨ relAt m s 30 x y) := by
  rw [atRule m s 87 (by decide +kernel)]
  exact Iff.rfl

private lemma at89 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 89 x y ↔ (relAt m s 88 x y ∧ relAt m s 5 x y) := by
  rw [atRule m s 88 (by decide +kernel)]
  exact Iff.rfl

private lemma at90 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 90 x y ↔ (relAt m s 30 x y ∧ relAt m s 57 x y) := by
  rw [atRule m s 89 (by decide +kernel)]
  exact Iff.rfl

private lemma at91 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 91 x y ↔ (relAt m s 44 x y ∧ relAt m s 51 x y) := by
  rw [atRule m s 90 (by decide +kernel)]
  exact Iff.rfl

private lemma at92 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 92 x y ↔ (relAt m s 90 x y ∨ relAt m s 91 x y) := by
  rw [atRule m s 91 (by decide +kernel)]
  exact Iff.rfl

private lemma at93 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 93 x y ↔ (relAt m s 89 x y ∨ relAt m s 92 x y) := by
  rw [atRule m s 92 (by decide +kernel)]
  exact Iff.rfl

private lemma at94 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 94 x y ↔ (relAt m s 87 x y ∧ relAt m s 6 x y) := by
  rw [atRule m s 93 (by decide +kernel)]
  exact Iff.rfl

private lemma at95 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 95 x y ↔ (relAt m s 32 x y ∧ relAt m s 78 x y) := by
  rw [atRule m s 94 (by decide +kernel)]
  exact Iff.rfl

private lemma at96 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 96 x y ↔ (relAt m s 94 x y ∨ relAt m s 95 x y) := by
  rw [atRule m s 95 (by decide +kernel)]
  exact Iff.rfl

private lemma at97 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 97 x y ↔ (relAt m s 87 x y ∧ relAt m s 7 x y) := by
  rw [atRule m s 96 (by decide +kernel)]
  exact Iff.rfl

private lemma at98 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 98 x y ↔ (relAt m s 32 x y ∧ relAt m s 62 x y) := by
  rw [atRule m s 97 (by decide +kernel)]
  exact Iff.rfl

private lemma at99 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 99 x y ↔ (relAt m s 97 x y ∨ relAt m s 98 x y) := by
  rw [atRule m s 98 (by decide +kernel)]
  exact Iff.rfl

private lemma at100 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 100 x y ↔ (relAt m s 93 x y ∨ relAt m s 96 x y) := by
  rw [atRule m s 99 (by decide +kernel)]
  exact Iff.rfl

private lemma at101 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 101 x y ↔ (relAt m s 100 x y ∨ relAt m s 99 x y) := by
  rw [atRule m s 100 (by decide +kernel)]
  exact Iff.rfl

private lemma at102 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 102 x y ↔ (¬ relAt m s 101 x y) := by
  rw [atRule m s 101 (by decide +kernel)]
  exact Iff.rfl

private lemma at103 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 103 x y ↔ (∃ z : Fin n, relAt m s 102 z y) := by
  rw [atRule m s 102 (by decide +kernel)]
  exact Iff.rfl

private lemma at104 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 104 x y ↔ (¬ relAt m s 103 x y) := by
  rw [atRule m s 103 (by decide +kernel)]
  exact Iff.rfl

private lemma at105 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 105 x y ↔ (relAt m s 8 x y ∧ relAt m s 93 x y) := by
  rw [atRule m s 104 (by decide +kernel)]
  exact Iff.rfl

private lemma at106 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 106 x y ↔ (∃ z : Fin n, relAt m s 105 z y) := by
  rw [atRule m s 105 (by decide +kernel)]
  exact Iff.rfl

private lemma at107 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 107 x y ↔ (relAt m s 93 x y ∧ relAt m s 106 x y) := by
  rw [atRule m s 106 (by decide +kernel)]
  exact Iff.rfl

private lemma at108 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 108 x y ↔ (relAt m s 8 x y ∧ relAt m s 96 x y) := by
  rw [atRule m s 107 (by decide +kernel)]
  exact Iff.rfl

private lemma at109 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 109 x y ↔ (∃ z : Fin n, relAt m s 108 z y) := by
  rw [atRule m s 108 (by decide +kernel)]
  exact Iff.rfl

private lemma at110 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 110 x y ↔ (relAt m s 96 x y ∧ relAt m s 109 x y) := by
  rw [atRule m s 109 (by decide +kernel)]
  exact Iff.rfl

private lemma at111 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 111 x y ↔ (relAt m s 107 x y ∨ relAt m s 110 x y) := by
  rw [atRule m s 110 (by decide +kernel)]
  exact Iff.rfl

private lemma at112 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 112 x y ↔ (relAt m s 8 x y ∧ relAt m s 99 x y) := by
  rw [atRule m s 111 (by decide +kernel)]
  exact Iff.rfl

private lemma at113 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 113 x y ↔ (∃ z : Fin n, relAt m s 112 z y) := by
  rw [atRule m s 112 (by decide +kernel)]
  exact Iff.rfl

private lemma at114 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 114 x y ↔ (relAt m s 99 x y ∧ relAt m s 113 x y) := by
  rw [atRule m s 113 (by decide +kernel)]
  exact Iff.rfl

private lemma at115 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 115 x y ↔ (relAt m s 111 x y ∨ relAt m s 114 x y) := by
  rw [atRule m s 114 (by decide +kernel)]
  exact Iff.rfl

private lemma at116 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 116 x y ↔ (relAt m s 10 x y ∧ relAt m s 115 x y) := by
  rw [atRule m s 115 (by decide +kernel)]
  exact Iff.rfl

private lemma at117 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 117 x y ↔ (∃ z : Fin n, relAt m s 116 z y) := by
  rw [atRule m s 116 (by decide +kernel)]
  exact Iff.rfl

private lemma at118 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 118 x y ↔ (∃ z : Fin n, relAt m s 117 x z) := by
  rw [atRule m s 117 (by decide +kernel)]
  exact Iff.rfl

private lemma at119 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 119 x y ↔ (¬ relAt m s 118 x y) := by
  rw [atRule m s 118 (by decide +kernel)]
  exact Iff.rfl

private lemma at120 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 120 x y ↔ (relAt m s 104 x y ∧ relAt m s 119 x y) := by
  rw [atRule m s 119 (by decide +kernel)]
  exact Iff.rfl

private def edge {n : ℕ} (m : ℕ) (x y : Fin n) : Prop := adj m x.val y.val = true

private def neighbors {n : ℕ} (m : ℕ) (s : Marks n) : Marks n :=
  Finset.univ.filter fun x => (s.filter (fun y => adj m x.val y.val = true)).Nonempty

private lemma memNeighbors {n : ℕ} (m : ℕ) (s : Marks n) (x : Fin n) :
    x ∈ neighbors m s ↔ ∃ y, edge m x y ∧ y ∈ s := by
  simp [neighbors, edge, Finset.Nonempty, and_comm]

private lemma neighborsEmpty {n : ℕ} (m : ℕ) : neighbors (n := n) m ∅ = ∅ := by
  simp [neighbors]

private lemma leastTest {n : ℕ} (s : Marks n) (x : Fin n) :
    x ∈ least s ↔ x ∈ s ∧ ¬ ∃ y, y < x ∧ y ∈ s := by
  simp only [least, Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, hys⟩
    exact (not_lt_of_ge (h y hys)) hy
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy => le_of_not_gt (fun hlt => h ⟨y, hlt, hy⟩)⟩

private lemma in13 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 13 x y ↔ s.first.Nonempty := by
  simp only [at13, at5, prevRel, Finset.Nonempty]

private lemma in16 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 16 x y ↔ x ∈ pending s := by
  simp [at16, at15, at14, at5, at6, at7, prevRel, pending, covered, and_assoc]

private lemma in17 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 17 x y ↔ (pending s).Nonempty := by
  simp only [at17, in16, Finset.Nonempty]

private lemma in24 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 24 x y ↔ x ∈ available (neighbors m) s := by
  simp [at24, at23, at5, at22, at21, at10, at20, at19, at8, prevRel, digFirst, digSecond hn,
    available, memNeighbors, edge, Fin.val_inj]

private lemma in25 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 25 x y ↔ (available (neighbors m) s).Nonempty := by
  simp only [at25, in24 hn, Finset.Nonempty]

private lemma in26 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 26 x y ↔ s.accepted = false ∧ pending s = ∅ := by
  simp [at26, at11, at1, prevRel, at18, in17, Finset.not_nonempty_iff_eq_empty]

private lemma in27 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 27 x y ↔ s.accepted = false ∧ pending s ≠ ∅ := by
  simp [at27, at11, at1, prevRel, in17, Finset.nonempty_iff_ne_empty]

private lemma in29 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 29 x y ↔
      s.accepted = false ∧ pending s ≠ ∅ ∧ ¬ (s.seen = true ∧ s.first = ∅) := by
  cases h : s.seen <;>
    simp [at29, in27, at28, at12, at2, prevRel, in13, Finset.nonempty_iff_ne_empty, and_assoc, h]

private lemma in39 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 39 x y ↔ x ∈ least (choices s) := by
  simp [at39, at33, at4, prevRel, at38, at37, at36, at9, at35, at34, at8,
    digFirst, digSecond hn, Fin.val_inj, leastTest, choices]

private lemma in44 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 44 x y ↔
      s.accepted = false ∧ pending s ≠ ∅ ∧ s.seen = true ∧ s.first = ∅ ∧ (least (choices s)).Nonempty := by
  have start : relAt m s 40 x y ↔ (least (choices s)).Nonempty := by
    simp only [at40, in39 hn, Finset.Nonempty]
  simp [at44, at41, in27, at2, prevRel, at43, at42, in13, start,
    Finset.not_nonempty_iff_eq_empty, and_assoc]

private lemma in49 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 49 x y ↔ x ∉ neighbors m (least (choices s)) := by
  simp [at49, at48, at47, at10, at46, at45, at8, in39 hn, digFirst, digSecond hn,
    Fin.val_inj, memNeighbors, edge]

private lemma in57 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 57 x y ↔ x ∈ least (available (neighbors m) s) := by
  simp [at57, in24 hn, at56, at55, at54, at9, at53, at52, at8, digFirst, digSecond hn, Fin.val_inj,
    leastTest]

private lemma in62 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 62 x y ↔ x ∈ pending s ∩ neighbors m s.second := by
  simp [at62, in16, at61, at60, at10, at59, at58, at8, at6, prevRel, digFirst, digSecond hn,
    Fin.val_inj, memNeighbors, edge]

private lemma in67 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 67 x y ↔ x ∈ pending s ∩ neighbors m s.third := by
  simp [at67, in16, at66, at65, at10, at64, at63, at8, at7, prevRel, digFirst, digSecond hn,
    Fin.val_inj, memNeighbors, edge]

private lemma in70 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 70 x y ↔ (pending s ∩ neighbors m s.third) ∪ (pending s ∩ neighbors m s.second) = ∅ := by
  simp only [at70, at69, at68, in62 hn, in67 hn, ← Finset.mem_union]
  change (¬ (pending s ∩ neighbors m s.second ∪ (pending s ∩ neighbors m s.third)).Nonempty) ↔ _
  rw [Finset.not_nonempty_iff_eq_empty, Finset.union_comm]

private lemma in76 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 76 x y ↔ x ∈ least (pending s) := by
  simp [at76, in16, at75, at74, at73, at9, at72, at71, at8, digFirst, digSecond hn,
    Fin.val_inj, leastTest]

private lemma result79 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 79 x y ↔ (rawStep (neighbors m) s).seen = true := by
  simp [at79, at2, prevRel, in26, rawStep, withColors]

private lemma result83 {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 83 x y ↔ x ∈ (rawStep (neighbors m) s).reference := by
  simp [at83, at3, prevRel, at82, at80, in26, at12, at2, at5, rawStep, withColors, memGateSet,
    and_assoc]

private lemma result86 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 86 x y ↔ x ∈ (rawStep (neighbors m) s).tried := by
  simp [at86, at4, prevRel, at85, at82, at80, in26, at12, at2, at5, at84, at81, in39 hn,
    rawStep, withColors, memGateSet, and_assoc]

private lemma result93 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 93 x y ↔ x ∈ (rawStep (neighbors m) s).first := by
  simp [at93, at89, at88, at87, at1, prevRel, at32, at31, at30, in29, in25 hn, at5, at92, at90,
    in57 hn, at91, in44 hn, at51, at50, at3, in49 hn, in39 hn, rawStep, withColors, memGateSet,
    and_assoc, or_assoc]

private lemma result96 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 96 x y ↔ x ∈ (rawStep (neighbors m) s).second := by
  simp [at96, at94, at87, at1, prevRel, at32, at31, in29, in25 hn, at6, at95, at78,
    in67 hn, at77, in70 hn, in76 hn, rawStep, withColors, memGateSet, and_assoc]

private lemma result99 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 99 x y ↔ x ∈ (rawStep (neighbors m) s).third := by
  simp [at99, at97, at87, at1, prevRel, at32, at31, in29, in25 hn, at7, at98, in62 hn,
    rawStep, withColors, memGateSet, and_assoc]

private lemma coversAll {n : ℕ} (s : State n) : pending s = ∅ ↔ ∀ x, x ∈ covered s := by
  unfold pending
  rw [Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h x => h (Finset.mem_univ x), fun h x _ => h x⟩

private lemma monochrome {n : ℕ} (m : ℕ) (s : State n) :
    (¬ ∃ y x : Fin n, edge m x y ∧ ((x ∈ s.first ∧ y ∈ s.first) ∨
      (x ∈ s.second ∧ y ∈ s.second) ∨ (x ∈ s.third ∧ y ∈ s.third))) ↔
    Disjoint s.first (neighbors m s.first) ∧ Disjoint s.second (neighbors m s.second) ∧
      Disjoint s.third (neighbors m s.third) := by
  simp only [Finset.disjoint_left, memNeighbors]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro x hx ⟨y, he, hy⟩
      exact h ⟨y, x, he, Or.inl ⟨hx, hy⟩⟩
    · rintro x hx ⟨y, he, hy⟩
      exact h ⟨y, x, he, Or.inr (Or.inl ⟨hx, hy⟩)⟩
    · rintro x hx ⟨y, he, hy⟩
      exact h ⟨y, x, he, Or.inr (Or.inr ⟨hx, hy⟩)⟩
  · rintro ⟨hf, hs, ht⟩ ⟨y, x, he, hc⟩
    rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hf hx ⟨y, he, hy⟩
    · exact hs hx ⟨y, he, hy⟩
    · exact ht hx ⟨y, he, hy⟩

private lemma result120 {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (x y : Fin n) :
    relAt m s 120 x y ↔ (rawStep (neighbors m) s).accepted = true := by
  let t := rawStep (neighbors m) s
  have coverage : relAt m s 104 x y ↔ pending t = ∅ := by
    rw [coversAll]
    simp only [at104, at103, at102, at101, at100, result93 hn, result96 hn, result99 hn,
      t, covered, Finset.mem_union, not_exists, not_not]
  have proper : relAt m s 119 x y ↔
      Disjoint t.first (neighbors m t.first) ∧ Disjoint t.second (neighbors m t.second) ∧
        Disjoint t.third (neighbors m t.third) := by
    rw [← monochrome]
    simp [at119, at118, at117, at116, at10, at115, at111, at107, at106, at105, at110, at109,
      at108, at114, at113, at112, at8, result93 hn, result96 hn, result99 hn,
      digFirst, digSecond hn, Fin.val_inj, t, edge, or_assoc]
  rw [at120, coverage, proper]
  change _ ↔ valid (neighbors m) t = true
  simp only [valid, decide_eq_true_eq]

private def feedback : List ℕ := [120, 79, 83, 86, 93, 96, 99]

private def prevIndex : Rule → Option ℕ
  | .prev i => some i
  | _ => none

private lemma prevIndices : clockTemplate.filterMap prevIndex = feedback := by decide +kernel

private lemma hasPrev {i : ℕ} (h : Rule.prev i ∈ clockTemplate) : i ∈ feedback := by
  rw [← prevIndices, List.mem_filterMap]
  exact ⟨Rule.prev i, h, rfl⟩

private def scopeCheck : Rule → Bool
  | .ex a _ => (a == 1) || (a == 2)
  | _ => true

private lemma allScopes : clockTemplate.all scopeCheck = true := by decide +kernel

private lemma knownScope (r : Rule) (h : r ∈ clockTemplate) : ScopeOK r := by
  have hgood := List.all_eq_true.mp allScopes r h
  cases r <;> try trivial
  simpa [ScopeOK, scopeCheck] using hgood

private lemma clockLength : clockTemplate.length = 120 := by decide +kernel

private def Realizes {n : ℕ} (raw : List ℕ) (s : State n) : Prop :=
  ∀ i ∈ feedback, WireRel (prevRel s i) (getRel raw i)

private def rawInitial : List ℕ := clockTemplate.map fun _ => 0

private lemma zeroRead (i : ℕ) : getRel rawInitial i = 0 := by
  simp only [getRel, rawInitial, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases clockTemplate[i - 1]? <;> rfl

private lemma startRealizes (n : ℕ) : Realizes rawInitial (initial n) := by
  intro i hi
  rw [zeroRead]
  refine ⟨Nat.two_pow_pos _, ?_⟩
  intro x y
  simp only [feedback, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [prevRel, initial]

private lemma validStart {n : ℕ} (hn : 0 < n) (near : Marks n → Marks n) :
    (initial n).accepted = valid near (initial n) := by
  have hnonempty : (Finset.univ : Marks n).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp [initial, valid, pending, covered, hnonempty.ne_empty]

private lemma computedFeedback {n : ℕ} (hn : 0 < n) (m : ℕ) (s : State n) (i : ℕ)
    (hi : i ∈ feedback) : relGet (relRound m clockTemplate (prevRel s)) i =
        prevRel (rawStep (neighbors m) s) i := by
  funext x y
  apply propext
  change relAt m s i x y ↔ prevRel (rawStep (neighbors m) s) i x y
  simp only [feedback, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result120 hn m s x y
  · exact result79 m s x y
  · exact result83 m s x y
  · exact result86 hn m s x y
  · exact result93 hn m s x y
  · exact result96 hn m s x y
  · exact result99 hn m s x y

private lemma oneRound {n : ℕ} (hn : 0 < n) (m : ℕ) (raw : List ℕ) (s : State n)
    (h : Realizes raw s) :
    Realizes (PEqualNP.UniformTemplate.round n 2 m clockTemplate raw) (rawStep (neighbors m) s) := by
  intro i hi
  have correct := roundSound (m := m) hn clockTemplate raw (prevRel s) knownScope
    (fun j hj => h j (hasPrev hj))
  rw [← computedFeedback hn m s i hi]
  exact correct.rels i

private lemma sameRound (n m : ℕ) (rs : List Rule) (raw₁ raw₂ : List ℕ)
    (hPrev : ∀ i, Rule.prev i ∈ rs → getRel raw₁ i = getRel raw₂ i) :
    PEqualNP.UniformTemplate.round n 2 m rs raw₁ = PEqualNP.UniformTemplate.round n 2 m rs raw₂ := by
  unfold PEqualNP.UniformTemplate.round
  suffices core : ∀ cur : List ℕ,
      rs.foldl (fun prev r => prev ++ [evalRule n 2 m raw₁ prev r]) cur =
        rs.foldl (fun prev r => prev ++ [evalRule n 2 m raw₂ prev r]) cur from core []
  induction rs with
  | nil => intro cur; rfl
  | cons r rs ih =>
    intro cur
    simp only [List.foldl_cons]
    have eq : evalRule n 2 m raw₁ cur r = evalRule n 2 m raw₂ cur r := by
      cases r <;> try rfl
      exact hPrev _ (by simp)
    rw [eq]
    exact ih (fun i hi => hPrev i (List.mem_cons_of_mem _ hi)) _

private def rawTrace (n m t : ℕ) : List ℕ := iter n 2 m clockTemplate t rawInitial

private lemma iterNext (n m : ℕ) (rs : List Rule) (t : ℕ) (start : List ℕ) :
    iter n 2 m rs (t+1) start = PEqualNP.UniformTemplate.round n 2 m rs (iter n 2 m rs t start) := by
  induction t generalizing start with
  | zero => rfl
  | succ t ih => exact ih _

private lemma rawTraceNext (n m t : ℕ) : rawTrace n m (t + 1) =
    PEqualNP.UniformTemplate.round n 2 m clockTemplate (rawTrace n m t) :=
  iterNext n m clockTemplate t rawInitial

private def abstractTrace (n m t : ℕ) : State n := ((advance (neighbors m))^[t]) (initial n)

private lemma simulate {n : ℕ} (hn : 0 < n) (m : ℕ) (t : ℕ) :
    let s := abstractTrace n m t
    Realizes (rawTrace n m t) s ∧ Invariant (neighbors m) s ∧ s.accepted = valid (neighbors m) s := by
  induction t with
  | zero => exact ⟨startRealizes n, startsBefore hn _, validStart hn _⟩
  | succ t ih =>
    obtain ⟨hw, hf, ha⟩ := ih
    have he := rawStepCorrect (neighbors m) (neighborsEmpty m) hn (abstractTrace n m t) hf ha
    have hs : abstractTrace n m (t + 1) = advance (neighbors m) (abstractTrace n m t) := by
      simp only [abstractTrace, Function.iterate_succ_apply']
    change Realizes (rawTrace n m (t + 1)) (abstractTrace n m (t + 1)) ∧ _
    rw [rawTraceNext, hs]
    refine ⟨?_, (progress (neighbors m) (neighborsEmpty m) hn _ hf).1, ?_⟩
    · rw [← he]
      exact oneRound hn m _ _ hw
    · rw [← he]
      rfl

private lemma abstractFixed {n : ℕ} (hn : 0 < n) (m t : ℕ) (ht : n * (n+1) ≤ t) :
    abstractTrace n m t = abstractTrace n m (n * (n+1)) := by
  let k := n * (n+1)
  let f := advance (neighbors (n := n) m)
  have hf : f (abstractTrace n m k) = abstractTrace n m k := settled (neighbors m) (neighborsEmpty m) hn
  have he : ∀ p : ℕ, (f^[p]) (abstractTrace n m k) = abstractTrace n m k := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih => rw [Function.iterate_succ_apply', ih, hf]
  change k ≤ t at ht
  change (f^[t]) (initial n) = abstractTrace n m k
  rw [show t = t - k + k by omega, Function.iterate_add_apply]
  exact he (t-k)

private lemma matchedFeedback {n : ℕ} (hn : 0 < n) (m t : ℕ) (ht : n * (n+1) ≤ t)
    (i : ℕ) (hi : i ∈ feedback) :
    getRel (rawTrace n m t) i = getRel (rawTrace n m (n * (n+1))) i := by
  have h := (simulate hn m t).1 i hi
  rw [abstractFixed hn m t ht] at h
  exact equalWire hn h ((simulate hn m (n * (n+1))).1 i hi)

private def acceptedRaw (n m t : ℕ) : Bool :=
  getRel (rawTrace n m t) clockTemplate.length == 2 ^ (n ^ 2) - 1

private lemma acceptanceFixed {n : ℕ} (hn : 0 < n) (m t : ℕ) (ht : n * (n+1) ≤ t) :
    acceptedRaw n m t = acceptedRaw n m (n * (n+1)) := by
  unfold acceptedRaw
  rw [clockLength, matchedFeedback hn m t ht 120 (by simp [feedback])]

private lemma officialEnough {n : ℕ} (hn : 0 < n) : n * (n+1) ≤ 120 * n ^ 2 := by
  calc
    n * (n+1) ≤ n * (2*n) := Nat.mul_le_mul_left n (by omega)
    _ = 2 * n^2 := by ring
    _ ≤ 120 * n^2 := Nat.mul_le_mul_right _ (by decide)

private lemma fullResult (n m : ℕ) (hn : 0 < n) :
    let cutoff := n * (n+1)
    (∀ t, cutoff+1 ≤ t → rawTrace n m t = rawTrace n m (cutoff+1)) ∧
    (∀ t, cutoff ≤ t → acceptedRaw n m t = acceptedRaw n m cutoff) ∧
    acceptedRaw n m cutoff = acceptedRaw n m (120 * n^2) ∧
    acceptedRaw n m cutoff = answer n 2 m clockTemplate := by
  refine ⟨?_, acceptanceFixed hn m, (acceptanceFixed hn m _ (officialEnough hn)).symm, ?_⟩
  · intro t ht
    cases t with
    | zero => omega
    | succ t =>
      simp only [rawTraceNext]
      apply sameRound
      exact fun i hi => matchedFeedback hn m t (by omega) i (hasPrev hi)
  · unfold answer
    rw [clockLength]
    exact (acceptanceFixed hn m _ (officialEnough hn)).symm

end PEqualNP.Outside.L_lib_16319_aux

open PEqualNP.Outside.L_lib_16319_aux in
theorem PEqualNP.Outside.L_lib_16319 :
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119];
∀ n m : Nat, 1 ≤ n →
  let cutoff := n * (n + 1)
  let state := fun t : Nat =>
    PEqualNP.UniformTemplate.iter n 2 m T t (T.map fun _ => 0)
  let accepts := fun t : Nat =>
    PEqualNP.UniformTemplate.getRel (state t) T.length == 2 ^ (n ^ 2) - 1
  (∀ t : Nat, cutoff + 1 ≤ t → state t = state (cutoff + 1)) ∧
  (∀ t : Nat, cutoff ≤ t → accepts t = accepts cutoff) ∧
  accepts cutoff = accepts (120 * n ^ 2) ∧
  accepts cutoff = PEqualNP.UniformTemplate.answer n 2 m T := by
  intro T n m hn
  exact fullResult n m hn
