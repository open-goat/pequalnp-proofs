import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30822_aux

def baseArcs : List (List ℕ) := [[9, 10], [2, 11], [3, 4], [4, 5], [12, 13], [14, 15], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3], [5, 6, 13], [5, 6], [6, 7, 15, 16], [6, 7, 16], [6, 7], [7, 8], [0, 8]]
abbrev Requirement := ℕ × List ℕ
abbrev Certificate := List ℕ × List ℕ × List Requirement

def domains : List Requirement := [(3, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (4, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18]), (7, [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (11, [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18]), (16, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18]), (17, [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18]), (18, [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17])]

def certificates : List Certificate := [
  ([0, 2, 4, 5, 7, 9, 12, 15, 18], [1, 3, 6, 8, 10, 11, 13, 14, 16, 17], [(3, [1, 6, 8, 10, 11, 13, 14, 16, 17])]),
  ([0, 2, 4, 6, 8, 9, 12, 17, 18], [1, 3, 5, 7, 10, 11, 13, 14, 15, 16], [(7, [1, 3, 5, 10, 11, 13, 14, 15, 16])]),
  ([0, 2, 3, 5, 7, 9, 14, 18], [1, 4, 6, 8, 10, 11, 12, 13, 15, 16, 17], [(11, [1, 4, 6, 8, 10, 12, 13, 15, 16, 17])]),
  ([0, 2, 4, 6, 7, 9, 12, 18], [1, 3, 5, 8, 10, 11, 13, 14, 15, 16, 17], [(16, [1, 3, 5, 8, 10, 11, 13, 14, 15, 17])]),
  ([0, 2, 4, 6, 9, 10, 12, 15, 16, 17, 18], [1, 3, 5, 7, 8, 11, 13, 14], [(17, [0, 2, 4, 6, 9, 10, 12, 15, 16, 18])]),
  ([0, 2, 4, 6, 8, 9, 12, 17], [1, 3, 5, 7, 10, 11, 13, 14, 15, 16, 18], [(18, [1, 3, 5, 7, 10, 11, 13, 14, 15, 16])]),
  ([0, 2, 4, 6, 8, 10, 12, 16, 17], [1, 3, 5, 7, 9, 11, 13, 14, 15, 18], [(18, [1, 3, 5, 7, 9, 11, 13, 14, 15])]),
  ([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 17, 18], [5, 12, 13, 14, 15, 16], [(4, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 17, 18]), (16, [5, 12, 13, 14, 15])]),
  ([0, 2, 4, 6, 7, 9, 10, 12, 17], [1, 3, 5, 8, 11, 13, 14, 15, 16, 18], [(7, [0, 2, 4, 6, 9, 10, 12, 17]), (16, [1, 3, 5, 8, 11, 13, 14, 15, 18])]),
  ([0, 1, 8, 9, 11], [2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18], [(11, [0, 1, 8, 9]), (18, [2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17])]),
  ([0, 2, 3, 7, 8, 9, 10, 15, 18], [1, 4, 5, 6, 11, 12, 13, 14, 16, 17], [(3, [0, 2, 7, 8, 9, 10, 15, 18]), (11, [1, 4, 5, 6, 12, 13, 14, 16, 17]), (17, [1, 4, 5, 6, 11, 12, 13, 14, 16])]),
  ([0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15, 16], [4, 6, 7, 12, 13, 17, 18], [(16, [0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15]), (18, [4, 6, 7, 12, 13, 17])]),
  ([0, 1, 3, 5, 8, 9, 11, 12, 14, 16], [2, 4, 6, 7, 10, 13, 15, 17, 18], [(16, [0, 1, 3, 5, 8, 9, 11, 12, 14]), (18, [2, 4, 6, 7, 10, 13, 15, 17])]),
  ([0, 2, 3, 4, 5, 9, 10, 12, 14, 15, 16], [1, 6, 7, 8, 11, 13, 17, 18], [(16, [0, 2, 3, 4, 5, 9, 10, 12, 14, 15]), (11, [1, 6, 7, 8, 13, 17, 18])]),
  ([0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 17, 18], [2, 4, 5, 13, 14, 15, 16], [(3, [0, 1, 6, 7, 8, 9, 10, 11, 12, 17, 18]), (16, [2, 4, 5, 13, 14, 15])]),
  ([0, 2, 4, 5, 7, 9, 10, 14, 15, 16, 18], [1, 3, 6, 8, 11, 12, 13, 17], [(4, [0, 2, 5, 7, 9, 10, 14, 15, 16, 18]), (3, [1, 6, 8, 11, 12, 13, 17])]),
  ([0, 1, 5, 7, 8, 9, 11, 14, 18], [2, 3, 4, 6, 10, 12, 13, 15, 16, 17], [(11, [0, 1, 5, 7, 8, 9, 14, 18]), (17, [2, 3, 4, 6, 10, 12, 13, 15, 16])])]

def succeeds (t : ℕ → ℕ → Bool) (r : Requirement) : Bool :=
  r.2.any (t r.1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem coverage (t : ℕ → ℕ → Bool) (h : domains.all (succeeds t) = true) :
    certificates.any (fun row => row.2.2.all (succeeds t)) = true := by
  classical
  let q0 : Prop := succeeds t (3, [1, 6, 8, 10, 11, 13, 14, 16, 17]) = true
  let q1 : Prop := succeeds t (7, [1, 3, 5, 10, 11, 13, 14, 15, 16]) = true
  let q2 : Prop := succeeds t (11, [1, 4, 6, 8, 10, 12, 13, 15, 16, 17]) = true
  let q3 : Prop := succeeds t (16, [1, 3, 5, 8, 10, 11, 13, 14, 15, 17]) = true
  let q4 : Prop := succeeds t (17, [0, 2, 4, 6, 9, 10, 12, 15, 16, 18]) = true
  let q5 : Prop := succeeds t (18, [1, 3, 5, 7, 10, 11, 13, 14, 15, 16]) = true
  let q6 : Prop := succeeds t (18, [1, 3, 5, 7, 9, 11, 13, 14, 15]) = true
  let q7 : Prop := succeeds t (4, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 17, 18]) = true
  let q8 : Prop := succeeds t (16, [5, 12, 13, 14, 15]) = true
  let q9 : Prop := succeeds t (7, [0, 2, 4, 6, 9, 10, 12, 17]) = true
  let q10 : Prop := succeeds t (16, [1, 3, 5, 8, 11, 13, 14, 15, 18]) = true
  let q11 : Prop := succeeds t (11, [0, 1, 8, 9]) = true
  let q12 : Prop := succeeds t (18, [2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17]) = true
  let q13 : Prop := succeeds t (3, [0, 2, 7, 8, 9, 10, 15, 18]) = true
  let q14 : Prop := succeeds t (11, [1, 4, 5, 6, 12, 13, 14, 16, 17]) = true
  let q15 : Prop := succeeds t (17, [1, 4, 5, 6, 11, 12, 13, 14, 16]) = true
  let q16 : Prop := succeeds t (16, [0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15]) = true
  let q17 : Prop := succeeds t (18, [4, 6, 7, 12, 13, 17]) = true
  let q18 : Prop := succeeds t (16, [0, 1, 3, 5, 8, 9, 11, 12, 14]) = true
  let q19 : Prop := succeeds t (18, [2, 4, 6, 7, 10, 13, 15, 17]) = true
  let q20 : Prop := succeeds t (16, [0, 2, 3, 4, 5, 9, 10, 12, 14, 15]) = true
  let q21 : Prop := succeeds t (11, [1, 6, 7, 8, 13, 17, 18]) = true
  let q22 : Prop := succeeds t (3, [0, 1, 6, 7, 8, 9, 10, 11, 12, 17, 18]) = true
  let q23 : Prop := succeeds t (16, [2, 4, 5, 13, 14, 15]) = true
  let q24 : Prop := succeeds t (4, [0, 2, 5, 7, 9, 10, 14, 15, 16, 18]) = true
  let q25 : Prop := succeeds t (3, [1, 6, 8, 11, 12, 13, 17]) = true
  let q26 : Prop := succeeds t (11, [0, 1, 5, 7, 8, 9, 14, 18]) = true
  let q27 : Prop := succeeds t (17, [2, 3, 4, 6, 10, 12, 13, 15, 16]) = true
  by_contra noneWorks
  have n0 : ¬ q0 := by
    have incompatible : ¬ (q0) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 4, 5, 7, 9, 12, 15, 18], [1, 3, 6, 8, 10, 11, 13, 14, 16, 17], [(3, [1, 6, 8, 10, 11, 13, 14, 16, 17])]), by decide, ?_⟩
      have yes0 : succeeds t (3, [1, 6, 8, 10, 11, 13, 14, 16, 17]) = true := good
      simp [List.all, yes0]
    exact incompatible
  have n1 : ¬ q1 := by
    have incompatible : ¬ (q1) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 4, 6, 8, 9, 12, 17, 18], [1, 3, 5, 7, 10, 11, 13, 14, 15, 16], [(7, [1, 3, 5, 10, 11, 13, 14, 15, 16])]), by decide, ?_⟩
      have yes1 : succeeds t (7, [1, 3, 5, 10, 11, 13, 14, 15, 16]) = true := good
      simp [List.all, yes1]
    exact incompatible
  have n2 : ¬ q2 := by
    have incompatible : ¬ (q2) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 3, 5, 7, 9, 14, 18], [1, 4, 6, 8, 10, 11, 12, 13, 15, 16, 17], [(11, [1, 4, 6, 8, 10, 12, 13, 15, 16, 17])]), by decide, ?_⟩
      have yes2 : succeeds t (11, [1, 4, 6, 8, 10, 12, 13, 15, 16, 17]) = true := good
      simp [List.all, yes2]
    exact incompatible
  have n3 : ¬ q3 := by
    have incompatible : ¬ (q3) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 4, 6, 7, 9, 12, 18], [1, 3, 5, 8, 10, 11, 13, 14, 15, 16, 17], [(16, [1, 3, 5, 8, 10, 11, 13, 14, 15, 17])]), by decide, ?_⟩
      have yes3 : succeeds t (16, [1, 3, 5, 8, 10, 11, 13, 14, 15, 17]) = true := good
      simp [List.all, yes3]
    exact incompatible
  have n4 : ¬ q4 := by
    have incompatible : ¬ (q4) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 4, 6, 9, 10, 12, 15, 16, 17, 18], [1, 3, 5, 7, 8, 11, 13, 14], [(17, [0, 2, 4, 6, 9, 10, 12, 15, 16, 18])]), by decide, ?_⟩
      have yes4 : succeeds t (17, [0, 2, 4, 6, 9, 10, 12, 15, 16, 18]) = true := good
      simp [List.all, yes4]
    exact incompatible
  have n5 : ¬ q5 := by
    have incompatible : ¬ (q5) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 4, 6, 8, 9, 12, 17], [1, 3, 5, 7, 10, 11, 13, 14, 15, 16, 18], [(18, [1, 3, 5, 7, 10, 11, 13, 14, 15, 16])]), by decide, ?_⟩
      have yes5 : succeeds t (18, [1, 3, 5, 7, 10, 11, 13, 14, 15, 16]) = true := good
      simp [List.all, yes5]
    exact incompatible
  have n6 : ¬ q6 := by
    have incompatible : ¬ (q6) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 4, 6, 8, 10, 12, 16, 17], [1, 3, 5, 7, 9, 11, 13, 14, 15, 18], [(18, [1, 3, 5, 7, 9, 11, 13, 14, 15])]), by decide, ?_⟩
      have yes6 : succeeds t (18, [1, 3, 5, 7, 9, 11, 13, 14, 15]) = true := good
      simp [List.all, yes6]
    exact incompatible
  have n7 : ¬ q7 ∨ ¬ q8 := by
    have incompatible : ¬ (q7 ∧ q8) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 17, 18], [5, 12, 13, 14, 15, 16], [(4, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 17, 18]), (16, [5, 12, 13, 14, 15])]), by decide, ?_⟩
      rcases good with ⟨h7, h8⟩
      have yes7 : succeeds t (4, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 17, 18]) = true := h7
      have yes8 : succeeds t (16, [5, 12, 13, 14, 15]) = true := h8
      simp [List.all, yes7, yes8]
    by_cases ha : q7
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have n8 : ¬ q9 ∨ ¬ q10 := by
    have incompatible : ¬ (q9 ∧ q10) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 4, 6, 7, 9, 10, 12, 17], [1, 3, 5, 8, 11, 13, 14, 15, 16, 18], [(7, [0, 2, 4, 6, 9, 10, 12, 17]), (16, [1, 3, 5, 8, 11, 13, 14, 15, 18])]), by decide, ?_⟩
      rcases good with ⟨h9, h10⟩
      have yes9 : succeeds t (7, [0, 2, 4, 6, 9, 10, 12, 17]) = true := h9
      have yes10 : succeeds t (16, [1, 3, 5, 8, 11, 13, 14, 15, 18]) = true := h10
      simp [List.all, yes9, yes10]
    by_cases ha : q9
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have n9 : ¬ q11 ∨ ¬ q12 := by
    have incompatible : ¬ (q11 ∧ q12) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 1, 8, 9, 11], [2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18], [(11, [0, 1, 8, 9]), (18, [2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17])]), by decide, ?_⟩
      rcases good with ⟨h11, h12⟩
      have yes11 : succeeds t (11, [0, 1, 8, 9]) = true := h11
      have yes12 : succeeds t (18, [2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17]) = true := h12
      simp [List.all, yes11, yes12]
    by_cases ha : q11
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have n10 : ¬ q13 ∨ ¬ q14 ∨ ¬ q15 := by
    have incompatible : ¬ (q13 ∧ q14 ∧ q15) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 3, 7, 8, 9, 10, 15, 18], [1, 4, 5, 6, 11, 12, 13, 14, 16, 17], [(3, [0, 2, 7, 8, 9, 10, 15, 18]), (11, [1, 4, 5, 6, 12, 13, 14, 16, 17]), (17, [1, 4, 5, 6, 11, 12, 13, 14, 16])]), by decide, ?_⟩
      rcases good with ⟨h13, h14, h15⟩
      have yes13 : succeeds t (3, [0, 2, 7, 8, 9, 10, 15, 18]) = true := h13
      have yes14 : succeeds t (11, [1, 4, 5, 6, 12, 13, 14, 16, 17]) = true := h14
      have yes15 : succeeds t (17, [1, 4, 5, 6, 11, 12, 13, 14, 16]) = true := h15
      simp [List.all, yes13, yes14, yes15]
    by_cases ha : q13
    · by_cases hb : q14
      · exact Or.inr (Or.inr (fun hc => incompatible ⟨ha, hb, hc⟩))
      · exact Or.inr (Or.inl hb)
    · exact Or.inl ha
  have n11 : ¬ q16 ∨ ¬ q17 := by
    have incompatible : ¬ (q16 ∧ q17) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15, 16], [4, 6, 7, 12, 13, 17, 18], [(16, [0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15]), (18, [4, 6, 7, 12, 13, 17])]), by decide, ?_⟩
      rcases good with ⟨h16, h17⟩
      have yes16 : succeeds t (16, [0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15]) = true := h16
      have yes17 : succeeds t (18, [4, 6, 7, 12, 13, 17]) = true := h17
      simp [List.all, yes16, yes17]
    by_cases ha : q16
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have n12 : ¬ q18 ∨ ¬ q19 := by
    have incompatible : ¬ (q18 ∧ q19) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 1, 3, 5, 8, 9, 11, 12, 14, 16], [2, 4, 6, 7, 10, 13, 15, 17, 18], [(16, [0, 1, 3, 5, 8, 9, 11, 12, 14]), (18, [2, 4, 6, 7, 10, 13, 15, 17])]), by decide, ?_⟩
      rcases good with ⟨h18, h19⟩
      have yes18 : succeeds t (16, [0, 1, 3, 5, 8, 9, 11, 12, 14]) = true := h18
      have yes19 : succeeds t (18, [2, 4, 6, 7, 10, 13, 15, 17]) = true := h19
      simp [List.all, yes18, yes19]
    by_cases ha : q18
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have n13 : ¬ q20 ∨ ¬ q21 := by
    have incompatible : ¬ (q20 ∧ q21) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 3, 4, 5, 9, 10, 12, 14, 15, 16], [1, 6, 7, 8, 11, 13, 17, 18], [(16, [0, 2, 3, 4, 5, 9, 10, 12, 14, 15]), (11, [1, 6, 7, 8, 13, 17, 18])]), by decide, ?_⟩
      rcases good with ⟨h20, h21⟩
      have yes20 : succeeds t (16, [0, 2, 3, 4, 5, 9, 10, 12, 14, 15]) = true := h20
      have yes21 : succeeds t (11, [1, 6, 7, 8, 13, 17, 18]) = true := h21
      simp [List.all, yes20, yes21]
    by_cases ha : q20
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have n14 : ¬ q22 ∨ ¬ q23 := by
    have incompatible : ¬ (q22 ∧ q23) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 17, 18], [2, 4, 5, 13, 14, 15, 16], [(3, [0, 1, 6, 7, 8, 9, 10, 11, 12, 17, 18]), (16, [2, 4, 5, 13, 14, 15])]), by decide, ?_⟩
      rcases good with ⟨h22, h23⟩
      have yes22 : succeeds t (3, [0, 1, 6, 7, 8, 9, 10, 11, 12, 17, 18]) = true := h22
      have yes23 : succeeds t (16, [2, 4, 5, 13, 14, 15]) = true := h23
      simp [List.all, yes22, yes23]
    by_cases ha : q22
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have n15 : ¬ q24 ∨ ¬ q25 := by
    have incompatible : ¬ (q24 ∧ q25) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 2, 4, 5, 7, 9, 10, 14, 15, 16, 18], [1, 3, 6, 8, 11, 12, 13, 17], [(4, [0, 2, 5, 7, 9, 10, 14, 15, 16, 18]), (3, [1, 6, 8, 11, 12, 13, 17])]), by decide, ?_⟩
      rcases good with ⟨h24, h25⟩
      have yes24 : succeeds t (4, [0, 2, 5, 7, 9, 10, 14, 15, 16, 18]) = true := h24
      have yes25 : succeeds t (3, [1, 6, 8, 11, 12, 13, 17]) = true := h25
      simp [List.all, yes24, yes25]
    by_cases ha : q24
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have n16 : ¬ q26 ∨ ¬ q27 := by
    have incompatible : ¬ (q26 ∧ q27) := by
      intro good
      apply noneWorks
      apply List.any_eq_true.mpr
      refine ⟨([0, 1, 5, 7, 8, 9, 11, 14, 18], [2, 3, 4, 6, 10, 12, 13, 15, 16, 17], [(11, [0, 1, 5, 7, 8, 9, 14, 18]), (17, [2, 3, 4, 6, 10, 12, 13, 15, 16])]), by decide, ?_⟩
      rcases good with ⟨h26, h27⟩
      have yes26 : succeeds t (11, [0, 1, 5, 7, 8, 9, 14, 18]) = true := h26
      have yes27 : succeeds t (17, [2, 3, 4, 6, 10, 12, 13, 15, 16]) = true := h27
      simp [List.all, yes26, yes27]
    by_cases ha : q26
    · exact Or.inr (fun hb => incompatible ⟨ha, hb⟩)
    · exact Or.inl ha
  have p0 : q0 ∨ q13 ∨ q22 := by
    have sat := List.all_eq_true.mp h (3, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List ℕ), w ∈ ([1, 6, 8, 10, 11, 13, 14, 16, 17] : List ℕ) ∨ w ∈ ([0, 2, 7, 8, 9, 10, 15, 18] : List ℕ) ∨ w ∈ ([0, 1, 6, 7, 8, 9, 10, 11, 12, 17, 18] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
    · exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
  have p1 : q0 ∨ q13 ∨ q25 := by
    have sat := List.all_eq_true.mp h (3, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List ℕ), w ∈ ([1, 6, 8, 10, 11, 13, 14, 16, 17] : List ℕ) ∨ w ∈ ([0, 2, 7, 8, 9, 10, 15, 18] : List ℕ) ∨ w ∈ ([1, 6, 8, 11, 12, 13, 17] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
    · exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
  have p2 : q7 ∨ q24 := by
    have sat := List.all_eq_true.mp h (4, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18] : List ℕ), w ∈ ([0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 17, 18] : List ℕ) ∨ w ∈ ([0, 2, 5, 7, 9, 10, 14, 15, 16, 18] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
  have p3 : q1 ∨ q9 := by
    have sat := List.all_eq_true.mp h (7, [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ), w ∈ ([1, 3, 5, 10, 11, 13, 14, 15, 16] : List ℕ) ∨ w ∈ ([0, 2, 4, 6, 9, 10, 12, 17] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
  have p4 : q2 ∨ q26 := by
    have sat := List.all_eq_true.mp h (11, [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18] : List ℕ), w ∈ ([1, 4, 6, 8, 10, 12, 13, 15, 16, 17] : List ℕ) ∨ w ∈ ([0, 1, 5, 7, 8, 9, 14, 18] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
  have p5 : q2 ∨ q11 ∨ q14 ∨ q21 := by
    have sat := List.all_eq_true.mp h (11, [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18] : List ℕ), w ∈ ([1, 4, 6, 8, 10, 12, 13, 15, 16, 17] : List ℕ) ∨ w ∈ ([0, 1, 8, 9] : List ℕ) ∨ w ∈ ([1, 4, 5, 6, 12, 13, 14, 16, 17] : List ℕ) ∨ w ∈ ([1, 6, 7, 8, 13, 17, 18] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin | hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
    · exact Or.inr (Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)))
    · exact Or.inr (Or.inr (Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩)))
  have p6 : q3 ∨ q10 ∨ q20 := by
    have sat := List.all_eq_true.mp h (16, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] : List ℕ), w ∈ ([1, 3, 5, 8, 10, 11, 13, 14, 15, 17] : List ℕ) ∨ w ∈ ([1, 3, 5, 8, 11, 13, 14, 15, 18] : List ℕ) ∨ w ∈ ([0, 2, 3, 4, 5, 9, 10, 12, 14, 15] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
    · exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
  have p7 : q3 ∨ q10 ∨ q18 ∨ q23 := by
    have sat := List.all_eq_true.mp h (16, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] : List ℕ), w ∈ ([1, 3, 5, 8, 10, 11, 13, 14, 15, 17] : List ℕ) ∨ w ∈ ([1, 3, 5, 8, 11, 13, 14, 15, 18] : List ℕ) ∨ w ∈ ([0, 1, 3, 5, 8, 9, 11, 12, 14] : List ℕ) ∨ w ∈ ([2, 4, 5, 13, 14, 15] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin | hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
    · exact Or.inr (Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)))
    · exact Or.inr (Or.inr (Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩)))
  have p8 : q3 ∨ q8 ∨ q10 ∨ q16 ∨ q23 := by
    have sat := List.all_eq_true.mp h (16, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18] : List ℕ), w ∈ ([1, 3, 5, 8, 10, 11, 13, 14, 15, 17] : List ℕ) ∨ w ∈ ([5, 12, 13, 14, 15] : List ℕ) ∨ w ∈ ([1, 3, 5, 8, 11, 13, 14, 15, 18] : List ℕ) ∨ w ∈ ([0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15] : List ℕ) ∨ w ∈ ([2, 4, 5, 13, 14, 15] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin | hwin | hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
    · exact Or.inr (Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩))))
  have p9 : q4 ∨ q15 ∨ q27 := by
    have sat := List.all_eq_true.mp h (17, [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18] : List ℕ), w ∈ ([0, 2, 4, 6, 9, 10, 12, 15, 16, 18] : List ℕ) ∨ w ∈ ([1, 4, 5, 6, 11, 12, 13, 14, 16] : List ℕ) ∨ w ∈ ([2, 3, 4, 6, 10, 12, 13, 15, 16] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
    · exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
  have p10 : q6 ∨ q12 := by
    have sat := List.all_eq_true.mp h (18, [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ), w ∈ ([1, 3, 5, 7, 9, 11, 13, 14, 15] : List ℕ) ∨ w ∈ ([2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
  have p11 : q5 ∨ q6 ∨ q17 ∨ q19 := by
    have sat := List.all_eq_true.mp h (18, [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17]) (by decide)
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp sat
    have cover : ∀ w ∈ ([1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ), w ∈ ([1, 3, 5, 7, 10, 11, 13, 14, 15, 16] : List ℕ) ∨ w ∈ ([1, 3, 5, 7, 9, 11, 13, 14, 15] : List ℕ) ∨ w ∈ ([4, 6, 7, 12, 13, 17] : List ℕ) ∨ w ∈ ([2, 4, 6, 7, 10, 13, 15, 17] : List ℕ) := by decide
    rcases cover w hw with hwin | hwin | hwin | hwin
    · exact Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩))
    · exact Or.inr (Or.inr (Or.inl (List.any_eq_true.mpr ⟨w, hwin, edge⟩)))
    · exact Or.inr (Or.inr (Or.inr (List.any_eq_true.mpr ⟨w, hwin, edge⟩)))
  have bad1 := n1
  have bad0 := n0
  have bad2 := n2
  have bad3 := n3
  have bad4 := n4
  have bad5 := n5
  have bad6 := n6
  rcases n8 with bad9 | bad10
  · rcases p3 with ok | ok
    · exact bad1 ok
    · exact bad9 ok
  · rcases n9 with bad11 | bad12
    · rcases n13 with bad20 | bad21
      · rcases p6 with ok | ok | ok
        · exact bad3 ok
        · exact bad10 ok
        · exact bad20 ok
      · rcases n16 with bad26 | bad27
        · rcases p4 with ok | ok
          · exact bad2 ok
          · exact bad26 ok
        · rcases n7 with bad7 | bad8
          · rcases n15 with bad24 | bad25
            · rcases p2 with ok | ok
              · exact bad7 ok
              · exact bad24 ok
            · rcases n11 with bad16 | bad17
              · rcases n12 with bad18 | bad19
                · rcases n14 with bad22 | bad23
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
                  · rcases p7 with ok | ok | ok | ok
                    · exact bad3 ok
                    · exact bad10 ok
                    · exact bad18 ok
                    · exact bad23 ok
                · rcases n14 with bad22 | bad23
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p1 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad25 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
              · rcases n12 with bad18 | bad19
                · rcases n14 with bad22 | bad23
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
                  · rcases p7 with ok | ok | ok | ok
                    · exact bad3 ok
                    · exact bad10 ok
                    · exact bad18 ok
                    · exact bad23 ok
                · rcases p11 with ok | ok | ok | ok
                  · exact bad5 ok
                  · exact bad6 ok
                  · exact bad17 ok
                  · exact bad19 ok
          · rcases n11 with bad16 | bad17
            · rcases n14 with bad22 | bad23
              · rcases n12 with bad18 | bad19
                · rcases n15 with bad24 | bad25
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
                · rcases n15 with bad24 | bad25
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
              · rcases p8 with ok | ok | ok | ok | ok
                · exact bad3 ok
                · exact bad8 ok
                · exact bad10 ok
                · exact bad16 ok
                · exact bad23 ok
            · rcases n12 with bad18 | bad19
              · rcases n14 with bad22 | bad23
                · rcases n15 with bad24 | bad25
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
                  · rcases n10 with bad13 | bad14 | bad15
                    · rcases p0 with ok | ok | ok
                      · exact bad0 ok
                      · exact bad13 ok
                      · exact bad22 ok
                    · rcases p5 with ok | ok | ok | ok
                      · exact bad2 ok
                      · exact bad11 ok
                      · exact bad14 ok
                      · exact bad21 ok
                    · rcases p9 with ok | ok | ok
                      · exact bad4 ok
                      · exact bad15 ok
                      · exact bad27 ok
                · rcases p7 with ok | ok | ok | ok
                  · exact bad3 ok
                  · exact bad10 ok
                  · exact bad18 ok
                  · exact bad23 ok
              · rcases p11 with ok | ok | ok | ok
                · exact bad5 ok
                · exact bad6 ok
                · exact bad17 ok
                · exact bad19 ok
    · rcases p10 with ok | ok
      · exact bad6 ok
      · exact bad12 ok

theorem domainFacts : ∀ r ∈ domains, r.1 < 19 ∧
    (baseArcs.getD r.1 []).toFinset.card ≤ 2 ∧
    ∀ w : Fin 19, w.val ≠ r.1 → w.val ∉ baseArcs.getD r.1 [] → w.val ∈ r.2 := by
  decide

abbrev closedUsing (S : List ℕ) (rs : List Requirement) : Prop :=
  ∀ v ∈ S, v < 19 ∧ ((∃ w ∈ baseArcs.getD v [], w ∈ S) ∨
    ∃ r ∈ rs, r.1 = v ∧ ∀ w ∈ r.2, w ∈ S)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem certificateFacts : ∀ row ∈ certificates,
    0 ∈ row.1 ∧ 13 ∈ row.2.1 ∧ (∀ v ∈ row.1, v ∉ row.2.1) ∧
    closedUsing row.1 row.2.2 ∧ closedUsing row.2.1 row.2.2 := by
  letI (S : List ℕ) (rs : List Requirement) : Decidable (closedUsing S rs) := by
    unfold closedUsing
    infer_instance
  decide

theorem walkInside (M : List (List ℕ)) (S : List ℕ) (s : ℕ) (hs : s ∈ S)
    (step : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v []) :
    ∃ f : ℕ → ℕ, f 0 = s ∧ (∀ i, f i ∈ S) ∧ ∀ i, f (i + 1) ∈ M.getD (f i) [] := by
  classical
  let advance (v : {x : ℕ // x ∈ S}) : {x : ℕ // x ∈ S} :=
    ⟨(step v.val v.property).choose, (step v.val v.property).choose_spec.1⟩
  let walk (i : ℕ) := Nat.rec (motive := fun _ => {x : ℕ // x ∈ S})
    ⟨s, hs⟩ (fun _ v => advance v) i
  refine ⟨fun i => (walk i).val, rfl, fun i => (walk i).property, ?_⟩
  intro i
  exact (step (walk i).val (walk i).property).choose_spec.2

end PEqualNP.Outside.L_lib_30822_aux

open PEqualNP.Outside.L_lib_30822_aux in
theorem PEqualNP.Outside.L_lib_30822 :
let N : List (List ℕ) := [[9, 10], [2, 11], [3, 4], [4, 5], [12, 13], [14, 15], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3], [5, 6, 13], [5, 6], [6, 7, 15, 16], [6, 7, 16], [6, 7], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  let t (v w : ℕ) : Bool := decide (w ∈ M.getD v [])
  have valid : domains.all (succeeds t) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨hv, small, covers⟩ := domainFacts r hr
    obtain ⟨_, targets, large⟩ := h r.1 hv
    obtain ⟨w, hwM, hwBase⟩ : ∃ w ∈ M.getD r.1 [], w ∉ baseArcs.getD r.1 [] := by
      classical
      by_contra hn
      have sub : (M.getD r.1 []).toFinset ⊆ (baseArcs.getD r.1 []).toFinset := by
        intro x hx
        apply List.mem_toFinset.mpr
        by_contra hnot
        exact hn ⟨x, List.mem_toFinset.mp hx, hnot⟩
      have := Finset.card_le_card sub
      omega
    obtain ⟨hwlt, hwne⟩ := targets w hwM
    exact List.any_eq_true.mpr ⟨w, covers ⟨w, hwlt⟩ hwne hwBase, by simpa [t] using hwM⟩
  obtain ⟨row, hrow, success⟩ := List.any_eq_true.mp (coverage t valid)
  obtain ⟨hs, ht, sep, left, right⟩ := certificateFacts row hrow
  have liftSide (S : List ℕ) (hc : closedUsing S row.2.2) :
      ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨vb, how⟩ := hc v hv
    rcases how with ⟨w, hw, hwS⟩ | ⟨r, hr, heq, inside⟩
    · exact ⟨w, hwS, (h v vb).1 w hw⟩
    · have ok := List.all_eq_true.mp success r hr
      obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp ok
      exact ⟨w, inside w hw, by simpa [t, heq] using edge⟩
  obtain ⟨p, hp, hpS, hpNext⟩ := walkInside M _ 0 hs (liftSide _ left)
  obtain ⟨q, hq, hqS, hqNext⟩ := walkInside M _ 13 ht (liftSide _ right)
  exact ⟨p, q, hp, hq, fun i => ⟨hpNext i, hqNext i⟩,
    fun i j he => sep (p i) (hpS i) (he.symm ▸ hqS j)⟩
