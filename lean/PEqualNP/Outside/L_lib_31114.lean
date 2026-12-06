import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31114_aux

def baseArcs : List (List ℕ) := [[3, 4], [8, 9], [35, 36], [1, 4, 5], [2, 5, 6], [1, 6, 7], [1, 2, 7], [1, 2], [2, 9, 10], [0, 10, 11], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [2, 15, 16], [0, 16, 17], [2, 17, 18], [0, 18, 19], [2, 19, 20], [0, 20, 21], [2, 21, 22], [0, 22, 23], [2, 23, 24], [0, 24, 25], [2, 25, 26], [0, 26, 27], [2, 27, 28], [0, 28, 29], [2, 29, 30], [0, 30, 31], [2, 31, 32], [0, 32, 33], [2, 33, 34], [0, 2, 34], [0, 2], [0, 36, 37], [0, 1, 37], [0, 1]]

def certificates : List (List ℕ × List ℕ) := [
  ([], []),
  ([1, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [0, 2, 4, 32, 35]),
  ([], []),
  ([1, 3, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [0, 2, 4, 32, 35]),
  ([1, 4, 6, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [0, 2, 3, 5, 7, 32, 35]),
  ([1, 5, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [0, 2, 4, 32, 35]),
  ([1, 6, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [0, 2, 4, 32, 35]),
  ([1, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [0, 2, 4, 32, 35]),
  ([8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [0, 1, 2, 3, 9, 32, 35]),
  ([9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([10, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([14, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([15, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([16, 17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([17, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([18, 19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([19, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([20, 21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([21, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([22, 23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([23, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([24, 25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([25, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([26, 27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([27, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([28, 29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([29, 30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([0, 1, 2, 3, 8, 30, 35], [32, 34]),
  ([30, 31, 33, 34], [1, 2, 8, 32, 35, 36]),
  ([], []),
  ([0, 2, 3, 4, 30, 36], [1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 32, 34, 35, 37]),
  ([0, 2, 3, 4, 30, 35], [1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 32, 34, 36]),
  ([0, 2, 3, 4, 30, 35], [1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 32, 34, 37])]

abbrev available (t v : ℕ) : List ℕ :=
  if v = 34 then t :: baseArcs.getD v [] else baseArcs.getD v []

abbrev closedSide (t : ℕ) (S : List ℕ) : Prop :=
  ∀ v ∈ S, v < 38 ∧ ∃ w ∈ available t v, w ∈ S

abbrev validPair (t : ℕ) (pair : List ℕ × List ℕ) : Prop :=
  30 ∈ pair.1 ∧ 32 ∈ pair.2 ∧ (∀ v ∈ pair.1, v ∉ pair.2) ∧
    closedSide t pair.1 ∧ closedSide t pair.2

set_option maxRecDepth 10000 in
theorem allCertificates : ∀ t : Fin 38, t.val ≠ 0 → t.val ≠ 2 → t.val ≠ 34 →
    validPair t.val (certificates.getD t.val ([], [])) := by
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

end PEqualNP.Outside.L_lib_31114_aux

open PEqualNP.Outside.L_lib_31114_aux in
theorem PEqualNP.Outside.L_lib_31114 :
let N : List (List ℕ) := [[3, 4], [8, 9], [35, 36], [1, 4, 5], [2, 5, 6], [1, 6, 7], [1, 2, 7], [1, 2], [2, 9, 10], [0, 10, 11], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [2, 15, 16], [0, 16, 17], [2, 17, 18], [0, 18, 19], [2, 19, 20], [0, 20, 21], [2, 21, 22], [0, 22, 23], [2, 23, 24], [0, 24, 25], [2, 25, 26], [0, 26, 27], [2, 27, 28], [0, 28, 29], [2, 29, 30], [0, 30, 31], [2, 31, 32], [0, 32, 33], [2, 33, 34], [0, 2, 34], [0, 2], [0, 36, 37], [0, 1, 37], [0, 1]]
∀ M : List (List ℕ), M.length = 38 →
  (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 30 ∧ q 0 = 32 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  obtain ⟨t, ht, ht0, ht2⟩ : ∃ t ∈ M.getD 34 [], t ≠ 0 ∧ t ≠ 2 := by
    classical
    by_contra hn
    have sub : (M.getD 34 []).toFinset ⊆ ({0, 2} : Finset ℕ) := by
      intro x hx
      have hxM : x ∈ M.getD 34 [] := List.mem_toFinset.mp hx
      by_cases h0 : x = 0
      · simp [h0]
      by_cases h2 : x = 2
      · simp [h2]
      exact (hn ⟨x, hxM, h0, h2⟩).elim
    have upper := Finset.card_le_card sub
    have two : ({0, 2} : Finset ℕ).card = 2 := by decide
    have lower := (h 34 (by decide)).2.2
    omega
  obtain ⟨ht38, ht34⟩ := (h 34 (by decide)).2.1 t ht
  obtain ⟨ha, hb, sep, ca, cb⟩ := allCertificates ⟨t, ht38⟩ ht0 ht2 ht34
  have baseIn (v : ℕ) (hv : v < 38) (w : ℕ) (hw : w ∈ baseArcs.getD v []) :
      w ∈ M.getD v [] := (h v hv).1 w hw
  have liftSide (S : List ℕ) (hc : closedSide t S) :
      ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v [] := by
    intro v hv
    obtain ⟨hv38, w, hedge, hw⟩ := hc v hv
    refine ⟨w, hw, ?_⟩
    by_cases heq : v = 34
    · subst v
      change w ∈ t :: baseArcs.getD 34 [] at hedge
      rcases List.mem_cons.mp hedge with eq | old
      · exact eq.symm ▸ ht
      · exact baseIn 34 hv38 w old
    · apply baseIn v hv38 w
      simpa [available, heq] using hedge
  obtain ⟨p, hp, hpS, hpNext⟩ := walkInside M _ 30 ha (liftSide _ ca)
  obtain ⟨q, hq, hqS, hqNext⟩ := walkInside M _ 32 hb (liftSide _ cb)
  exact ⟨p, q, hp, hq, fun i => ⟨hpNext i, hqNext i⟩,
    fun i j he => sep (p i) (hpS i) (he.symm ▸ hqS j)⟩
