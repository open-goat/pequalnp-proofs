import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_31254

private def base : List (List ℕ) :=
  [[1, 2, 3], [0, 2], [0, 1, 17], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9],
   [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [0, 18],
   [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27],
   [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 1]]

private abbrev Completes (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 34 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

private abbrev Separated (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 31 ∧ q 0 = 32 ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    ∀ i j : ℕ, p i ≠ q j

private abbrev Edge (M : List (List ℕ)) (e : ℕ × ℕ) : Prop := e.2 ∈ M.getD e.1 []

private abbrev Cert := List ℕ × List ℕ

private abbrev Good (extra : List (ℕ × ℕ)) (c : Cert) : Prop :=
  31 ∈ c.1 ∧ 32 ∈ c.2 ∧ (∀ v ∈ c.1, v ∉ c.2) ∧
    (∀ v ∈ c.1, ∃ w ∈ c.1, Edge base (v, w) ∨ (v, w) ∈ extra) ∧
    (∀ v ∈ c.2, ∃ w ∈ c.2, Edge base (v, w) ∨ (v, w) ∈ extra)

private def checkCert (extra : List (ℕ × ℕ)) (c : Cert) : Bool :=
  let advances (s : List ℕ) := s.all fun v =>
    s.any fun w => (base.getD v []).contains w || extra.contains (v, w)
  c.1.contains 31 && (c.2.contains 32 &&
    (c.1.all (fun v => !(c.2.contains v)) && (advances c.1 && advances c.2)))

private theorem walk (M : List (List ℕ)) (S : List ℕ) (s : ℕ) (hs : s ∈ S)
    (successor : ∀ v ∈ S, ∃ w ∈ S, Edge M (v, w)) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p i ∈ S) ∧ ∀ i, Edge M (p i, p (i + 1)) := by
  classical
  let step (v : {v : ℕ // v ∈ S}) : {v : ℕ // v ∈ S} :=
    ⟨Classical.choose (successor v.1 v.2), (Classical.choose_spec (successor v.1 v.2)).1⟩
  let vertices : ℕ → {v : ℕ // v ∈ S} := Nat.rec ⟨s, hs⟩ (fun _ v => step v)
  refine ⟨fun i => (vertices i).1, rfl, fun i => (vertices i).2, ?_⟩
  intro i
  exact (Classical.choose_spec (successor (vertices i).1 (vertices i).2)).2

private theorem useCert (M : List (List ℕ)) (hm : Completes M) (extra : List (ℕ × ℕ))
    (extraEdges : ∀ e ∈ extra, Edge M e) (c : Cert) (hc : checkCert extra c = true) : Separated M := by
  have good : Good extra c := by
    simpa only [checkCert, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true, List.any_eq_true] using hc
  have liftEdge (v w : ℕ) (he : Edge base (v, w) ∨ (v, w) ∈ extra) : Edge M (v, w) := by
    rcases he with hb | he
    · have hv : v < 34 := by
        by_contra! bad
        change w ∈ base.getD v [] at hb
        rw [List.getD_eq_default base [] (by simpa [base] using bad)] at hb
        exact List.not_mem_nil hb
      exact (hm v hv).1 w hb
    · exact extraEdges (v, w) he
  rcases good with ⟨hs, ht, apart, pOut, qOut⟩
  obtain ⟨p, hp, pMem, pArc⟩ := walk M c.1 31 hs (by
    intro v hv
    obtain ⟨w, hw, he⟩ := pOut v hv
    exact ⟨w, hw, liftEdge v w he⟩)
  obtain ⟨q, hq, qMem, qArc⟩ := walk M c.2 32 ht (by
    intro v hv
    obtain ⟨w, hw, he⟩ := qOut v hv
    exact ⟨w, hw, liftEdge v w he⟩)
  refine ⟨p, q, hp, hq, fun i => ⟨pArc i, qArc i⟩, ?_⟩
  intro i j eq
  exact apart (p i) (pMem i) (eq.symm ▸ qMem j)

private theorem third (M : List (List ℕ)) (hm : Completes M) (v a b : ℕ) (hv : v < 34) :
    ∃ w : Fin 34, w.val ≠ v ∧ w.val ≠ a ∧ w.val ≠ b ∧ Edge M (v, w.val) := by
  classical
  obtain ⟨_, valid, degree⟩ := hm v hv
  by_contra absent
  have bounded : (M.getD v []).toFinset ⊆ ({a, b} : Finset ℕ) := by
    intro w hw
    have mem := List.mem_toFinset.mp hw
    obtain ⟨lt, ne⟩ := valid w mem
    by_contra outside
    have na : w ≠ a := fun e => outside (by simp [e])
    have nb : w ≠ b := fun e => outside (by simp [e])
    exact absent ⟨⟨w, lt⟩, ne, na, nb, mem⟩
  have hc := Finset.card_le_card bounded
  have htwo : ({a, b} : Finset ℕ).card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le a ({b} : Finset ℕ)
  omega

private def firstTable (w : ℕ) : Cert :=
  ([
    ([], []),
    ([], []),
    ([], []),
    ([0, 2, 31], [1, 3, 32]),
    ([0, 2, 31], [1, 4, 5, 32]),
    ([0, 2, 31], [1, 5, 32]),
    ([0, 2, 31], [1, 6, 7, 32]),
    ([0, 2, 31], [1, 7, 32]),
    ([0, 2, 31], [1, 8, 9, 32]),
    ([0, 2, 31], [1, 9, 32]),
    ([0, 2, 31], [1, 10, 11, 32]),
    ([0, 2, 31], [1, 11, 32]),
    ([0, 2, 31], [1, 12, 13, 32]),
    ([0, 2, 31], [1, 13, 32]),
    ([0, 2, 31], [1, 14, 15, 32]),
    ([0, 2, 31], [1, 15, 32]),
    ([0, 2, 31], [1, 16, 32]),
    ([0, 2, 31], [1, 17, 18, 32]),
    ([0, 2, 31], [1, 18, 32]),
    ([0, 2, 31], [1, 19, 20, 32]),
    ([0, 2, 31], [1, 20, 32]),
    ([0, 2, 31], [1, 21, 22, 32]),
    ([0, 2, 31], [1, 22, 32]),
    ([0, 2, 31], [1, 23, 24, 32]),
    ([0, 2, 31], [1, 24, 32]),
    ([0, 2, 31], [1, 25, 26, 32]),
    ([0, 2, 31], [1, 26, 32]),
    ([0, 2, 31], [1, 27, 28, 32]),
    ([0, 2, 31], [1, 28, 32]),
    ([0, 2, 31], [1, 29, 30, 32]),
    ([0, 2, 31], [1, 30, 32]),
    ([], []),
    ([0, 2, 31], [1, 32]),
    ([0, 2, 31], [1, 32, 33])
  ] : List Cert).getD w ([], [])

set_option maxHeartbeats 4000000 in
private theorem firstChecked :
    ∀ w : Fin 34, w.val ≠ 1 → w.val ≠ 0 → w.val ≠ 2 → w.val ≠ 31 →
      checkCert [(1, w.val)] (firstTable w.val) = true := by
  decide

private def secondTable (w : ℕ) : Cert :=
  ([
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([], []),
    ([], []),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([], []),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 25, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 27, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 28, 29, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 29, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 30, 31], [1, 2, 32]),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31], [1, 2, 32]),
    ([], []),
    ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31, 33], [1, 2, 32])
  ] : List Cert).getD w ([], [])

set_option maxHeartbeats 4000000 in
private theorem secondChecked :
    ∀ w : Fin 34, w.val ≠ 16 → w.val ≠ 1 → w.val ≠ 2 → w.val ≠ 32 →
      checkCert [(1, 31), (16, w.val)] (secondTable w.val) = true := by
  decide

private def thirdEdgeTable (w : ℕ) : Cert :=
  ([
    ([], []),
    ([1, 2, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 3, 31], [0, 2, 32, 33]),
    ([2, 4, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 32]),
    ([1, 5, 31], [0, 2, 32, 33]),
    ([2, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 32]),
    ([1, 7, 31], [0, 2, 32, 33]),
    ([2, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 32]),
    ([1, 9, 31], [0, 2, 32, 33]),
    ([2, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 32]),
    ([1, 11, 31], [0, 2, 32, 33]),
    ([2, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 32]),
    ([1, 13, 31], [0, 2, 32, 33]),
    ([2, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 32]),
    ([1, 15, 31], [0, 2, 32, 33]),
    ([1, 16, 31], [0, 2, 32, 33]),
    ([1, 2, 17, 18, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 18, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 19, 20, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 20, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 21, 22, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 22, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 23, 24, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 24, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 25, 26, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 26, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 27, 28, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 28, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 29, 30, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([1, 2, 30, 31], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([], []),
    ([], []),
    ([], [])
  ] : List Cert).getD w ([], [])

set_option maxHeartbeats 4000000 in
private theorem thirdEdgeChecked :
    ∀ w : Fin 34, w.val ≠ 31 → w.val ≠ 0 → w.val ≠ 32 → w.val ≠ 33 →
      checkCert [(1, 31), (16, 32), (31, w.val)] (thirdEdgeTable w.val) = true := by
  decide

private def fourthTable (w : ℕ) : Cert :=
  ([
    ([], []),
    ([], []),
    ([2, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([0, 1, 31], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [9, 10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [10, 11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [11, 12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [12, 13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [13, 14, 15, 16, 32, 33]),
    ([0, 1, 31], [14, 15, 16, 32, 33]),
    ([0, 1, 31], [15, 16, 32, 33]),
    ([0, 1, 31], [16, 32, 33]),
    ([17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([25, 26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([26, 27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([27, 28, 29, 30, 31, 33], [0, 1, 32]),
    ([28, 29, 30, 31, 33], [0, 1, 32]),
    ([29, 30, 31, 33], [0, 1, 32]),
    ([30, 31, 33], [0, 1, 32]),
    ([31, 33], [0, 1, 32]),
    ([0, 1, 31], [32, 33]),
    ([], [])
  ] : List Cert).getD w ([], [])

set_option maxHeartbeats 4000000 in
private theorem fourthChecked :
    ∀ w : Fin 34, w.val ≠ 33 → w.val ≠ 0 → w.val ≠ 1 →
      checkCert [(1, 31), (16, 32), (31, 33), (33, w.val)] (fourthTable w.val) = true := by
  decide

end PEqualNP.Outside.L_lib_31254

open PEqualNP.Outside.L_lib_31254

theorem PEqualNP.Outside.L_lib_31254 :
  let N : List (List ℕ) := [[1, 2, 3], [0, 2], [0, 1, 17], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 1]]
  ∀ M : List (List ℕ), M.length = 34 →
    (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 31 ∧ q 0 = 32 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  change ∀ M : List (List ℕ), M.length = 34 → Completes M → Separated M
  intro M _ hm
  obtain ⟨w1, w1self, w1left, w1right, e1⟩ := third M hm 1 0 2 (by decide)
  by_cases exception1 : w1.val = 31
  · have fixed1 : Edge M (1, 31) := by simpa [exception1] using e1
    obtain ⟨w2, w2self, w2left, w2right, e2⟩ := third M hm 16 1 2 (by decide)
    by_cases exception2 : w2.val = 32
    · have fixed2 : Edge M (16, 32) := by simpa [exception2] using e2
      obtain ⟨w3, w3self, w3left, w3right, e3⟩ := third M hm 31 0 32 (by decide)
      by_cases exception3 : w3.val = 33
      · have fixed3 : Edge M (31, 33) := by simpa [exception3] using e3
        obtain ⟨w4, w4self, w4left, w4right, e4⟩ := third M hm 33 0 1 (by decide)
        refine useCert M hm [(1, 31), (16, 32), (31, 33), (33, w4.val)] ?_
          (fourthTable w4.val) (fourthChecked w4 w4self w4left w4right)
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> assumption
      · refine useCert M hm [(1, 31), (16, 32), (31, w3.val)] ?_
          (thirdEdgeTable w3.val) (thirdEdgeChecked w3 w3self w3left w3right exception3)
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> assumption
    · refine useCert M hm [(1, 31), (16, w2.val)] ?_
        (secondTable w2.val) (secondChecked w2 w2self w2left w2right exception2)
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> assumption
  · refine useCert M hm [(1, w1.val)] ?_
      (firstTable w1.val) (firstChecked w1 w1self w1left w1right exception1)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst e; exact e1
