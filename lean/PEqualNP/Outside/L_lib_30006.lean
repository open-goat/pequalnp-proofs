import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30006_aux

def N : List (List ℕ) :=
  [[1, 2], [2, 11], [3, 7], [0, 2], [2, 5], [3, 6], [2, 3],
   [3, 8], [0, 9], [3, 10], [0, 12], [3, 4], [0, 3]]

def nx (len back : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if nx len back i + 1 < len then nx len back i + 1 else back

theorem nx_lt (len back : ℕ) (h : back < len) : ∀ i, nx len back i < len := by
  intro i
  induction i with
  | zero => simp [nx]; omega
  | succ i ih => simp only [nx]; split_ifs <;> omega

theorem getD_mem_of_lt {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, getElem?_pos l i hi]
  simp

def isBaseArc (u v : ℕ) : Bool :=
  decide (u < 13) && (N.getD u []).contains v

def hasArc (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  isBaseArc u v || E.contains (u, v)

def checkLasso (E : List (ℕ × ℕ)) (w : List ℕ) (back start : ℕ) : Bool :=
  decide (0 < w.length) && decide (back < w.length) && (w.getD 0 0 == start) &&
  (List.range w.length).all fun k =>
    hasArc E (w.getD k 0) (w.getD (if k + 1 < w.length then k + 1 else back) 0)

def checkPair (E : List (ℕ × ℕ)) (w1 : List ℕ) (b1 : ℕ) (w2 : List ℕ) (b2 : ℕ) : Bool :=
  checkLasso E w1 b1 1 && checkLasso E w2 b2 11 &&
  w1.all fun x => !w2.contains x

theorem mem_of_hasArc {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    {E : List (ℕ × ℕ)} (hE : ∀ p ∈ E, p.2 ∈ M.getD p.1 [])
    {u v : ℕ} (h : hasArc E u v = true) : v ∈ M.getD u [] := by
  simp only [hasArc, Bool.or_eq_true, isBaseArc, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_eq_mem] at h
  rcases h with ⟨hu, hv⟩ | hmem
  · exact (hM u hu).1 v hv
  · exact hE (u, v) hmem

theorem lasso_of_checkPair {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (E : List (ℕ × ℕ)) (hE : ∀ p ∈ E, p.2 ∈ M.getD p.1 [])
    (w1 : List ℕ) (b1 : ℕ) (w2 : List ℕ) (b2 : ℕ)
    (hok : checkPair E w1 b1 w2 b2 = true) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [checkPair, checkLasso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.contains_eq_mem, decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨⟨⟨hl1, hb1⟩, hs1⟩, ha1⟩, ⟨⟨⟨hl2, hb2⟩, hs2⟩, ha2⟩⟩, hdisj⟩
  refine ⟨fun i => w1.getD (nx w1.length b1 i) 0, fun i => w2.getD (nx w2.length b2 i) 0,
    hs1, hs2, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · exact mem_of_hasArc hM hE (ha1 _ (nx_lt w1.length b1 hb1 i))
  · exact mem_of_hasArc hM hE (ha2 _ (nx_lt w2.length b2 hb2 i))
  · intro heq
    dsimp only at heq
    have h1 : w1.getD (nx w1.length b1 i) 0 ∈ w1 := getD_mem_of_lt w1 0 _ (nx_lt w1.length b1 hb1 i)
    have h2 : w2.getD (nx w2.length b2 j) 0 ∈ w2 := getD_mem_of_lt w2 0 _ (nx_lt w2.length b2 hb2 j)
    rw [heq] at h1
    exact hdisj _ h1 h2

theorem extra (M : List (List ℕ)) (v : ℕ) (hv : (N.getD v []).length ≤ 2)
    (_hsub : ∀ w ∈ N.getD v [], w ∈ M.getD v []) (hbd : ∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v)
    (hc : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w ∈ M.getD v [], w ∉ N.getD v [] ∧ w < 13 ∧ w ≠ v := by
  by_contra hno
  push Not at hno
  have hs : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    exact (hbd w hw).2 (hno w hw hn (hbd w hw).1)
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le (N.getD v [])
  omega

inductive CertTree where
  | leaf : List ℕ → ℕ → List ℕ → ℕ → CertTree
  | branch : ℕ → List (ℕ × CertTree) → CertTree

mutual
  def validCert (E : List (ℕ × ℕ)) : CertTree → Bool
    | .leaf w1 b1 w2 b2 => checkPair E w1 b1 w2 b2
    | .branch v sub =>
      decide (v < 13) && (List.range 13).all (fun w =>
        if w == v || (N.getD v []).contains w then true
        else checkSub v E w sub)

  def checkSub (v : ℕ) (E : List (ℕ × ℕ)) (w : ℕ) : List (ℕ × CertTree) → Bool
    | [] => false
    | (w', t) :: rest =>
      if w' == w then validCert ((v, w) :: E) t else checkSub v E w rest
end

theorem validCert_sound (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∀ (t : CertTree) (E : List (ℕ × ℕ)),
      (∀ p ∈ E, p.2 ∈ M.getD p.1 []) →
      validCert E t = true →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  | .leaf w1 b1 w2 b2, E, hE, hok =>
    lasso_of_checkPair hM E hE w1 b1 w2 b2 hok
  | .branch v sub, E, hE, hok => by
    simp only [validCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hok
    obtain ⟨hv13, hsub⟩ := hok
    have hlen : (N.getD v []).length ≤ 2 := by
      have : ∀ u ∈ List.range 13, (N.getD u []).length ≤ 2 := by decide
      exact this v (List.mem_range.mpr hv13)
    obtain ⟨w, hwM, hwN, hw13, hwne⟩ := extra M v hlen (hM v hv13).1 (hM v hv13).2.1 (hM v hv13).2.2
    have hstep := hsub w hw13
    have hcond : (w == v || (N.getD v []).contains w) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.contains_eq_mem,
        decide_eq_false_iff_not]
      exact ⟨hwne, hwN⟩
    rw [hcond] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hE' : ∀ p ∈ (v, w) :: E, p.2 ∈ M.getD p.1 [] := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hwM
      · exact hE p hp'
    have hmem_sub : ∀ s : List (ℕ × CertTree),
        checkSub v E w s = true →
        ∃ t, sizeOf t < sizeOf s ∧ validCert ((v, w) :: E) t = true := by
      intro s
      induction s with
      | nil => simp [checkSub]
      | cons hd tl ih =>
        rcases hd with ⟨w', t⟩
        simp only [checkSub]
        by_cases hw' : w' == w
        · simp only [hw', ↓reduceIte]
          intro ht
          have hweq : w' = w := beq_iff_eq.mp hw'
          subst hweq
          exact ⟨t, by simp +arith, ht⟩
        · simp only [hw', Bool.false_eq_true, ↓reduceIte]
          intro htl
          obtain ⟨t', hm, ht'⟩ := ih htl
          exact ⟨t', by exact Nat.lt_trans hm (by simp), ht'⟩
    obtain ⟨t, _, ht⟩ := hmem_sub sub hstep
    exact validCert_sound M hM t ((v, w) :: E) hE' ht
termination_by t => sizeOf t

def cert : CertTree :=
  .branch 3 [
    (1,
      .branch 1 [
        (0, .leaf [1, 0] 0 [11, 3, 2] 1),
        (3, .leaf [1, 3] 0 [11, 4, 2, 7, 8, 0] 2),
        (4,
          .branch 6 [
            (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
            (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
            (4, .leaf [1, 2, 3] 0 [11, 4, 5, 6] 1),
            (5, .leaf [1, 2, 3] 0 [11, 4, 5, 6] 2),
            (7, .leaf [1, 4, 5, 6, 7, 8, 0] 0 [11, 3, 2] 1),
            (8, .leaf [1, 4, 5, 6, 8, 0] 0 [11, 3, 2] 1),
            (9, .leaf [1, 4, 5, 6, 9, 10, 0] 0 [11, 3, 2] 1),
            (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
            (11, .leaf [1, 2, 3] 0 [11, 4, 5, 6] 0),
            (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
          ]
        ),
        (5, .leaf [1, 5, 3] 0 [11, 4, 2, 7, 8, 0] 2),
        (6, .leaf [1, 6, 3] 0 [11, 4, 2, 7, 8, 0] 2),
        (7, .leaf [1, 7, 8, 0] 0 [11, 3, 2] 1),
        (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
        (9, .leaf [1, 9, 3] 0 [11, 4, 2, 7, 8, 0] 2),
        (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
        (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
      ]
    ),
    (4, .leaf [1, 2, 7, 8, 0] 0 [11, 3, 4, 5] 1),
    (5, .leaf [1, 2, 7, 8, 0] 0 [11, 3, 5] 1),
    (6, .leaf [1, 2, 7, 8, 0] 0 [11, 3, 6] 1),
    (7,
      .branch 2 [
        (0, .leaf [1, 2, 0] 0 [11, 3, 7] 1),
        (1, .leaf [1, 2] 0 [11, 3, 7] 1),
        (4, .leaf [1, 2, 4] 1 [11, 3, 7] 1),
        (5, .leaf [1, 2, 5, 6] 1 [11, 3, 7] 1),
        (6, .leaf [1, 2, 6] 1 [11, 3, 7] 1),
        (8, .leaf [1, 2, 8, 0] 0 [11, 3, 7] 1),
        (9, .leaf [1, 2, 9, 10, 0] 0 [11, 3, 7] 1),
        (10, .leaf [1, 2, 10, 0] 0 [11, 3, 7] 1),
        (11,
          .branch 1 [
            (0, .leaf [1, 0] 0 [11, 3, 2] 1),
            (3, .leaf [1, 3, 0] 0 [11, 4, 2] 0),
            (4,
              .branch 6 [
                (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                (7, .leaf [1, 4, 5, 6, 7, 8, 0] 0 [11, 3, 2] 1),
                (8, .leaf [1, 4, 5, 6, 8, 0] 0 [11, 3, 2] 1),
                (9, .leaf [1, 4, 5, 6, 9, 10, 0] 0 [11, 3, 2] 1),
                (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
              ]
            ),
            (5, .leaf [1, 5, 3, 0] 0 [11, 4, 2] 0),
            (6, .leaf [1, 6, 3, 0] 0 [11, 4, 2] 0),
            (7, .leaf [1, 7, 3] 1 [11, 4, 2] 0),
            (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
            (9, .leaf [1, 9, 3, 0] 0 [11, 4, 2] 0),
            (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
            (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
          ]
        ),
        (12, .leaf [1, 2, 12, 0] 0 [11, 3, 7] 1)
      ]
    ),
    (8,
      .branch 7 [
        (0, .leaf [1, 2, 7, 0] 0 [11, 3, 8, 9] 1),
        (1, .leaf [1, 2, 7] 0 [11, 3, 8, 9] 1),
        (2, .leaf [1, 2, 7] 1 [11, 3, 8, 9] 1),
        (4, .leaf [1, 2, 7, 4] 1 [11, 3, 8, 9] 1),
        (5, .leaf [1, 2, 7, 5, 6] 1 [11, 3, 8, 9] 1),
        (6, .leaf [1, 2, 7, 6] 1 [11, 3, 8, 9] 1),
        (9,
          .branch 2 [
            (0, .leaf [1, 2, 0] 0 [11, 3, 8, 9] 1),
            (1, .leaf [1, 2] 0 [11, 3, 8, 9] 1),
            (4, .leaf [1, 2, 4] 1 [11, 3, 8, 9] 1),
            (5, .leaf [1, 2, 5, 6] 1 [11, 3, 8, 9] 1),
            (6, .leaf [1, 2, 6] 1 [11, 3, 8, 9] 1),
            (8,
              .branch 1 [
                (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                (3,
                  .branch 8 [
                    (1, .leaf [1, 3, 8] 0 [11, 4, 2, 7, 9, 10, 0] 2),
                    (2, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8] 2),
                    (3, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8] 1),
                    (4, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8, 4, 5] 1),
                    (5, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8, 5] 1),
                    (6, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8, 6] 1),
                    (7, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8] 3),
                    (10,
                      .branch 9 [
                        (0, .leaf [1, 2, 7, 9, 0] 0 [11, 3, 8, 10, 12] 1),
                        (1, .leaf [1, 2, 7, 9] 0 [11, 3, 8, 10, 12] 1),
                        (2, .leaf [1, 2, 7, 9] 1 [11, 3, 8, 10, 12] 1),
                        (4, .leaf [1, 2, 7, 9, 4] 1 [11, 3, 8, 10, 12] 1),
                        (5, .leaf [1, 2, 7, 9, 5, 6] 1 [11, 3, 8, 10, 12] 1),
                        (6, .leaf [1, 2, 7, 9, 6] 1 [11, 3, 8, 10, 12] 1),
                        (7, .leaf [1, 2, 7, 9] 2 [11, 3, 8, 10, 12] 1),
                        (8, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9] 4),
                        (11, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9] 0),
                        (12,
                          .branch 10 [
                            (1, .leaf [1, 3, 8, 10] 0 [11, 4, 2, 7, 9, 12, 0] 2),
                            (2, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 2),
                            (3, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10] 1),
                            (4, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10, 4, 5] 1),
                            (5, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10, 5] 1),
                            (6, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10, 6] 1),
                            (7, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 3),
                            (8, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10] 2),
                            (9, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 5),
                            (11, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10] 0)
                          ]
                        )
                      ]
                    ),
                    (11, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8] 0),
                    (12, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8, 12] 1)
                  ]
                ),
                (4,
                  .branch 6 [
                    (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                    (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                    (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                    (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                    (7, .leaf [1, 4, 5, 6, 7, 8, 0] 0 [11, 3, 2] 1),
                    (8, .leaf [1, 4, 5, 6, 8, 0] 0 [11, 3, 2] 1),
                    (9, .leaf [1, 4, 5, 6, 9, 10, 0] 0 [11, 3, 2] 1),
                    (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                    (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                    (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
                  ]
                ),
                (5,
                  .branch 6 [
                    (0, .leaf [1, 5, 6, 0] 0 [11, 3, 2] 1),
                    (1, .leaf [1, 5, 6] 0 [11, 3, 0, 2] 1),
                    (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                    (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                    (7, .leaf [1, 5, 6, 7, 8, 0] 0 [11, 3, 2] 1),
                    (8, .leaf [1, 5, 6, 8, 0] 0 [11, 3, 2] 1),
                    (9, .leaf [1, 5, 6, 9, 10, 0] 0 [11, 3, 2] 1),
                    (10, .leaf [1, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                    (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                    (12, .leaf [1, 5, 6, 12, 0] 0 [11, 3, 2] 1)
                  ]
                ),
                (6,
                  .branch 6 [
                    (0, .leaf [1, 6, 0] 0 [11, 3, 2] 1),
                    (1, .leaf [1, 6] 0 [11, 3, 0, 2] 1),
                    (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                    (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                    (7, .leaf [1, 6, 7, 8, 0] 0 [11, 3, 2] 1),
                    (8, .leaf [1, 6, 8, 0] 0 [11, 3, 2] 1),
                    (9, .leaf [1, 6, 9, 10, 0] 0 [11, 3, 2] 1),
                    (10, .leaf [1, 6, 10, 0] 0 [11, 3, 2] 1),
                    (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                    (12, .leaf [1, 6, 12, 0] 0 [11, 3, 2] 1)
                  ]
                ),
                (7, .leaf [1, 7, 8, 0] 0 [11, 3, 2] 1),
                (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
                (9, .leaf [1, 9, 10, 0] 0 [11, 3, 2] 1),
                (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
                (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
              ]
            ),
            (9,
              .branch 8 [
                (1,
                  .branch 1 [
                    (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                    (3, .leaf [1, 3, 8] 0 [11, 4, 2, 7, 9, 10, 0] 2),
                    (4,
                      .branch 6 [
                        (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                        (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                        (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                        (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                        (7, .leaf [1, 4, 5, 6, 7, 8] 0 [11, 3, 0, 2] 1),
                        (8, .leaf [1, 4, 5, 6, 8] 0 [11, 3, 0, 2] 1),
                        (9, .leaf [1, 4, 5, 6, 9, 10, 0] 0 [11, 3, 2] 1),
                        (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                        (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                        (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
                      ]
                    ),
                    (5, .leaf [1, 5, 3, 8] 0 [11, 4, 2, 7, 9, 10, 0] 2),
                    (6, .leaf [1, 6, 3, 8] 0 [11, 4, 2, 7, 9, 10, 0] 2),
                    (7, .leaf [1, 7, 3, 8] 0 [11, 4, 2, 9, 10, 0] 2),
                    (8, .leaf [1, 8] 0 [11, 3, 0, 2] 1),
                    (9, .leaf [1, 9, 10, 0] 0 [11, 3, 2] 1),
                    (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
                    (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
                  ]
                ),
                (2,
                  .branch 1 [
                    (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                    (3, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8] 2),
                    (4,
                      .branch 6 [
                        (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                        (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                        (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                        (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                        (7, .leaf [1, 4, 5, 6, 7, 8, 0] 0 [11, 3, 2] 1),
                        (8, .leaf [1, 4, 5, 6, 8, 0] 0 [11, 3, 2] 1),
                        (9, .leaf [1, 4, 5, 6, 9, 10, 0] 0 [11, 3, 2] 1),
                        (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                        (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                        (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
                      ]
                    ),
                    (5, .leaf [1, 5, 3, 0] 0 [11, 4, 2, 7, 8] 2),
                    (6, .leaf [1, 6, 3, 0] 0 [11, 4, 2, 7, 8] 2),
                    (7, .leaf [1, 7, 8, 0] 0 [11, 3, 2] 1),
                    (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
                    (9, .leaf [1, 9, 3, 0] 0 [11, 4, 2, 7, 8] 2),
                    (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
                    (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
                  ]
                ),
                (3, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8] 1),
                (4, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8, 4, 5] 1),
                (5, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8, 5] 1),
                (6, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8, 6] 1),
                (7, .leaf [1, 2, 9, 10, 0] 0 [11, 3, 8, 7] 1),
                (10,
                  .branch 9 [
                    (0, .leaf [1, 2, 7, 9, 0] 0 [11, 3, 8, 10, 12] 1),
                    (1, .leaf [1, 2, 7, 9] 0 [11, 3, 8, 10, 12] 1),
                    (2, .leaf [1, 2, 7, 9] 1 [11, 3, 8, 10, 12] 1),
                    (4, .leaf [1, 2, 7, 9, 4] 1 [11, 3, 8, 10, 12] 1),
                    (5, .leaf [1, 2, 7, 9, 5, 6] 1 [11, 3, 8, 10, 12] 1),
                    (6, .leaf [1, 2, 7, 9, 6] 1 [11, 3, 8, 10, 12] 1),
                    (7, .leaf [1, 2, 7, 9] 2 [11, 3, 8, 10, 12] 1),
                    (8,
                      .branch 1 [
                        (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                        (3, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9] 4),
                        (4,
                          .branch 6 [
                            (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                            (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                            (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                            (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                            (7, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 7, 8, 9] 5),
                            (8, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 8, 9] 4),
                            (9, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 9, 8] 4),
                            (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                            (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                            (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
                          ]
                        ),
                        (5, .leaf [1, 5, 3, 0] 0 [11, 4, 2, 7, 8, 9] 4),
                        (6, .leaf [1, 6, 3, 0] 0 [11, 4, 2, 7, 8, 9] 4),
                        (7, .leaf [1, 7, 3, 0] 0 [11, 4, 2, 9, 8] 3),
                        (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
                        (9, .leaf [1, 9, 8] 1 [11, 3, 0, 2] 1),
                        (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
                        (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
                      ]
                    ),
                    (11,
                      .branch 1 [
                        (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                        (3, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9] 0),
                        (4,
                          .branch 6 [
                            (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                            (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                            (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                            (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                            (7, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 7, 8, 9] 0),
                            (8, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 8, 9] 0),
                            (9, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 9] 0),
                            (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                            (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                            (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
                          ]
                        ),
                        (5, .leaf [1, 5, 3, 0] 0 [11, 4, 2, 7, 8, 9] 0),
                        (6, .leaf [1, 6, 3, 0] 0 [11, 4, 2, 7, 8, 9] 0),
                        (7, .leaf [1, 7, 3, 0] 0 [11, 4, 2, 9] 0),
                        (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
                        (9, .leaf [1, 9, 10, 0] 0 [11, 3, 2] 1),
                        (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
                        (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
                      ]
                    ),
                    (12,
                      .branch 10 [
                        (1,
                          .branch 0 [
                            (3, .leaf [1, 2, 7, 8, 9, 10] 0 [11, 3, 0] 1),
                            (4, .leaf [1, 2, 7, 8, 9, 10] 0 [11, 3, 0, 4, 5] 1),
                            (5, .leaf [1, 2, 7, 8, 9, 10] 0 [11, 3, 0, 5] 1),
                            (6, .leaf [1, 2, 7, 8, 9, 10] 0 [11, 3, 0, 6] 1),
                            (7, .leaf [1, 2, 9, 10] 0 [11, 3, 0, 7] 1),
                            (8, .leaf [1, 2, 7, 9, 10] 0 [11, 3, 0, 8] 2),
                            (9, .leaf [1, 2, 7, 8, 10] 0 [11, 3, 0, 9] 1),
                            (10,
                              .branch 1 [
                                (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                                (3, .leaf [1, 3, 8, 10] 0 [11, 4, 2, 7, 9, 12, 0] 2),
                                (4,
                                  .branch 6 [
                                    (0, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 0, 10] 4),
                                    (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                                    (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                                    (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                                    (7, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 7, 8, 0, 10] 6),
                                    (8, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 8, 0, 10] 5),
                                    (9, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 9, 10, 0] 5),
                                    (10, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 10, 0] 4),
                                    (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                                    (12, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 12, 0, 10] 5)
                                  ]
                                ),
                                (5, .leaf [1, 5, 3, 8, 10] 0 [11, 4, 2, 7, 9, 12, 0] 2),
                                (6, .leaf [1, 6, 3, 8, 10] 0 [11, 4, 2, 7, 9, 12, 0] 2),
                                (7, .leaf [1, 7, 3, 8, 10] 0 [11, 4, 2, 9, 12, 0] 2),
                                (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
                                (9, .leaf [1, 9, 10] 0 [11, 3, 0, 2] 1),
                                (10, .leaf [1, 10] 0 [11, 3, 0, 2] 1),
                                (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
                              ]
                            ),
                            (11, .leaf [1, 2, 7, 8, 9, 10] 0 [11, 3, 0] 0),
                            (12, .leaf [1, 2, 7, 8, 9, 10] 0 [11, 3, 0, 12] 2)
                          ]
                        ),
                        (2,
                          .branch 0 [
                            (3, .leaf [1, 2, 7, 8, 9, 10] 1 [11, 3, 0] 1),
                            (4, .leaf [1, 2, 7, 8, 9, 10] 1 [11, 3, 0, 4, 5] 1),
                            (5, .leaf [1, 2, 7, 8, 9, 10] 1 [11, 3, 0, 5] 1),
                            (6, .leaf [1, 2, 7, 8, 9, 10] 1 [11, 3, 0, 6] 1),
                            (7, .leaf [1, 2, 9, 10] 1 [11, 3, 0, 7] 1),
                            (8, .leaf [1, 2, 7, 9, 10] 1 [11, 3, 0, 8] 2),
                            (9, .leaf [1, 2, 7, 8, 10] 1 [11, 3, 0, 9] 1),
                            (10,
                              .branch 1 [
                                (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                                (3, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 2),
                                (4,
                                  .branch 6 [
                                    (0, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 0, 10] 4),
                                    (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                                    (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                                    (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                                    (7, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 7, 8, 0, 10] 6),
                                    (8, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 8, 0, 10] 5),
                                    (9, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 9, 10, 0] 5),
                                    (10, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 10, 0] 4),
                                    (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                                    (12, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 12, 0, 10] 5)
                                  ]
                                ),
                                (5, .leaf [1, 5, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 2),
                                (6, .leaf [1, 6, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 2),
                                (7, .leaf [1, 7, 3, 0] 0 [11, 4, 2, 9, 10] 2),
                                (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
                                (9, .leaf [1, 9, 3, 0] 0 [11, 4, 2, 7, 8, 10] 2),
                                (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
                                (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
                              ]
                            ),
                            (11, .leaf [1, 2, 7, 8, 9, 10] 1 [11, 3, 0] 0),
                            (12, .leaf [1, 2, 7, 8, 9, 10] 1 [11, 3, 0, 12] 2)
                          ]
                        ),
                        (3, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10] 1),
                        (4, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10, 4, 5] 1),
                        (5, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10, 5] 1),
                        (6, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10, 6] 1),
                        (7, .leaf [1, 2, 9, 12, 0] 0 [11, 3, 8, 10, 7] 1),
                        (8, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10] 2),
                        (9,
                          .branch 1 [
                            (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                            (3, .leaf [1, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 5),
                            (4,
                              .branch 6 [
                                (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                                (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                                (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                                (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                                (7, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 7, 8, 9, 10] 6),
                                (8, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 8, 9, 10] 5),
                                (9, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 9, 10] 4),
                                (10, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 10, 9] 4),
                                (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                                (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
                              ]
                            ),
                            (5, .leaf [1, 5, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 5),
                            (6, .leaf [1, 6, 3, 0] 0 [11, 4, 2, 7, 8, 9, 10] 5),
                            (7, .leaf [1, 7, 3, 0] 0 [11, 4, 2, 9, 10] 3),
                            (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
                            (9, .leaf [1, 9, 10] 1 [11, 3, 0, 2] 1),
                            (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
                            (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
                          ]
                        ),
                        (11, .leaf [1, 2, 7, 9, 12, 0] 0 [11, 3, 8, 10] 0)
                      ]
                    )
                  ]
                ),
                (11, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8] 0),
                (12, .leaf [1, 2, 7, 9, 10, 0] 0 [11, 3, 8, 12] 1)
              ]
            ),
            (10, .leaf [1, 2, 10, 0] 0 [11, 3, 8, 9] 1),
            (11,
              .branch 1 [
                (0, .leaf [1, 0] 0 [11, 3, 2] 1),
                (3, .leaf [1, 3, 0] 0 [11, 4, 2] 0),
                (4,
                  .branch 6 [
                    (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                    (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                    (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                    (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                    (7, .leaf [1, 4, 5, 6, 7, 8, 0] 0 [11, 3, 2] 1),
                    (8, .leaf [1, 4, 5, 6, 8, 0] 0 [11, 3, 2] 1),
                    (9, .leaf [1, 4, 5, 6, 9, 10, 0] 0 [11, 3, 2] 1),
                    (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                    (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                    (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
                  ]
                ),
                (5, .leaf [1, 5, 3, 0] 0 [11, 4, 2] 0),
                (6, .leaf [1, 6, 3, 0] 0 [11, 4, 2] 0),
                (7, .leaf [1, 7, 3, 0] 0 [11, 4, 2] 0),
                (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
                (9, .leaf [1, 9, 3, 0] 0 [11, 4, 2] 0),
                (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
                (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
              ]
            ),
            (12, .leaf [1, 2, 12, 0] 0 [11, 3, 8, 9] 1)
          ]
        ),
        (10, .leaf [1, 2, 7, 10, 0] 0 [11, 3, 8, 9] 1),
        (11,
          .branch 1 [
            (0, .leaf [1, 0] 0 [11, 3, 2] 1),
            (3, .leaf [1, 3, 0] 0 [11, 4, 2, 7] 0),
            (4,
              .branch 6 [
                (0, .leaf [1, 4, 5, 6, 0] 0 [11, 3, 2] 1),
                (1, .leaf [1, 4, 5, 6] 0 [11, 3, 0, 2] 1),
                (4, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 1),
                (5, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 2),
                (7, .leaf [1, 2, 3] 1 [11, 4, 5, 6, 7] 0),
                (8, .leaf [1, 4, 5, 6, 8, 0] 0 [11, 3, 2] 1),
                (9, .leaf [1, 4, 5, 6, 9, 10, 0] 0 [11, 3, 2] 1),
                (10, .leaf [1, 4, 5, 6, 10, 0] 0 [11, 3, 2] 1),
                (11, .leaf [1, 2, 3] 1 [11, 4, 5, 6] 0),
                (12, .leaf [1, 4, 5, 6, 12, 0] 0 [11, 3, 2] 1)
              ]
            ),
            (5, .leaf [1, 5, 3, 0] 0 [11, 4, 2, 7] 0),
            (6, .leaf [1, 6, 3, 0] 0 [11, 4, 2, 7] 0),
            (7, .leaf [1, 7, 8, 0] 0 [11, 3, 2] 1),
            (8, .leaf [1, 8, 0] 0 [11, 3, 2] 1),
            (9, .leaf [1, 9, 3, 0] 0 [11, 4, 2, 7] 0),
            (10, .leaf [1, 10, 0] 0 [11, 3, 2] 1),
            (12, .leaf [1, 12, 0] 0 [11, 3, 2] 1)
          ]
        ),
        (12, .leaf [1, 2, 7, 12, 0] 0 [11, 3, 8, 9] 1)
      ]
    ),
    (9, .leaf [1, 2, 7, 8, 0] 0 [11, 3, 9] 1),
    (10, .leaf [1, 2, 7, 8, 0] 0 [11, 3, 10, 12] 1),
    (11, .leaf [1, 2, 7, 8, 0] 0 [11, 3] 0),
    (12, .leaf [1, 2, 7, 8, 0] 0 [11, 3, 12] 1)
  ]

set_option maxRecDepth 200000 in
theorem cert_ok : validCert [] cert = true := by decide

end PEqualNP.Outside.L_lib_30006_aux

open PEqualNP.Outside.L_lib_30006_aux in
theorem PEqualNP.Outside.L_lib_30006 : (
  let N : List (List ℕ) := [[1, 2], [2, 11], [3, 7], [0, 2], [2, 5], [3, 6], [2, 3], [3, 8], [0, 9], [3, 10], [0, 12], [3, 4], [0, 3]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  exact validCert_sound M hM cert [] (fun _ h => by simp at h) cert_ok
