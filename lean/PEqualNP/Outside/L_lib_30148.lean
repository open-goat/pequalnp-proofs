import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30148

def L30148_N : List (List ℕ) :=
  [[1, 3], [2, 12], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8],
   [1, 2], [0, 10], [2, 11], [0, 2], [2, 9], [0, 14], [1, 15], [0, 1]]

structure L30148_Lasso where
  pre : List ℕ
  cyc : List ℕ

def L30148_evalLasso (L : L30148_Lasso) (i : ℕ) : ℕ :=
  if i < L.pre.length then L.pre.getD i 0
  else L.cyc.getD ((i - L.pre.length) % L.cyc.length) 0

def L30148_hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  (L30148_N.getD u []).contains v || E.contains (u, v)

def L30148_listEdgesValid (E : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => L30148_hasEdge E u v && L30148_listEdgesValid E (v :: rest)

def L30148_validLasso (E : List (ℕ × ℕ)) (start : ℕ) (L : L30148_Lasso) : Bool :=
  !L.pre.isEmpty && !L.cyc.isEmpty && (L.pre.head? == some start) &&
    L30148_listEdgesValid E L.pre && L30148_listEdgesValid E L.cyc &&
    L30148_hasEdge E (L.pre.getLastD 0) (L.cyc.headD 0) &&
    L30148_hasEdge E (L.cyc.getLastD 0) (L.cyc.headD 0)

def L30148_disjointLassos (L1 L2 : L30148_Lasso) : Bool :=
  (L1.pre ++ L1.cyc).all (fun x => !(L2.pre ++ L2.cyc).contains x)

inductive L30148_CertTree where
  | leaf : L30148_Lasso → L30148_Lasso → L30148_CertTree
  | branch : ℕ → List (ℕ × L30148_CertTree) → L30148_CertTree

mutual
  def L30148_validCert (E : List (ℕ × ℕ)) : L30148_CertTree → Bool
    | .leaf l1 l2 =>
      L30148_validLasso E 3 l1 && L30148_validLasso E 12 l2 && L30148_disjointLassos l1 l2
    | .branch v sub =>
      decide (v < 16) && (List.range 16).all (fun w =>
        if w == v || (L30148_N.getD v []).contains w then true
        else L30148_checkSub v E w sub)

  def L30148_checkSub (v : ℕ) (E : List (ℕ × ℕ)) (w : ℕ) : List (ℕ × L30148_CertTree) → Bool
    | [] => false
    | (w', t) :: rest =>
      if w' == w then L30148_validCert ((v, w) :: E) t else L30148_checkSub v E w rest
end

lemma L30148_getD_eq_getElem {α : Type*} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, hi]

lemma L30148_getD_mem {α : Type*} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  rw [L30148_getD_eq_getElem xs i d hi]
  exact List.getElem_mem hi

lemma L30148_getD_last {α : Type*} : ∀ (xs : List α) (d : α), xs ≠ [] →
    xs.getD (xs.length - 1) d = xs.getLastD d
  | [], _, h => absurd rfl h
  | [x], d, _ => rfl
  | _ :: y :: rest, d, _ => by
    simpa [List.getLastD] using L30148_getD_last (y :: rest) d (List.cons_ne_nil _ _)

lemma L30148_getD_zero_eq_headD {α : Type*} : ∀ (xs : List α) (d : α),
    xs.getD 0 d = xs.headD d
  | [], _ => rfl
  | _ :: _, _ => rfl

lemma L30148_listEdgesValid_step (E : List (ℕ × ℕ)) : ∀ (xs : List ℕ) (k : ℕ),
    L30148_listEdgesValid E xs = true → k + 1 < xs.length →
    L30148_hasEdge E (xs.getD k 0) (xs.getD (k + 1) 0) = true
  | [], _, _, hk => by simp at hk
  | [_], _, _, hk => by simp at hk
  | u :: v :: rest, 0, h, _ => by
    simp only [L30148_listEdgesValid, Bool.and_eq_true] at h
    exact h.1
  | _ :: v :: rest, k + 1, h, hk => by
    simp only [L30148_listEdgesValid, Bool.and_eq_true] at h
    have hk' : k + 1 < (v :: rest).length := by simpa using hk
    exact L30148_listEdgesValid_step E (v :: rest) k h.2 hk'

lemma L30148_hasEdge_mem (M : List (List ℕ))
    (hN : ∀ v < 16, ∀ w ∈ L30148_N.getD v [], w ∈ M.getD v [])
    (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (u v : ℕ) (h : L30148_hasEdge E u v = true) : v ∈ M.getD u [] := by
  simp only [L30148_hasEdge, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hu | he
  · by_cases hu16 : u < 16
    · exact hN u hu16 v hu
    · have hlen : L30148_N.length = 16 := by decide
      have : L30148_N.getD u [] = [] := by
        simp [List.getD, show ¬ u < L30148_N.length by omega]
      rw [this] at hu
      simp at hu
  · exact hE (u, v) he

lemma L30148_evalLasso_mem (L : L30148_Lasso) (hcyc : L.cyc ≠ []) (i : ℕ) :
    L30148_evalLasso L i ∈ L.pre ++ L.cyc := by
  simp only [L30148_evalLasso]
  split_ifs with hi
  · exact List.mem_append_left _ (L30148_getD_mem L.pre i 0 hi)
  · have hpos : 0 < L.cyc.length := List.length_pos_of_ne_nil hcyc
    exact List.mem_append_right _ (L30148_getD_mem L.cyc _ 0 (Nat.mod_lt _ hpos))

lemma L30148_evalLasso_zero (E : List (ℕ × ℕ)) (start : ℕ) (L : L30148_Lasso)
    (h : L30148_validLasso E start L = true) : L30148_evalLasso L 0 = start := by
  simp only [L30148_validLasso, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hpre, _⟩, hhead⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hpos : 0 < L.pre.length := List.length_pos_of_ne_nil hpre
  simp only [L30148_evalLasso, hpos, ↓reduceIte]
  cases hL : L.pre with
  | nil => contradiction
  | cons x xs =>
    rw [hL] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp [List.getD, hhead]

lemma L30148_evalLasso_step (M : List (List ℕ))
    (hN : ∀ v < 16, ∀ w ∈ L30148_N.getD v [], w ∈ M.getD v [])
    (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (start : ℕ) (L : L30148_Lasso) (h : L30148_validLasso E start L = true) (i : ℕ) :
    L30148_evalLasso L (i + 1) ∈ M.getD (L30148_evalLasso L i) [] := by
  simp only [L30148_validLasso, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hpre, hcyc⟩, _⟩, hpreE⟩, hcycE⟩, hbridge⟩, hback⟩ := h
  have hcyc_pos : 0 < L.cyc.length := List.length_pos_of_ne_nil hcyc
  simp only [L30148_evalLasso]
  by_cases hi1 : i + 1 < L.pre.length
  · have hi : i < L.pre.length := by omega
    simp only [hi1, hi, ↓reduceIte]
    exact L30148_hasEdge_mem M hN E hE _ _ (L30148_listEdgesValid_step E L.pre i hpreE hi1)
  · by_cases hi : i < L.pre.length
    · have heq : i = L.pre.length - 1 := by omega
      simp only [hi1, hi, ↓reduceIte]
      have hz : (i + 1 - L.pre.length) % L.cyc.length = 0 := by
        have : i + 1 - L.pre.length = 0 := by omega
        rw [this, Nat.zero_mod]
      rw [hz, heq, L30148_getD_last L.pre 0 hpre, L30148_getD_zero_eq_headD]
      exact L30148_hasEdge_mem M hN E hE _ _ hbridge
    · simp only [hi1, hi, ↓reduceIte]
      set k := (i - L.pre.length) % L.cyc.length
      have hk_lt : k < L.cyc.length := Nat.mod_lt _ hcyc_pos
      have hidx : (i + 1 - L.pre.length) % L.cyc.length = (k + 1) % L.cyc.length := by
        have h1 : i + 1 - L.pre.length = (i - L.pre.length) + 1 := by omega
        rw [h1, Nat.add_mod (i - L.pre.length) 1 L.cyc.length]
        symm
        rw [Nat.add_mod k 1 L.cyc.length, Nat.mod_eq_of_lt hk_lt]
      rw [hidx]
      by_cases hk1 : k + 1 < L.cyc.length
      · rw [Nat.mod_eq_of_lt hk1]
        exact L30148_hasEdge_mem M hN E hE _ _ (L30148_listEdgesValid_step E L.cyc k hcycE hk1)
      · have hkeq : k = L.cyc.length - 1 := by omega
        have hwrap : (k + 1) % L.cyc.length = 0 := by
          have : k + 1 = L.cyc.length := by omega
          rw [this, Nat.mod_self]
        rw [hwrap, hkeq, L30148_getD_last L.cyc 0 hcyc, L30148_getD_zero_eq_headD]
        exact L30148_hasEdge_mem M hN E hE _ _ hback

lemma L30148_validCert_sound (M : List (List ℕ))
    (hN : ∀ v < 16, ∀ w ∈ L30148_N.getD v [], w ∈ M.getD v [])
    (hM : ∀ v < 16, (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∀ (t : L30148_CertTree) (E : List (ℕ × ℕ)),
      (∀ e ∈ E, e.2 ∈ M.getD e.1 []) →
      L30148_validCert E t = true →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        (∀ i j : ℕ, p i ≠ q j)
  | .leaf l1 l2, E, hE, hcert => by
    simp only [L30148_validCert, Bool.and_eq_true] at hcert
    obtain ⟨⟨hl1, hl2⟩, hdisj⟩ := hcert
    refine ⟨L30148_evalLasso l1, L30148_evalLasso l2,
      L30148_evalLasso_zero E 3 l1 hl1,
      L30148_evalLasso_zero E 12 l2 hl2, ?_, ?_⟩
    · intro i
      exact ⟨L30148_evalLasso_step M hN E hE 3 l1 hl1 i,
        L30148_evalLasso_step M hN E hE 12 l2 hl2 i⟩
    · intro i j heq
      have hcyc1 : l1.cyc ≠ [] := by
        simp only [L30148_validLasso, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hl1
        exact hl1.1.1.1.1.1.2
      have hcyc2 : l2.cyc ≠ [] := by
        simp only [L30148_validLasso, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hl2
        exact hl2.1.1.1.1.1.2
      have hm1 := L30148_evalLasso_mem l1 hcyc1 i
      have hm2 := L30148_evalLasso_mem l2 hcyc2 j
      rw [heq] at hm1
      simp only [L30148_disjointLassos, List.all_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hdisj
      exact hdisj (L30148_evalLasso l2 j) hm1 hm2
  | .branch v sub, E, hE, hcert => by
    simp only [L30148_validCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hcert
    obtain ⟨hv16, hsub⟩ := hcert
    have ⟨hMbnd, hMcard⟩ := hM v hv16
    have hex : ∃ w ∈ M.getD v [], w ∉ L30148_N.getD v [] := by
      by_contra hno
      push Not at hno
      have hsub_fs : (M.getD v []).toFinset ⊆ (L30148_N.getD v []).toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        exact hno x hx
      have hc1 : (M.getD v []).toFinset.card ≤ (L30148_N.getD v []).toFinset.card :=
        Finset.card_le_card hsub_fs
      have hc2 : (L30148_N.getD v []).toFinset.card ≤ (L30148_N.getD v []).length :=
        List.toFinset_card_le _
      have hc3 : (L30148_N.getD v []).length ≤ 2 := by
        have : ∀ u ∈ List.range 16, (L30148_N.getD u []).length ≤ 2 := by decide
        exact this v (List.mem_range.mpr hv16)
      omega
    obtain ⟨w, hwM, hwN⟩ := hex
    obtain ⟨hw16, hwne⟩ := hMbnd w hwM
    have hstep := hsub w hw16
    have hcond : (w == v || (L30148_N.getD v []).contains w) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.contains_eq_mem,
        decide_eq_false_iff_not]
      exact ⟨hwne, hwN⟩
    rw [hcond] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hE' : ∀ e ∈ (v, w) :: E, e.2 ∈ M.getD e.1 [] := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hwM
      · exact hE e he'
    have hmem_sub : ∀ s : List (ℕ × L30148_CertTree),
        L30148_checkSub v E w s = true →
        ∃ t, sizeOf t < sizeOf s ∧ L30148_validCert ((v, w) :: E) t = true := by
      intro s
      induction s with
      | nil => simp [L30148_checkSub]
      | cons hd tl ih =>
        rcases hd with ⟨w', t⟩
        simp only [L30148_checkSub]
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
    exact L30148_validCert_sound M hN hM t ((v, w) :: E) hE' ht
termination_by t => sizeOf t

def L30148_cert : L30148_CertTree :=
  .branch 11 [
    (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 1, 12]⟩),
    (3,
      .branch 15 [
        (2, .leaf ⟨[3, 4], [2, 13, 14, 15]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (3, .leaf ⟨[3], [4, 2, 13, 14, 15, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (4, .leaf ⟨[3], [4, 2, 13, 14, 15]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (5, .leaf ⟨[3, 4], [2, 13, 14, 15, 5, 6]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (6, .leaf ⟨[3, 4], [2, 13, 14, 15, 6]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (7, .leaf ⟨[3, 4], [2, 13, 14, 15, 7, 8]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (8, .leaf ⟨[3, 4], [2, 13, 14, 15, 8]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (9,
          .branch 8 [
            (0, .leaf ⟨[3], [4, 5, 6, 7, 8, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
            (3, .leaf ⟨[3], [4, 5, 6, 7, 8, 3]⟩ ⟨[12], [2, 0, 1]⟩),
            (4, .leaf ⟨[3], [4, 5, 6, 7, 8]⟩ ⟨[12], [2, 0, 1]⟩),
            (5, .leaf ⟨[3, 4], [5, 6, 7, 8]⟩ ⟨[12], [2, 0, 1]⟩),
            (6, .leaf ⟨[3, 4, 5], [6, 7, 8]⟩ ⟨[12], [2, 0, 1]⟩),
            (7, .leaf ⟨[3, 4, 5, 6], [7, 8]⟩ ⟨[12], [2, 0, 1]⟩),
            (9, .leaf ⟨[3], [4, 5, 6, 7, 8, 9, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
            (10, .leaf ⟨[3], [4, 5, 6, 7, 8, 10, 11, 3]⟩ ⟨[12], [2, 0, 1]⟩),
            (11, .leaf ⟨[3], [4, 5, 6, 7, 8, 11, 3]⟩ ⟨[12], [2, 0, 1]⟩),
            (12,
              .branch 7 [
                (0, .leaf ⟨[3], [4, 5, 6, 7, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
                (2,
                  .branch 10 [
                    (0,
                      .branch 12 [
                        (0, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 10]⟩ ⟨[12], [0, 1, 12]⟩),
                        (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [1, 12]⟩),
                        (3,
                          .branch 0 [
                            (2,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12], [2, 0]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12], [2, 0]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12], [2, 0]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12], [2, 0]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12], [2, 0]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12], [2, 0]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                (10, .leaf ⟨[3], [1, 10, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                (13, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0]⟩),
                                (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0]⟩),
                                (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0]⟩)
                              ]
                            ),
                            (4, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 4, 5, 6, 7, 8, 12]⟩),
                            (5, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 5, 6, 7, 8, 12]⟩),
                            (6, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 6, 7, 8, 12]⟩),
                            (7, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 7, 8, 12]⟩),
                            (8, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 8, 12]⟩),
                            (9, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0]⟩),
                            (10, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 10]⟩),
                            (11, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 11]⟩),
                            (12, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 12]⟩),
                            (13,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 13]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (10, .leaf ⟨[3], [1, 10, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (13,
                                  .branch 2 [
                                    (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                    (14, .leaf ⟨[3], [1, 2, 14]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (15, .leaf ⟨[3], [1, 2, 15]⟩ ⟨[12, 9], [0, 13]⟩)
                                  ]
                                ),
                                (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12, 2], [0, 13]⟩),
                                (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 13]⟩)
                              ]
                            ),
                            (14,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (10, .leaf ⟨[3], [1, 10, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (13,
                                  .branch 2 [
                                    (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                    (14, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 14, 15, 9, 10]⟩),
                                    (15, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 15, 9, 10]⟩)
                                  ]
                                ),
                                (14,
                                  .branch 13 [
                                    (1, .leaf ⟨[3], [1, 2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (2, .leaf ⟨[3, 1], [2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 13, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 13, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 13, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 13, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 13, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 13, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 13, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 13, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (12, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 12]⟩),
                                    (15, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 15, 9, 10]⟩)
                                  ]
                                ),
                                (15,
                                  .branch 14 [
                                    (0, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14]⟩),
                                    (2, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14]⟩),
                                    (3, .leaf ⟨[3], [4, 2, 13, 14, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                                    (4, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 4]⟩),
                                    (5, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 5, 6]⟩),
                                    (6, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 6]⟩),
                                    (7, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 7]⟩),
                                    (8, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 8]⟩),
                                    (9, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 9]⟩),
                                    (10, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 10]⟩),
                                    (11, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 11]⟩),
                                    (12, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 12]⟩),
                                    (13, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 13]⟩)
                                  ]
                                )
                              ]
                            ),
                            (15, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 15]⟩)
                          ]
                        ),
                        (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [4, 5, 6, 7, 8, 12]⟩),
                        (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [5, 6, 7, 8, 12]⟩),
                        (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [6, 7, 8, 12]⟩),
                        (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [7, 8, 12]⟩),
                        (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [8, 12]⟩),
                        (10,
                          .branch 9 [
                            (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 1, 12]⟩),
                            (2, .leaf ⟨[3, 4], [2, 13, 14, 15, 9]⟩ ⟨[12], [10, 0, 1, 12]⟩),
                            (3, .leaf ⟨[3], [4, 2, 13, 14, 15, 9, 3]⟩ ⟨[12], [10, 0, 1, 12]⟩),
                            (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 4, 5, 6, 7, 8, 12]⟩),
                            (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 5, 6, 7, 8, 12]⟩),
                            (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 6, 7, 8, 12]⟩),
                            (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 7, 8, 12]⟩),
                            (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 8, 12]⟩),
                            (11, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 11]⟩ ⟨[12], [10, 0, 1, 12]⟩),
                            (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 12]⟩),
                            (13, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 13, 14, 15]⟩),
                            (14, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 14, 15]⟩),
                            (15, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 15]⟩)
                          ]
                        ),
                        (11, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 10]⟩ ⟨[12], [11, 0, 1, 12]⟩),
                        (13, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [13, 14, 1, 12]⟩),
                        (14, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [14, 1, 12]⟩),
                        (15, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [15, 1, 12]⟩)
                      ]
                    ),
                    (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 1, 12]⟩),
                    (3,
                      .branch 12 [
                        (0, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 10]⟩ ⟨[12], [0, 1, 12]⟩),
                        (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [1, 12]⟩),
                        (3,
                          .branch 0 [
                            (2,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12], [2, 0]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12], [2, 0]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12], [2, 0]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12], [2, 0]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12], [2, 0]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12], [2, 0]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12], [2, 0]⟩),
                                (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12], [2, 0]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                (13, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0]⟩),
                                (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0]⟩),
                                (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0]⟩)
                              ]
                            ),
                            (4, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 4, 5, 6, 7, 8, 12]⟩),
                            (5, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 5, 6, 7, 8, 12]⟩),
                            (6, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 6, 7, 8, 12]⟩),
                            (7, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 7, 8, 12]⟩),
                            (8, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 8, 12]⟩),
                            (9, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0]⟩),
                            (10, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 10, 11]⟩),
                            (11, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 11]⟩),
                            (12, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 12]⟩),
                            (13,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 13]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (13,
                                  .branch 2 [
                                    (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                    (14, .leaf ⟨[3], [1, 2, 14]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (15, .leaf ⟨[3], [1, 2, 15]⟩ ⟨[12, 9], [0, 13]⟩)
                                  ]
                                ),
                                (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12, 2], [0, 13]⟩),
                                (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 13]⟩)
                              ]
                            ),
                            (14,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (13,
                                  .branch 2 [
                                    (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                    (14, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 14, 15, 9, 10]⟩),
                                    (15, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 15, 9, 10]⟩)
                                  ]
                                ),
                                (14,
                                  .branch 13 [
                                    (1, .leaf ⟨[3], [1, 2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (2, .leaf ⟨[3, 1], [2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 13, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 13, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 13, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 13, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 13, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 13, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 13, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 13, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (12, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 12]⟩),
                                    (15, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 15, 9, 10]⟩)
                                  ]
                                ),
                                (15,
                                  .branch 14 [
                                    (0, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14]⟩),
                                    (2, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14]⟩),
                                    (3, .leaf ⟨[3], [4, 2, 13, 14, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                                    (4, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 4]⟩),
                                    (5, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 5, 6]⟩),
                                    (6, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 6]⟩),
                                    (7, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 7]⟩),
                                    (8, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 8]⟩),
                                    (9, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 9]⟩),
                                    (10, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 10]⟩),
                                    (11, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 11]⟩),
                                    (12, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 12]⟩),
                                    (13, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 13]⟩)
                                  ]
                                )
                              ]
                            ),
                            (15, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 15]⟩)
                          ]
                        ),
                        (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [4, 5, 6, 7, 8, 12]⟩),
                        (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [5, 6, 7, 8, 12]⟩),
                        (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [6, 7, 8, 12]⟩),
                        (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [7, 8, 12]⟩),
                        (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [8, 12]⟩),
                        (10,
                          .branch 9 [
                            (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 1, 12]⟩),
                            (2, .leaf ⟨[3, 4], [2, 13, 14, 15, 9]⟩ ⟨[12], [10, 11, 0, 1, 12]⟩),
                            (3, .leaf ⟨[3], [4, 2, 13, 14, 15, 9, 3]⟩ ⟨[12], [10, 11, 0, 1, 12]⟩),
                            (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 4, 5, 6, 7, 8, 12]⟩),
                            (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 5, 6, 7, 8, 12]⟩),
                            (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 6, 7, 8, 12]⟩),
                            (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 7, 8, 12]⟩),
                            (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 8, 12]⟩),
                            (11,
                              .branch 0 [
                                (2,
                                  .branch 1 [
                                    (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                    (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12], [2, 0]⟩),
                                    (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12], [2, 0]⟩),
                                    (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12], [2, 0]⟩),
                                    (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12], [2, 0]⟩),
                                    (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12], [2, 0]⟩),
                                    (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12], [2, 0]⟩),
                                    (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12], [2, 0]⟩),
                                    (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12], [2, 0]⟩),
                                    (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                    (13, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0]⟩),
                                    (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0]⟩),
                                    (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0]⟩)
                                  ]
                                ),
                                (4, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 4, 5, 6, 7, 8, 12]⟩),
                                (5, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 5, 6, 7, 8, 12]⟩),
                                (6, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 6, 7, 8, 12]⟩),
                                (7, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 7, 8, 12]⟩),
                                (8, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 8, 12]⟩),
                                (9, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0]⟩),
                                (10, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 10, 11]⟩),
                                (11, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 11]⟩),
                                (12, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 12]⟩),
                                (13,
                                  .branch 1 [
                                    (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                    (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (13,
                                      .branch 2 [
                                        (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                        (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                        (14, .leaf ⟨[3], [1, 2, 14]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (15, .leaf ⟨[3], [1, 2, 15]⟩ ⟨[12, 9], [0, 13]⟩)
                                      ]
                                    ),
                                    (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 13]⟩)
                                  ]
                                ),
                                (14,
                                  .branch 1 [
                                    (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                    (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (13,
                                      .branch 2 [
                                        (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                        (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                        (14, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 14, 15, 9, 10]⟩),
                                        (15, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 15, 9, 10]⟩)
                                      ]
                                    ),
                                    (14,
                                      .branch 13 [
                                        (1, .leaf ⟨[3], [1, 2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (2, .leaf ⟨[3, 1], [2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (3, .leaf ⟨[3], [1, 2, 13, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (4, .leaf ⟨[3, 1], [2, 13, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (5, .leaf ⟨[3], [1, 2, 13, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (6, .leaf ⟨[3, 1], [2, 13, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (7, .leaf ⟨[3], [1, 2, 13, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (8, .leaf ⟨[3], [1, 2, 13, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (9, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 9, 10]⟩),
                                        (10, .leaf ⟨[3, 1], [2, 13, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (11, .leaf ⟨[3, 1], [2, 13, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (12, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 12]⟩),
                                        (15, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 15, 9, 10]⟩)
                                      ]
                                    ),
                                    (15,
                                      .branch 14 [
                                        (0, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14]⟩),
                                        (2, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14]⟩),
                                        (3, .leaf ⟨[3], [4, 2, 13, 14, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                                        (4, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 4]⟩),
                                        (5, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 5, 6]⟩),
                                        (6, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 6]⟩),
                                        (7, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 7]⟩),
                                        (8, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 8]⟩),
                                        (9, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 9]⟩),
                                        (10, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 10]⟩),
                                        (11, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 11]⟩),
                                        (12, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 12]⟩),
                                        (13, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 13]⟩)
                                      ]
                                    )
                                  ]
                                ),
                                (15, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 15]⟩)
                              ]
                            ),
                            (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 12]⟩),
                            (13, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 13, 14, 15]⟩),
                            (14, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 14, 15]⟩),
                            (15, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 15]⟩)
                          ]
                        ),
                        (11, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 10]⟩ ⟨[12], [11, 0, 1, 12]⟩),
                        (13, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [13, 14, 1, 12]⟩),
                        (14, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [14, 1, 12]⟩),
                        (15, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [15, 1, 12]⟩)
                      ]
                    ),
                    (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 4, 5, 6, 7, 8, 12]⟩),
                    (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 5, 6, 7, 8, 12]⟩),
                    (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 6, 7, 8, 12]⟩),
                    (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 7, 8, 12]⟩),
                    (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 8, 12]⟩),
                    (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10]⟩),
                    (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 12]⟩),
                    (13, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 13, 14, 15]⟩),
                    (14, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 14, 15]⟩),
                    (15, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 15]⟩)
                  ]
                ),
                (3, .leaf ⟨[3], [4, 5, 6, 7, 3]⟩ ⟨[12], [2, 0, 1]⟩),
                (4, .leaf ⟨[3], [4, 5, 6, 7]⟩ ⟨[12], [2, 0, 1]⟩),
                (5, .leaf ⟨[3, 4], [5, 6, 7]⟩ ⟨[12], [2, 0, 1]⟩),
                (6, .leaf ⟨[3, 4, 5], [6, 7]⟩ ⟨[12], [2, 0, 1]⟩),
                (9, .leaf ⟨[3], [4, 5, 6, 7, 9, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
                (10, .leaf ⟨[3], [4, 5, 6, 7, 10, 11, 3]⟩ ⟨[12], [2, 0, 1]⟩),
                (11, .leaf ⟨[3], [4, 5, 6, 7, 11, 3]⟩ ⟨[12], [2, 0, 1]⟩),
                (12,
                  .branch 10 [
                    (0,
                      .branch 12 [
                        (0, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 10]⟩ ⟨[12], [0, 1, 12]⟩),
                        (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [1, 12]⟩),
                        (3,
                          .branch 0 [
                            (2,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12], [2, 0]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12], [2, 0]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12], [2, 0]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12], [2, 0]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12], [2, 0]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12], [2, 0]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                (10, .leaf ⟨[3], [1, 10, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                (13, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0]⟩),
                                (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0]⟩),
                                (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0]⟩)
                              ]
                            ),
                            (4, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 4, 5, 6, 7, 8, 12]⟩),
                            (5, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 5, 6, 7, 8, 12]⟩),
                            (6, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 6, 7, 8, 12]⟩),
                            (7, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 7, 8, 12]⟩),
                            (8, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 8, 12]⟩),
                            (9, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0]⟩),
                            (10, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 10]⟩),
                            (11, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 11]⟩),
                            (12, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 12]⟩),
                            (13,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 13]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (10, .leaf ⟨[3], [1, 10, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (13,
                                  .branch 2 [
                                    (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                    (14, .leaf ⟨[3], [1, 2, 14]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (15, .leaf ⟨[3], [1, 2, 15]⟩ ⟨[12, 9], [0, 13]⟩)
                                  ]
                                ),
                                (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12, 2], [0, 13]⟩),
                                (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 13]⟩)
                              ]
                            ),
                            (14,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (10, .leaf ⟨[3], [1, 10, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (13,
                                  .branch 2 [
                                    (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                    (14, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 14, 15, 9, 10]⟩),
                                    (15, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 15, 9, 10]⟩)
                                  ]
                                ),
                                (14,
                                  .branch 13 [
                                    (1, .leaf ⟨[3], [1, 2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (2, .leaf ⟨[3, 1], [2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 13, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 13, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 13, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 13, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 13, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 13, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 13, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 13, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (12, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 12]⟩),
                                    (15, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 15, 9, 10]⟩)
                                  ]
                                ),
                                (15,
                                  .branch 14 [
                                    (0, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14]⟩),
                                    (2, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14]⟩),
                                    (3, .leaf ⟨[3], [4, 2, 13, 14, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                                    (4, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 4]⟩),
                                    (5, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 5, 6]⟩),
                                    (6, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 6]⟩),
                                    (7, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 7, 8]⟩),
                                    (8, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 8]⟩),
                                    (9, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 9]⟩),
                                    (10, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 10]⟩),
                                    (11, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 11]⟩),
                                    (12, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 12]⟩),
                                    (13, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 13]⟩)
                                  ]
                                )
                              ]
                            ),
                            (15, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 15]⟩)
                          ]
                        ),
                        (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [4, 5, 6, 7, 8, 12]⟩),
                        (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [5, 6, 7, 8, 12]⟩),
                        (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [6, 7, 8, 12]⟩),
                        (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [7, 8, 12]⟩),
                        (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [8, 12]⟩),
                        (10,
                          .branch 9 [
                            (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 1, 12]⟩),
                            (2, .leaf ⟨[3, 4], [2, 13, 14, 15, 9]⟩ ⟨[12], [10, 0, 1, 12]⟩),
                            (3, .leaf ⟨[3], [4, 2, 13, 14, 15, 9, 3]⟩ ⟨[12], [10, 0, 1, 12]⟩),
                            (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 4, 5, 6, 7, 8, 12]⟩),
                            (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 5, 6, 7, 8, 12]⟩),
                            (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 6, 7, 8, 12]⟩),
                            (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 7, 8, 12]⟩),
                            (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 8, 12]⟩),
                            (11, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 11]⟩ ⟨[12], [10, 0, 1, 12]⟩),
                            (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 12]⟩),
                            (13, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 13, 14, 15]⟩),
                            (14, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 14, 15]⟩),
                            (15, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 15]⟩)
                          ]
                        ),
                        (11, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 10]⟩ ⟨[12], [11, 0, 1, 12]⟩),
                        (13, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [13, 14, 1, 12]⟩),
                        (14, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [14, 1, 12]⟩),
                        (15, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [15, 1, 12]⟩)
                      ]
                    ),
                    (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 1, 12]⟩),
                    (3,
                      .branch 12 [
                        (0, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 10]⟩ ⟨[12], [0, 1, 12]⟩),
                        (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [1, 12]⟩),
                        (3,
                          .branch 0 [
                            (2,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12], [2, 0]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12], [2, 0]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12], [2, 0]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12], [2, 0]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12], [2, 0]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12], [2, 0]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12], [2, 0]⟩),
                                (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12], [2, 0]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                (13, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0]⟩),
                                (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0]⟩),
                                (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0]⟩)
                              ]
                            ),
                            (4, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 4, 5, 6, 7, 8, 12]⟩),
                            (5, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 5, 6, 7, 8, 12]⟩),
                            (6, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 6, 7, 8, 12]⟩),
                            (7, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 7, 8, 12]⟩),
                            (8, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 8, 12]⟩),
                            (9, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0]⟩),
                            (10, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 10, 11]⟩),
                            (11, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 11]⟩),
                            (12, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 12]⟩),
                            (13,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 13]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                (13,
                                  .branch 2 [
                                    (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                    (14, .leaf ⟨[3], [1, 2, 14]⟩ ⟨[12, 9], [0, 13]⟩),
                                    (15, .leaf ⟨[3], [1, 2, 15]⟩ ⟨[12, 9], [0, 13]⟩)
                                  ]
                                ),
                                (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12, 2], [0, 13]⟩),
                                (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 13]⟩)
                              ]
                            ),
                            (14,
                              .branch 1 [
                                (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                (13,
                                  .branch 2 [
                                    (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                    (14, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 14, 15, 9, 10]⟩),
                                    (15, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 15, 9, 10]⟩)
                                  ]
                                ),
                                (14,
                                  .branch 13 [
                                    (1, .leaf ⟨[3], [1, 2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (2, .leaf ⟨[3, 1], [2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (3, .leaf ⟨[3], [1, 2, 13, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3, 1], [2, 13, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 2, 13, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3, 1], [2, 13, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 2, 13, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 2, 13, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 9, 10]⟩),
                                    (10, .leaf ⟨[3, 1], [2, 13, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3, 1], [2, 13, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                    (12, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 12]⟩),
                                    (15, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 15, 9, 10]⟩)
                                  ]
                                ),
                                (15,
                                  .branch 14 [
                                    (0, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14]⟩),
                                    (2, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14]⟩),
                                    (3, .leaf ⟨[3], [4, 2, 13, 14, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                                    (4, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 4]⟩),
                                    (5, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 5, 6]⟩),
                                    (6, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 6]⟩),
                                    (7, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 7, 8]⟩),
                                    (8, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 8]⟩),
                                    (9, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 9]⟩),
                                    (10, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 10]⟩),
                                    (11, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 11]⟩),
                                    (12, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 12]⟩),
                                    (13, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 13]⟩)
                                  ]
                                )
                              ]
                            ),
                            (15, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 15]⟩)
                          ]
                        ),
                        (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [4, 5, 6, 7, 8, 12]⟩),
                        (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [5, 6, 7, 8, 12]⟩),
                        (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [6, 7, 8, 12]⟩),
                        (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [7, 8, 12]⟩),
                        (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [8, 12]⟩),
                        (10,
                          .branch 9 [
                            (1, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 1, 12]⟩),
                            (2, .leaf ⟨[3, 4], [2, 13, 14, 15, 9]⟩ ⟨[12], [10, 11, 0, 1, 12]⟩),
                            (3, .leaf ⟨[3], [4, 2, 13, 14, 15, 9, 3]⟩ ⟨[12], [10, 11, 0, 1, 12]⟩),
                            (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 4, 5, 6, 7, 8, 12]⟩),
                            (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 5, 6, 7, 8, 12]⟩),
                            (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 6, 7, 8, 12]⟩),
                            (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 7, 8, 12]⟩),
                            (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 8, 12]⟩),
                            (11,
                              .branch 0 [
                                (2,
                                  .branch 1 [
                                    (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                    (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12], [2, 0]⟩),
                                    (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12], [2, 0]⟩),
                                    (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12], [2, 0]⟩),
                                    (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12], [2, 0]⟩),
                                    (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12], [2, 0]⟩),
                                    (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12], [2, 0]⟩),
                                    (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12], [2, 0]⟩),
                                    (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12], [2, 0]⟩),
                                    (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12], [2, 0]⟩),
                                    (13, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0]⟩),
                                    (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0]⟩),
                                    (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0]⟩)
                                  ]
                                ),
                                (4, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 4, 5, 6, 7, 8, 12]⟩),
                                (5, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 5, 6, 7, 8, 12]⟩),
                                (6, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 6, 7, 8, 12]⟩),
                                (7, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 7, 8, 12]⟩),
                                (8, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 8, 12]⟩),
                                (9, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0]⟩),
                                (10, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 10, 11]⟩),
                                (11, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 11]⟩),
                                (12, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 12]⟩),
                                (13,
                                  .branch 1 [
                                    (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                    (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (13,
                                      .branch 2 [
                                        (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                        (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                        (14, .leaf ⟨[3], [1, 2, 14]⟩ ⟨[12, 9], [0, 13]⟩),
                                        (15, .leaf ⟨[3], [1, 2, 15]⟩ ⟨[12, 9], [0, 13]⟩)
                                      ]
                                    ),
                                    (14, .leaf ⟨[3], [1, 14]⟩ ⟨[12, 2], [0, 13]⟩),
                                    (15, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 13]⟩)
                                  ]
                                ),
                                (14,
                                  .branch 1 [
                                    (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 9, 10]⟩),
                                    (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (9, .leaf ⟨[3], [1, 9, 10, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (10, .leaf ⟨[3], [1, 10, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12, 2], [0, 14, 15]⟩),
                                    (13,
                                      .branch 2 [
                                        (1, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (3, .leaf ⟨[3], [1, 2, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (4, .leaf ⟨[3, 1], [2, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (5, .leaf ⟨[3], [1, 2, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (6, .leaf ⟨[3, 1], [2, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (7, .leaf ⟨[3], [1, 2, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (8, .leaf ⟨[3], [1, 2, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                                        (10, .leaf ⟨[3, 1], [2, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (11, .leaf ⟨[3, 1], [2, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                                        (14, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 14, 15, 9, 10]⟩),
                                        (15, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 15, 9, 10]⟩)
                                      ]
                                    ),
                                    (14,
                                      .branch 13 [
                                        (1, .leaf ⟨[3], [1, 2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (2, .leaf ⟨[3, 1], [2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (3, .leaf ⟨[3], [1, 2, 13, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (4, .leaf ⟨[3, 1], [2, 13, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (5, .leaf ⟨[3], [1, 2, 13, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (6, .leaf ⟨[3, 1], [2, 13, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (7, .leaf ⟨[3], [1, 2, 13, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (8, .leaf ⟨[3], [1, 2, 13, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (9, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 9, 10]⟩),
                                        (10, .leaf ⟨[3, 1], [2, 13, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (11, .leaf ⟨[3, 1], [2, 13, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                                        (12, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 12]⟩),
                                        (15, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 15, 9, 10]⟩)
                                      ]
                                    ),
                                    (15,
                                      .branch 14 [
                                        (0, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14]⟩),
                                        (2, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14]⟩),
                                        (3, .leaf ⟨[3], [4, 2, 13, 14, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                                        (4, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 4]⟩),
                                        (5, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 5, 6]⟩),
                                        (6, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 6]⟩),
                                        (7, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 7, 8]⟩),
                                        (8, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 8]⟩),
                                        (9, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 9]⟩),
                                        (10, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 10]⟩),
                                        (11, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 11]⟩),
                                        (12, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 12]⟩),
                                        (13, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 13]⟩)
                                      ]
                                    )
                                  ]
                                ),
                                (15, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 15]⟩)
                              ]
                            ),
                            (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 12]⟩),
                            (13, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 13, 14, 15]⟩),
                            (14, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 14, 15]⟩),
                            (15, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 15]⟩)
                          ]
                        ),
                        (11, .leaf ⟨[3, 4], [2, 13, 14, 15, 9, 10]⟩ ⟨[12], [11, 0, 1, 12]⟩),
                        (13, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [13, 14, 1, 12]⟩),
                        (14, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [14, 1, 12]⟩),
                        (15, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [15, 1, 12]⟩)
                      ]
                    ),
                    (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 4, 5, 6, 7, 8, 12]⟩),
                    (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 5, 6, 7, 8, 12]⟩),
                    (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 6, 7, 8, 12]⟩),
                    (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 7, 8, 12]⟩),
                    (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 8, 12]⟩),
                    (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10]⟩),
                    (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 12]⟩),
                    (13, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 13, 14, 15]⟩),
                    (14, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 14, 15]⟩),
                    (15, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 15]⟩)
                  ]
                ),
                (13, .leaf ⟨[3], [4, 5, 6, 7, 13, 14, 15, 9, 10, 11, 3]⟩ ⟨[12], [2, 0, 1]⟩),
                (14, .leaf ⟨[3], [4, 5, 6, 7, 14, 15, 9, 10, 11, 3]⟩ ⟨[12], [2, 0, 1]⟩),
                (15, .leaf ⟨[3], [4, 5, 6, 7, 15, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩)
              ]
            ),
            (13, .leaf ⟨[3], [4, 5, 6, 7, 8, 13, 14, 15, 9, 10, 11, 3]⟩ ⟨[12], [2, 0, 1]⟩),
            (14, .leaf ⟨[3], [4, 5, 6, 7, 8, 14, 15, 9, 10, 11, 3]⟩ ⟨[12], [2, 0, 1]⟩),
            (15, .leaf ⟨[3], [4, 5, 6, 7, 8, 15, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩)
          ]
        ),
        (10, .leaf ⟨[3, 4], [2, 13, 14, 15, 10]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (11, .leaf ⟨[3, 4], [2, 13, 14, 15, 11]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (12,
          .branch 1 [
            (0, .leaf ⟨[3], [1, 0]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (3, .leaf ⟨[3], [1, 3]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (4, .leaf ⟨[3], [1, 4, 5]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (5, .leaf ⟨[3], [1, 5]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (6, .leaf ⟨[3], [1, 6, 7]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (7, .leaf ⟨[3], [1, 7]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (8, .leaf ⟨[3], [1, 8]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (9, .leaf ⟨[3], [1, 9, 0]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (10, .leaf ⟨[3], [1, 10, 11, 3]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (11, .leaf ⟨[3], [1, 11, 3]⟩ ⟨[12], [2, 13, 14, 15, 12]⟩),
            (13,
              .branch 2 [
                (1,
                  .branch 0 [
                    (2, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0]⟩),
                    (4, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0, 4]⟩),
                    (5, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0, 5, 6]⟩),
                    (6, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0, 6]⟩),
                    (7, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0, 7, 8]⟩),
                    (8, .leaf ⟨[3], [1, 13, 14]⟩ ⟨[12], [2, 0, 8]⟩),
                    (9, .leaf ⟨[3], [1, 2]⟩ ⟨[12], [9, 0]⟩),
                    (10, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 10, 11]⟩),
                    (11, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 11]⟩),
                    (12, .leaf ⟨[3], [1, 2]⟩ ⟨[12], [9, 0, 12]⟩),
                    (13, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 13]⟩),
                    (14, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (15, .leaf ⟨[3], [1, 2]⟩ ⟨[12, 9], [0, 15]⟩)
                  ]
                ),
                (3, .leaf ⟨[3], [4, 2, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (4, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 4]⟩),
                (5, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 5, 6]⟩),
                (6, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 6]⟩),
                (7, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 7, 8]⟩),
                (8, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 8]⟩),
                (9, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 9, 10]⟩),
                (10, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 10]⟩),
                (11, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 11]⟩),
                (12, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 12]⟩),
                (14, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 14, 15, 12]⟩),
                (15, .leaf ⟨[3], [1, 13, 0]⟩ ⟨[12], [2, 15, 12]⟩)
              ]
            ),
            (14,
              .branch 0 [
                (2, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0]⟩),
                (4, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0, 4]⟩),
                (5, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0, 5, 6]⟩),
                (6, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0, 6]⟩),
                (7, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0, 7, 8]⟩),
                (8, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 0, 8]⟩),
                (9, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0]⟩),
                (10, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 10, 11]⟩),
                (11, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 11]⟩),
                (12, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 12]⟩),
                (13, .leaf ⟨[3], [1, 14]⟩ ⟨[12, 2], [0, 13]⟩),
                (14,
                  .branch 13 [
                    (1, .leaf ⟨[3], [1, 2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (2, .leaf ⟨[3, 1], [2, 13]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (3, .leaf ⟨[3], [1, 2, 13, 3]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (4, .leaf ⟨[3, 1], [2, 13, 4]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (5, .leaf ⟨[3], [1, 2, 13, 5]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (6, .leaf ⟨[3, 1], [2, 13, 6]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (7, .leaf ⟨[3], [1, 2, 13, 7]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (8, .leaf ⟨[3], [1, 2, 13, 8]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (9, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 9, 10]⟩),
                    (10, .leaf ⟨[3, 1], [2, 13, 10]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (11, .leaf ⟨[3, 1], [2, 13, 11]⟩ ⟨[12, 9], [0, 14, 15]⟩),
                    (12, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 12]⟩),
                    (15, .leaf ⟨[3], [1, 14]⟩ ⟨[12], [2, 13, 15, 12]⟩)
                  ]
                ),
                (15, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 15]⟩)
              ]
            ),
            (15,
              .branch 0 [
                (2, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0]⟩),
                (4, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 4]⟩),
                (5, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 5, 6]⟩),
                (6, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 6]⟩),
                (7, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 7, 8]⟩),
                (8, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 8]⟩),
                (9, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0]⟩),
                (10, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 10, 11]⟩),
                (11, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 11]⟩),
                (12, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12], [9, 0, 12]⟩),
                (13, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 13]⟩),
                (14,
                  .branch 14 [
                    (0, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14]⟩),
                    (2, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14]⟩),
                    (3, .leaf ⟨[3], [4, 2, 13, 14, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                    (4, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 4]⟩),
                    (5, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 5, 6]⟩),
                    (6, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 6]⟩),
                    (7, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 7, 8]⟩),
                    (8, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 8]⟩),
                    (9, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 9]⟩),
                    (10, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 10]⟩),
                    (11, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 11]⟩),
                    (12, .leaf ⟨[3], [1, 15]⟩ ⟨[12], [2, 0, 14, 12]⟩),
                    (13, .leaf ⟨[3], [1, 15]⟩ ⟨[12, 2], [0, 14, 13]⟩)
                  ]
                ),
                (15, .leaf ⟨[3], [1, 2, 13, 14]⟩ ⟨[12, 9], [0, 15]⟩)
              ]
            )
          ]
        ),
        (13, .leaf ⟨[3, 4, 2], [13, 14, 15]⟩ ⟨[12], [9, 0, 1, 12]⟩),
        (14, .leaf ⟨[3, 4, 2, 13], [14, 15]⟩ ⟨[12], [9, 0, 1, 12]⟩)
      ]
    ),
    (4,
      .branch 3 [
        (0, .leaf ⟨[3], [0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
        (2, .leaf ⟨[3], [2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 5, 1, 12]⟩),
        (5,
          .branch 4 [
            (0, .leaf ⟨[3], [4, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
            (1, .leaf ⟨[3], [5, 6, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 1, 12]⟩),
            (3, .leaf ⟨[3], [4, 3]⟩ ⟨[12], [2, 0, 1]⟩),
            (6,
              .branch 5 [
                (0, .leaf ⟨[3], [4, 5, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
                (2, .leaf ⟨[3], [5, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 7, 1, 12]⟩),
                (3, .leaf ⟨[3], [4, 5, 3]⟩ ⟨[12], [2, 0, 1]⟩),
                (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11], [4, 5]⟩),
                (7,
                  .branch 6 [
                    (0, .leaf ⟨[3], [4, 5, 6, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
                    (1, .leaf ⟨[3], [5, 7, 8, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 1, 12]⟩),
                    (3, .leaf ⟨[3], [4, 5, 6, 3]⟩ ⟨[12], [2, 0, 1]⟩),
                    (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11], [4, 5, 6]⟩),
                    (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4], [5, 6]⟩),
                    (8,
                      .branch 7 [
                        (0, .leaf ⟨[3], [4, 5, 6, 7, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
                        (2, .leaf ⟨[3], [5, 7, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 8, 1, 12]⟩),
                        (3, .leaf ⟨[3], [4, 5, 6, 7, 3]⟩ ⟨[12], [2, 0, 1]⟩),
                        (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11], [4, 5, 6, 7]⟩),
                        (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4], [5, 6, 7]⟩),
                        (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4, 5], [6, 7]⟩),
                        (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 6, 7]⟩),
                        (10, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9], [10, 11, 4, 5, 6, 7]⟩),
                        (11, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10], [11, 4, 5, 6, 7]⟩),
                        (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 6, 7, 12]⟩),
                        (13, .leaf ⟨[3], [5, 7, 13, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 8, 1, 12]⟩),
                        (14, .leaf ⟨[3], [5, 7, 14, 15, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 8, 1, 12]⟩),
                        (15, .leaf ⟨[3], [4, 5, 6, 7, 15, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩)
                      ]
                    ),
                    (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 6]⟩),
                    (10, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9], [10, 11, 4, 5, 6]⟩),
                    (11, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10], [11, 4, 5, 6]⟩),
                    (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 6, 12]⟩),
                    (13, .leaf ⟨[3], [5, 7, 8, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 13, 14, 1, 12]⟩),
                    (14, .leaf ⟨[3], [5, 7, 8, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 14, 1, 12]⟩),
                    (15, .leaf ⟨[3], [4, 5, 6, 15, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩)
                  ]
                ),
                (8, .leaf ⟨[3], [5, 8, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 7, 1, 12]⟩),
                (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5]⟩),
                (10, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9], [10, 11, 4, 5]⟩),
                (11, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10], [11, 4, 5]⟩),
                (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 12]⟩),
                (13, .leaf ⟨[3], [5, 13, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 7, 1, 12]⟩),
                (14, .leaf ⟨[3], [5, 14, 15, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 6, 7, 1, 12]⟩),
                (15, .leaf ⟨[3], [4, 5, 15, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩)
              ]
            ),
            (7, .leaf ⟨[3], [5, 6, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 7, 1, 12]⟩),
            (8, .leaf ⟨[3], [5, 6, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 8, 1, 12]⟩),
            (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4]⟩),
            (10, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9], [10, 11, 4]⟩),
            (11, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10], [11, 4]⟩),
            (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 12]⟩),
            (13, .leaf ⟨[3], [5, 6, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 13, 14, 1, 12]⟩),
            (14, .leaf ⟨[3], [5, 6, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 14, 1, 12]⟩),
            (15, .leaf ⟨[3], [4, 15, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩)
          ]
        ),
        (6, .leaf ⟨[3], [6, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 5, 1, 12]⟩),
        (7, .leaf ⟨[3], [7, 8, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 5, 1, 12]⟩),
        (8, .leaf ⟨[3], [8, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 5, 1, 12]⟩),
        (9, .leaf ⟨[3], [9, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
        (10, .leaf ⟨[3], [10, 11, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
        (11, .leaf ⟨[3], [11, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
        (12,
          .branch 8 [
            (0, .leaf ⟨[3], [4, 5, 6, 7, 8, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩),
            (3, .leaf ⟨[3], [4, 5, 6, 7, 8, 3]⟩ ⟨[12], [2, 0, 1]⟩),
            (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11], [4, 5, 6, 7, 8]⟩),
            (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4], [5, 6, 7, 8]⟩),
            (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4, 5], [6, 7, 8]⟩),
            (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4, 5, 6], [7, 8]⟩),
            (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 6, 7, 8]⟩),
            (10, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9], [10, 11, 4, 5, 6, 7, 8]⟩),
            (11, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10], [11, 4, 5, 6, 7, 8]⟩),
            (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 6, 7, 8, 12]⟩),
            (13,
              .branch 2 [
                (1, .leaf ⟨[3], [4, 5, 6, 7, 8, 13, 0, 3]⟩ ⟨[12], [2, 1]⟩),
                (3, .leaf ⟨[3], [4, 2, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (4, .leaf ⟨[3], [4, 2]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (5, .leaf ⟨[3, 4], [2, 5, 6]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (6, .leaf ⟨[3, 4], [2, 6]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (7, .leaf ⟨[3, 4], [2, 7, 8]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (8, .leaf ⟨[3, 4], [2, 8]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (9, .leaf ⟨[3], [4, 5, 6, 7, 8, 13, 0, 3]⟩ ⟨[12], [2, 9, 10]⟩),
                (10, .leaf ⟨[3, 4], [2, 10]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (11, .leaf ⟨[3, 4], [2, 11]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (12, .leaf ⟨[3], [4, 5, 6, 7, 8, 13, 0, 3]⟩ ⟨[12], [2, 12]⟩),
                (14, .leaf ⟨[3], [4, 5, 6, 7, 8, 13, 0, 3]⟩ ⟨[12], [2, 14, 1]⟩),
                (15, .leaf ⟨[3], [4, 5, 6, 7, 8, 13, 0, 3]⟩ ⟨[12], [2, 15, 1]⟩)
              ]
            ),
            (14,
              .branch 15 [
                (2, .leaf ⟨[3, 4], [2, 13, 14, 15]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (3, .leaf ⟨[3], [4, 2, 13, 14, 15, 3]⟩ ⟨[12], [9, 0, 1, 12]⟩),
                (4, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11], [4, 5, 6, 7, 8, 14, 15]⟩),
                (5, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4], [5, 6, 7, 8, 14, 15]⟩),
                (6, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4, 5], [6, 7, 8, 14, 15]⟩),
                (7, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4, 5, 6], [7, 8, 14, 15]⟩),
                (8, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4, 5, 6, 7], [8, 14, 15]⟩),
                (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 6, 7, 8, 14, 15]⟩),
                (10, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9], [10, 11, 4, 5, 6, 7, 8, 14, 15]⟩),
                (11, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10], [11, 4, 5, 6, 7, 8, 14, 15]⟩),
                (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 4, 5, 6, 7, 8, 14, 15, 12]⟩),
                (13, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4, 5, 6, 7, 8], [14, 15, 13]⟩),
                (14, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9, 10, 11, 4, 5, 6, 7, 8], [14, 15]⟩)
              ]
            ),
            (15, .leaf ⟨[3], [4, 5, 6, 7, 8, 15, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩)
          ]
        ),
        (13, .leaf ⟨[3], [13, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 5, 1, 12]⟩),
        (14, .leaf ⟨[3], [14, 15, 0, 3]⟩ ⟨[12], [9, 10, 11, 4, 5, 1, 12]⟩),
        (15, .leaf ⟨[3], [15, 0, 3]⟩ ⟨[12], [2, 13, 14, 1]⟩)
      ]
    ),
    (5, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 5, 1, 12]⟩),
    (6, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 6, 7, 1, 12]⟩),
    (7, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 7, 1, 12]⟩),
    (8, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 8, 1, 12]⟩),
    (9, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11]⟩),
    (10, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12, 9], [10, 11]⟩),
    (12, .leaf ⟨[3], [1, 2, 0]⟩ ⟨[12], [9, 10, 11, 12]⟩),
    (13, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 13, 14, 1, 12]⟩),
    (14, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 14, 1, 12]⟩),
    (15, .leaf ⟨[3], [4, 2, 0, 3]⟩ ⟨[12], [9, 10, 11, 15, 1, 12]⟩)
  ]

set_option maxRecDepth 200000 in
theorem L30148_cert_ok : L30148_validCert [] L30148_cert = true := by decide

end PEqualNP.Outside.L_lib_30148

theorem PEqualNP.Outside.L_lib_30148 : (
  let N : List (List ℕ) := [[1, 3], [2, 12], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [0, 10], [2, 11], [0, 2], [2, 9], [0, 14], [1, 15], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_30148.L30148_validCert_sound M
    (fun v hv w hw => (hM v hv).1 w hw)
    (fun v hv => (hM v hv).2)
    PEqualNP.Outside.L_lib_30148.L30148_cert [] (fun _ h => by simp at h)
    PEqualNP.Outside.L_lib_30148.L30148_cert_ok
