import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30750

def NN : List (List ℕ) := [[1, 3], [2, 4], [5, 6], [1, 2], [0, 2], [0, 6, 7], [1, 7, 8], [0, 8, 9], [1, 9, 10], [0, 10, 11], [1, 11, 12], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [0, 1]]

def D0 : List (List ℕ) := [[2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 6, 7], [1, 7, 8], [0, 8, 9], [1, 9, 10], [0, 10, 11], [1, 11, 12], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]]

def gok (D : List (List ℕ)) (X : List ℕ) (v : ℕ) : Bool :=
  (NN.getD v []).any (fun w => X.contains w) || (D.getD v []).all (fun w => X.contains w)

def leafOK (D : List (List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 23 && B.contains 32 && A.all (fun v => !B.contains v) &&
  A.all (gok D A) && B.all (gok D B) && A.all (fun v => decide (v < 34)) &&
  B.all (fun v => decide (v < 34))

inductive T where
  | leaf (A B : List ℕ)
  | empty (v : ℕ)
  | split (v : ℕ) (X : List ℕ) (l r : T)

def check : List (List ℕ) → T → Bool
  | D, .leaf A B => leafOK D A B
  | D, .empty v => decide (v < 34) && (D.getD v []).isEmpty
  | D, .split v X l r =>
      check (D.set v ((D.getD v []).filter (fun w => X.contains w))) l &&
      check (D.set v ((D.getD v []).filter (fun w => !X.contains w))) r

def Sep (M : List (List ℕ)) : Prop := ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 32 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Inv (M D : List (List ℕ)) : Prop := ∀ v, v < 34 → ∃ w ∈ D.getD v [], w ∈ M.getD v []

theorem walkA (M : List (List ℕ)) (LA : List ℕ) (a : ℕ) (ha : a ∈ LA)
    (hA : ∀ v ∈ LA, ∃ w ∈ LA, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, p i ∈ LA := by
  choose f hf1 hf2 using hA
  let g : {v // v ∈ LA} → {v // v ∈ LA} := fun x => ⟨f x.1 x.2, hf1 x.1 x.2⟩
  refine ⟨fun i => (g^[i] ⟨a, ha⟩).1, rfl, ?_, fun i => (g^[i] ⟨a, ha⟩).2⟩
  intro i
  show (g^[i+1] ⟨a, ha⟩).1 ∈ _
  rw [Function.iterate_succ_apply']
  exact hf2 _ _

theorem extra (L K : List ℕ) (hK : K.length = 2) (hc : 3 ≤ L.toFinset.card) :
    ∃ w ∈ L, w ∉ K := by
  by_contra h
  push Not at h
  have hs : L.toFinset ⊆ K.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact h x hx
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le K
  omega

theorem closed_of_gok (M D : List (List ℕ))
    (hN : ∀ v, v < 34 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) (hI : Inv M D) (X : List ℕ)
    (h1 : X.all (gok D X) = true) (h2 : X.all (fun v => decide (v < 34)) = true) :
    ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  rw [List.all_eq_true] at h1 h2
  have hvn : v < 34 := by simpa using h2 v hv
  have hg := h1 v hv
  simp only [gok, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at hg
  rcases hg with ⟨w, hw, hwX⟩ | hall
  · exact ⟨w, hwX, hN v hvn w hw⟩
  · obtain ⟨w, hw, hwM⟩ := hI v hvn
    exact ⟨w, hall w hw, hwM⟩

theorem getD_set' (D : List (List ℕ)) (v u : ℕ) (l : List ℕ) (hu : u ≠ v) :
    (D.set v l).getD u [] = D.getD u [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right (Ne.symm hu)]

theorem getD_set_self (D : List (List ℕ)) (v : ℕ) (l : List ℕ) (hv : v < D.length) :
    (D.set v l).getD v [] = l := by
  simp [List.getD_eq_getElem?_getD, hv]

theorem inv_split (M D : List (List ℕ)) (hI : Inv M D) (v : ℕ) (X : List ℕ) :
    Inv M (D.set v ((D.getD v []).filter (fun w => X.contains w))) ∨
    Inv M (D.set v ((D.getD v []).filter (fun w => !X.contains w))) := by
  by_cases hv : v < 34
  · obtain ⟨w, hw, hwM⟩ := hI v hv
    have hlen : v < D.length := by
      by_contra hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hw
      simp at hw
    by_cases hx : X.contains w = true
    · left
      intro u hu
      by_cases huv : u = v
      · subst huv
        rw [getD_set_self D u _ hlen]
        exact ⟨w, List.mem_filter.mpr ⟨hw, hx⟩, hwM⟩
      · rw [getD_set' D v u _ huv]; exact hI u hu
    · right
      intro u hu
      by_cases huv : u = v
      · subst huv
        rw [getD_set_self D u _ hlen]
        exact ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hx⟩, hwM⟩
      · rw [getD_set' D v u _ huv]; exact hI u hu
  · left
    intro u hu
    have huv : u ≠ v := by omega
    rw [getD_set' D v u _ huv]; exact hI u hu

theorem sound (M : List (List ℕ))
    (hN : ∀ v, v < 34 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) :
    ∀ (t : T) (D : List (List ℕ)), check D t = true → Inv M D → Sep M
  | .leaf A B, D, h, hI => by
      simp only [check, leafOK, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨h0, h20⟩, hd⟩, hA⟩, hB⟩, hA19⟩, hB19⟩ := h
      have cA := closed_of_gok M D hN hI A hA hA19
      have cB := closed_of_gok M D hN hI B hB hB19
      obtain ⟨p, hp0, hp1, hp2⟩ := walkA M A 23 (by simpa using h0) cA
      obtain ⟨q, hq0, hq1, hq2⟩ := walkA M B 32 (by simpa using h20) cB
      refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, ?_⟩
      intro i j hij
      rw [List.all_eq_true] at hd
      have h1 := hd (p i) (hp2 i)
      rw [hij] at h1
      have h2 := hq2 j
      simp [h2] at h1
  | .empty v, D, h, hI => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨w, hw, -⟩ := hI v h.1
      rw [h.2] at hw
      cases hw
  | .split v X l r, D, h, hI => by
      simp only [check, Bool.and_eq_true] at h
      rcases inv_split M D hI v X with h1 | h1
      · exact sound M hN l _ h.1 h1
      · exact sound M hN r _ h.2 h1

theorem inv0 (M : List (List ℕ))
    (hN : ∀ v, v < 34 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 34 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 34 → ∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) : Inv M D0 := by
  intro v hv
  interval_cases v
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 0 []) (NN.getD 0 []) (by decide) (hcard 0 (by norm_num))
    have hr := hrange 0 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 1 []) (NN.getD 1 []) (by decide) (hcard 1 (by norm_num))
    have hr := hrange 1 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 2 []) (NN.getD 2 []) (by decide) (hcard 2 (by norm_num))
    have hr := hrange 2 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 3 []) (NN.getD 3 []) (by decide) (hcard 3 (by norm_num))
    have hr := hrange 3 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 4 []) (NN.getD 4 []) (by decide) (hcard 4 (by norm_num))
    have hr := hrange 4 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega
  · exact ⟨0, by simp [D0], hN 5 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 6 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 7 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 8 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 9 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 10 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 11 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 12 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 13 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 14 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 15 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 16 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 17 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 18 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 19 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 20 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 21 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 22 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 23 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 24 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 25 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 26 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 27 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 28 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 29 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨1, by simp [D0], hN 30 (by norm_num) 1 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 31 (by norm_num) 0 (by simp [NN])⟩
  · exact ⟨0, by simp [D0], hN 32 (by norm_num) 0 (by simp [NN])⟩
  · obtain ⟨w, hwM, hwN⟩ := extra (M.getD 33 []) (NN.getD 33 []) (by decide) (hcard 33 (by norm_num))
    have hr := hrange 33 (by norm_num) w hwM
    refine ⟨w, ?_, hwM⟩
    simp [D0, NN] at hwN hr ⊢
    omega

def tree : T :=
  (.split 33 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
   (.leaf [0, 1, 2, 5, 23] [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33])
   (.split 33 [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
    (.leaf [0, 1, 2, 6, 23] [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33])
    (.split 33 [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
     (.leaf [0, 1, 4, 23] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33])
     (.split 4 [1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
      (.leaf [0, 2, 3, 5, 23] [1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33])
      (.split 1 [1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
       (.leaf [0, 2, 3, 5, 23] [1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33])
       (.split 33 [2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
        (.leaf [0, 1, 3, 5, 23] [2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33])
        (.leaf [23, 24, 25, 26, 27, 28, 29, 30, 31, 33] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 32])))))))

theorem tree_ok : check D0 tree = true := by decide +kernel

theorem main (M : List (List ℕ))
    (hN : ∀ v, v < 34 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 34 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 34 → ∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) : Sep M :=
  sound M hN tree D0 tree_ok (inv0 M hN hcard hrange)

end PEqualNP.Outside.L_lib_30750

open PEqualNP.Outside.L_lib_30750 in
theorem PEqualNP.Outside.L_lib_30750 : let N : List (List ℕ) := [[1, 3], [2, 4], [5, 6], [1, 2], [0, 2], [0, 6, 7], [1, 7, 8], [0, 8, 9], [1, 9, 10], [0, 10, 11], [1, 11, 12], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [0, 1]]
∀ M : List (List ℕ), M.length = 34 →
  (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 32 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen hM
  exact main M (fun v hv w hw => (hM v hv).1 w hw) (fun v hv => (hM v hv).2.2) (fun v hv => (hM v hv).2.1)
