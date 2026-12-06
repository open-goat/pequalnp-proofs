import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31281

def Nl : List (List ℕ) := [[1, 3], [2, 8], [0, 10], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 37 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 37) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 37 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
  obtain ⟨_, h2, h3⟩ := h v hv
  by_contra hne
  push_neg at hne
  have hsub : (M.getD v []).toFinset ⊆ (Nl.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨hw1, hw2⟩ := h2 w hw
    by_contra hc
    exact hne w hw1 hw2 hc hw
  have hc := Finset.card_le_card hsub
  have hl : (Nl.getD v []).toFinset.card ≤ 2 := by
    exact (List.toFinset_card_le _).trans hN
  omega

def Y0 (v : ℕ) : List ℕ := (List.range 37).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 37).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

theorem init (M : List (List ℕ)) (h : Hyp M) : AK M K0 := by
  intro x hx
  simp only [K0, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  obtain ⟨v, ⟨hv, hN⟩, rfl⟩ := hx
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h v hv hN
  refine ⟨w, ?_, hwM⟩
  simp only [Y0, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', List.contains_iff_mem]
  refine ⟨hw, hwv, ?_⟩
  simpa using hwN

theorem split {M : List (List ℕ)} {K : List (ℕ × List ℕ)} {G : Prop} (hK : AK M K) (v : ℕ)
    (Y Y1 Y2 : List ℕ) (hm : K.contains (v, Y) = true)
    (hs : Y.all (fun w => Y1.contains w || Y2.contains w) = true)
    (H1 : AK M ((v, Y1) :: K) → G) (H2 : AK M ((v, Y2) :: K) → G) : G := by
  have hm' : (v, Y) ∈ K := by simpa using hm
  obtain ⟨w, hwY, hwM⟩ := hK _ hm'
  have := List.all_eq_true.1 hs w hwY
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h1 | h2
  · refine H1 ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h1, hwM⟩
    · exact hK x hx
  · refine H2 ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h2, hwM⟩
    · exact hK x hx

def cl (K : List (ℕ × List ℕ)) (X : List ℕ) : Bool :=
  X.all (fun v => (decide (v < 37) && (Nl.getD v []).any (fun w => X.contains w)) ||
    K.any (fun f => f.1 == v && f.2.all (fun w => X.contains w)))

theorem cl_ok (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (X : List ℕ)
    (hc : cl K X = true) : ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  have := List.all_eq_true.1 hc v hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem, List.all_eq_true, beq_iff_eq] at this
  rcases this with ⟨hv24, w, hwN, hwX⟩ | ⟨f, hf, rfl, hsub⟩
  · exact ⟨w, hwX, (h v hv24).1 w hwN⟩
  · obtain ⟨w, hwY, hwM⟩ := hK f hf
    exact ⟨w, hsub w hwY, hwM⟩

def chk (K : List (ℕ × List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 12 && B.contains 36 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 36 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  simp only [chk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨h4, h7⟩, hd⟩, hA'⟩, hB'⟩ := hc
  have hA := cl_ok M h hK A hA'
  have hB := cl_ok M h hK B hB'
  let f : ℕ → ℕ := fun v => if hv : v ∈ A then Classical.choose (hA v hv) else v
  let g : ℕ → ℕ := fun v => if hv : v ∈ B then Classical.choose (hB v hv) else v
  have hf : ∀ v ∈ A, f v ∈ A ∧ f v ∈ M.getD v [] := fun v hv => by
    simp only [f, dif_pos hv]; exact Classical.choose_spec (hA v hv)
  have hg : ∀ v ∈ B, g v ∈ B ∧ g v ∈ M.getD v [] := fun v hv => by
    simp only [g, dif_pos hv]; exact Classical.choose_spec (hB v hv)
  have hp : ∀ i, f^[i] 12 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 36 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 12, fun i => g^[i] 36, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_31281

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_31281 : (
  let N : List (List ℕ) := [[1, 3], [2, 8], [0, 10], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 1]]
  ∀ M : List (List ℕ), M.length = 37 →
    (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 36 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M hlen h
  have hK := L_lib_31281.init M h
  refine L_lib_31281.split hK 35 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [0, 3, 8, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [0, 1, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 35 [0, 3, 8, 9] [3] [0, 8, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [0, 1, 5, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 34 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36] [2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] [1, 3, 8, 9, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [0, 1, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 34 [1, 3, 8, 9, 36] [3] [1, 8, 9, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [0, 1, 5, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 33 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36] [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 7, 8, 9, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] [0, 1, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36] [2, 3, 4, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [1, 5, 8, 9, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 1, 5, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 32 [1, 5, 8, 9, 34, 35, 36] [5] [1, 8, 9, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 1, 3, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 7 [0, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 3, 4, 5, 6, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [8, 9, 10, 11, 17, 19, 20, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [1, 2, 8, 10, 11, 17, 19, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 7 [8, 9, 10, 11, 17, 19, 20, 35, 36] [8, 9, 36] [10, 11, 17, 19, 20, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [0, 3, 4, 5, 6, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 7 [10, 11, 17, 19, 20, 35] [19, 20] [10, 11, 17, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 12, 14, 15, 16, 19, 20, 23, 24, 27, 28, 30] [1, 2, 8, 9, 10, 11, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 7 [10, 11, 17, 35] [17] [10, 11, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 10, 11, 12, 13, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 33] [0, 3, 4, 5, 6, 7, 14, 16, 17, 18, 24, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 7 [10, 11, 35] [35] [10, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 27, 29, 30, 31, 33] [0, 3, 4, 5, 6, 7, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 31 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36] [2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] [0, 3, 7, 8, 9, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [0, 1, 7, 8, 9, 32, 34, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 29 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36] [2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 3, 7, 8, 9, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] [0, 1, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 29 [0, 3, 7, 8, 9, 31, 32, 33, 34, 35, 36] [3] [0, 7, 8, 9, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] [0, 1, 5, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 30 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36] [2, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] [1, 3, 4, 5, 8, 9, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] [0, 1, 4, 5, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 28 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36] [2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] [1, 3, 8, 9, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 36 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 5, 6, 9, 12] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 6 [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 3, 4, 5, 8, 9, 12, 13, 14, 16, 17, 18, 21, 22, 24, 27, 28, 29, 30, 33, 34] [1, 10, 11, 15, 19, 20, 23, 25, 26, 31, 32, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 8, 9, 12, 13, 14, 16, 17, 18, 21, 22, 24, 27, 28, 29, 30, 33, 34] [1, 2, 10, 11, 15, 25, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 6 [1, 10, 11, 15, 19, 20, 23, 25, 26, 31, 32, 35, 36] [15, 20, 23, 25, 26, 32] [1, 10, 11, 19, 31, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 9, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32] [1, 2, 7, 8, 10, 11, 13, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 6 [1, 10, 11, 19, 31, 35, 36] [35, 36] [1, 10, 11, 19, 31] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 8, 10, 11, 12, 13, 20, 21, 26, 27, 32, 33] [0, 3, 4, 5, 6, 14, 22, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 6 [1, 10, 11, 19, 31] [19] [1, 10, 11, 31] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 12, 14, 15, 16, 19, 20, 23, 24, 27, 28, 30] [1, 2, 7, 8, 9, 10, 11, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 6 [1, 10, 11, 31] [31] [1, 10, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 12, 14, 16, 17, 18, 20, 22, 26, 29, 30, 31, 32, 33, 34] [1, 2, 8, 10, 11, 19, 21, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 25 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [0, 8, 9, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 1, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [1, 7, 8, 9, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] [0, 1, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 9 [1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 8, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 33, 34, 35] [3, 4, 5, 6, 7, 14, 15, 16, 17, 24, 25, 26, 32, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 33, 34, 35] [0, 2, 3, 4, 5, 6, 7, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 9 [3, 4, 5, 6, 7, 14, 15, 16, 17, 24, 25, 26, 32, 36] [5, 7, 15, 16, 17, 24, 25] [3, 4, 6, 14, 26, 32, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 31, 34, 35] [0, 2, 3, 4, 6, 14, 20, 28, 29, 30, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 9 [3, 4, 6, 14, 26, 32, 36] [6, 36] [3, 4, 14, 26, 32] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 10, 11, 12, 16, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32] [1, 6, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 9 [3, 4, 14, 26, 32] [26] [3, 4, 14, 32] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 5, 8, 9, 12, 13, 16, 17, 19, 22, 23, 26, 27, 28, 29, 34, 35] [0, 2, 3, 4, 7, 10, 14, 18, 20, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 9 [3, 4, 14, 32] [32] [3, 4, 14] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 7, 8, 9, 12, 13, 15, 18, 19, 21, 29, 31, 32, 33, 35] [0, 2, 3, 4, 6, 10, 20, 23, 24, 27, 28, 30, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 9 [3, 4, 14] [14] [3, 4] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 25, 28, 29, 30, 31, 33] [0, 2, 3, 4, 6, 7, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 8 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 25, 27, 28, 29, 31, 34, 35] [0, 3, 4, 5, 6, 7, 18, 20, 21, 26, 30, 32, 33, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 25, 27, 28, 29, 31, 34, 35] [0, 2, 3, 4, 7, 18, 26, 30, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 8 [0, 3, 4, 5, 6, 7, 18, 20, 21, 26, 30, 32, 33, 36] [6, 7, 20, 21, 36] [0, 3, 4, 5, 18, 26, 30, 32, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 10, 12, 13, 14, 17, 18, 25, 26, 29, 30, 33, 34] [1, 6, 7, 8, 11, 19, 20, 21, 22, 23, 31, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 8 [0, 3, 4, 5, 18, 26, 30, 32, 33] [32, 33] [0, 3, 4, 5, 18, 26, 30] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 5, 6, 7, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28] [1, 8, 11, 32, 33, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 8 [0, 3, 4, 5, 18, 26, 30] [5] [0, 3, 4, 18, 26, 30] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 10, 12, 20, 22, 23, 24, 26, 32, 34] [1, 5, 6, 7, 8, 11, 13, 15, 16, 17, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 8 [0, 3, 4, 18, 26, 30] [26] [0, 3, 4, 18, 30] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 5, 6, 12, 14, 17, 18, 21, 22, 23, 24, 29, 30, 32] [1, 8, 10, 11, 15, 19, 26, 27, 31, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 8 [0, 3, 4, 18, 30] [30] [0, 3, 4, 18] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 6, 9, 10, 12, 13, 14, 16, 17, 18, 20, 22, 24] [1, 7, 8, 11, 15, 19, 21, 27, 30, 31, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 8 [0, 3, 4, 18] [18] [0, 3, 4] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 9, 12, 13, 14, 15, 16, 24, 25, 26, 27, 28, 32, 34] [1, 6, 7, 8, 10, 11, 17, 18, 19, 21, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [1, 8, 9, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [0, 1, 8, 9, 32, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 0 [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 6, 7, 10, 12, 14, 16, 18, 19, 20, 22, 23, 24, 27, 28, 29, 30, 32, 34] [4, 5, 8, 9, 11, 13, 15, 17, 21, 25, 26, 31, 33, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 6, 7, 10, 12, 14, 16, 18, 19, 20, 22, 23, 24, 27, 28, 29, 30, 32, 34] [1, 3, 4, 5, 8, 9, 11, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 0 [4, 5, 8, 9, 11, 13, 15, 17, 21, 25, 26, 31, 33, 35, 36] [13, 21, 25, 26, 31, 33] [4, 5, 8, 9, 11, 15, 17, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 12, 13, 14, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 31, 32, 33, 34] [1, 2, 5, 7, 8, 10, 11, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 0 [4, 5, 8, 9, 11, 15, 17, 35, 36] [15, 35, 36] [4, 5, 8, 9, 11, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 5, 7, 9, 10, 11, 12, 13, 19, 20, 21, 23, 25, 27, 32, 33] [0, 15, 16, 22, 24, 28, 29, 30, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 0 [4, 5, 8, 9, 11, 17] [8, 9] [4, 5, 11, 17] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 5, 7, 10, 11, 12, 13, 17, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31] [0, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 0 [4, 5, 11, 17] [17] [4, 5, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 3, 5, 7, 9, 10, 11, 12, 13, 15, 22, 23, 27, 29, 30, 31] [0, 17, 18, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 1 [0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 31, 33] [0, 3, 4, 5, 9, 10, 22, 23, 28, 29, 30, 32, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 31, 33] [0, 2, 3, 4, 9, 10, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 1 [0, 3, 4, 5, 9, 10, 22, 23, 28, 29, 30, 32, 34, 35, 36] [5, 22, 23, 28, 29, 34, 35] [0, 3, 4, 9, 10, 30, 32, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 5, 6, 7, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 28, 29, 31, 33, 34, 35] [0, 2, 3, 4, 18, 20, 24, 25, 26, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 1 [0, 3, 4, 9, 10, 30, 32, 36] [10, 30, 36] [0, 3, 4, 9, 32] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 4, 5, 6, 7, 8, 12, 17, 18, 19, 20, 24, 34] [1, 10, 11, 13, 27, 30, 31, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 1 [0, 3, 4, 9, 32] [32] [0, 3, 4, 9] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 7, 12, 13, 16, 17, 18, 19, 20, 21, 23, 25, 28, 29, 32, 33, 35] [0, 2, 3, 4, 8, 9, 10, 14, 24, 26, 30, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 27 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36] [2, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] [0, 3, 4, 5, 7, 8, 9, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] [0, 1, 3, 4, 5, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 4 [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 3, 8, 9, 12, 14, 17, 18, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32] [1, 6, 7, 10, 11, 13, 15, 16, 19, 25, 26, 29, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 8, 9, 12, 14, 17, 18, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32] [1, 2, 10, 11, 15, 29, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 4 [1, 6, 7, 10, 11, 13, 15, 16, 19, 25, 26, 29, 33, 34, 35, 36] [13, 15, 16, 26, 29, 34] [1, 6, 7, 10, 11, 19, 25, 33, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 8, 9, 12, 13, 14, 15, 16, 17, 18, 26, 29, 30, 32, 34] [1, 2, 5, 7, 10, 11, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 4 [1, 6, 7, 10, 11, 19, 25, 33, 35, 36] [19, 35, 36] [1, 6, 7, 10, 11, 25, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 8, 9, 10, 11, 12, 13, 15, 16, 17, 22, 23, 24, 25, 26, 27, 33] [0, 3, 4, 19, 20, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 4 [1, 6, 7, 10, 11, 25, 33] [25] [1, 6, 7, 10, 11, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 6, 10, 11, 12, 13, 17, 18, 19, 23, 27, 28, 29, 30, 31, 33] [0, 3, 4, 8, 9, 14, 15, 16, 25, 26, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 4 [1, 6, 7, 10, 11, 33] [33] [1, 6, 7, 10, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 8, 9, 12, 17, 18, 19, 20, 28, 31, 32, 33, 34] [1, 2, 5, 10, 11, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 23 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [0, 5, 7, 8, 9, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [0, 1, 7, 8, 9, 25, 31, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [0, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 24, 25, 26, 28, 32, 34] [2, 5, 6, 7, 10, 11, 17, 21, 22, 23, 27, 29, 30, 31, 33, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 24, 25, 26, 28, 32, 34] [1, 2, 5, 6, 7, 10, 11, 17, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [2, 5, 6, 7, 10, 11, 17, 21, 22, 23, 27, 29, 30, 31, 33, 35, 36] [21, 22, 29, 30, 31, 33] [2, 5, 6, 7, 10, 11, 17, 23, 27, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 9, 12, 13, 14, 21, 22, 25, 26, 29, 30, 31, 32, 33, 34] [1, 2, 6, 10, 11, 18, 19, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [2, 5, 6, 7, 10, 11, 17, 23, 27, 35, 36] [35, 36] [2, 5, 6, 7, 10, 11, 17, 23, 27] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21] [0, 3, 9, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [2, 5, 6, 7, 10, 11, 17, 23, 27] [17] [2, 5, 6, 7, 10, 11, 23, 27] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 10, 11, 12, 13, 15, 20, 21, 22, 23, 27, 28, 29, 30, 31, 35] [0, 3, 8, 9, 17, 18, 25, 26, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [2, 5, 6, 7, 10, 11, 23, 27] [27] [2, 5, 6, 7, 10, 11, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 7, 8, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 29, 31, 32, 33] [0, 3, 18, 27, 28, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [2, 5, 6, 7, 10, 11, 23] [23] [2, 5, 6, 7, 10, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 12, 13, 14, 20, 21, 22, 23, 24, 29, 30, 34] [1, 2, 4, 5, 6, 9, 10, 11, 15, 16, 17, 18, 19, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 3, 4, 12, 13, 14, 17, 18, 19, 20, 25, 26, 28, 29, 30] [2, 7, 8, 9, 10, 11, 15, 16, 21, 22, 23, 24, 27, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 12, 13, 14, 17, 18, 19, 20, 25, 26, 28, 29, 30] [1, 2, 8, 9, 10, 11, 15, 21, 23, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [2, 7, 8, 9, 10, 11, 15, 16, 21, 22, 23, 24, 27, 31, 32, 33, 34, 35, 36] [9, 21, 22, 24, 32, 34] [2, 7, 8, 10, 11, 15, 16, 23, 27, 31, 33, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 9, 12, 20, 21, 22, 24, 26, 32, 34] [1, 2, 7, 10, 11, 14, 15, 16, 17, 23, 27, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [2, 7, 8, 10, 11, 15, 16, 23, 27, 31, 33, 35, 36] [15, 16, 23, 27] [2, 7, 8, 10, 11, 31, 33, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 12, 14, 15, 16, 19, 20, 23, 24, 27, 28, 30] [1, 2, 7, 8, 9, 10, 11, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [2, 7, 8, 10, 11, 31, 33, 35, 36] [8, 36] [2, 7, 10, 11, 31, 33, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 7, 10, 11, 12, 13, 15, 18, 19, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35] [0, 3, 4, 5, 8, 9, 16, 22, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [2, 7, 10, 11, 31, 33, 35] [31] [2, 7, 10, 11, 33, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 6, 7, 10, 11, 12, 13, 19, 21, 22, 23, 24, 25] [0, 3, 4, 5, 9, 18, 20, 31, 32, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [2, 7, 10, 11, 33, 35] [33] [2, 7, 10, 11, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 6, 9, 10, 11, 12, 13, 14, 15, 17, 22, 23, 24, 25, 27, 29, 31] [0, 3, 4, 5, 19, 20, 33, 34, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [2, 7, 10, 11, 35] [35] [2, 7, 10, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 6, 7, 10, 11, 12, 13, 15, 17, 20, 21, 24, 25, 29, 33] [0, 3, 4, 5, 14, 16, 18, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 19 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18] [0, 3, 7, 8, 9, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [0, 1, 3, 8, 9, 22, 34, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 19 [0, 3, 7, 8, 9, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [3] [0, 7, 8, 9, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [0, 1, 6, 7, 8, 9, 28, 32, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 17 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [0, 8, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17] [0, 1, 8, 9, 18, 20, 21, 22, 24, 25, 26, 28, 30, 32, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [1, 3, 4, 5, 8, 9, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [0, 1, 5, 8, 9, 21, 23, 30, 31, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [1, 3, 4, 5, 6, 7, 8, 9, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [0, 1, 3, 4, 5, 7, 8, 9, 24, 25, 30, 32, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 15 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 5, 6, 10, 11, 12, 13, 14] [0, 3, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 4, 5, 6, 10, 11, 12, 13, 14, 15] [0, 1, 7, 8, 9, 20, 21, 23, 34, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 15 [0, 3, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [3] [0, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 10, 11, 12, 13, 14, 15] [0, 1, 7, 8, 9, 16, 17, 19, 21, 26, 27, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 21 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [12, 13, 14, 15, 16, 17, 18, 19, 20] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 22, 23, 24, 25, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 13, 26, 27, 29, 30, 31, 36] [3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 32, 33, 34, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 23, 24, 32, 33, 34] [1, 2, 13, 26, 27, 29, 30, 31, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 32, 33, 34, 35] [8, 19, 34, 35] [3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 32, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] [1, 2, 8, 19, 34, 35, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 32, 33] [3, 17, 23] [4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 28, 32, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32] [1, 2, 3, 13, 17, 23, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 28, 32, 33] [15, 32, 33] [4, 5, 6, 7, 9, 11, 12, 14, 16, 18, 20, 21, 22, 24, 25, 28] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30] [1, 2, 15, 32, 33, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [4, 5, 6, 7, 9, 11, 12, 14, 16, 18, 20, 21, 22, 24, 25, 28] [16] [4, 5, 6, 7, 9, 11, 12, 14, 18, 20, 21, 22, 24, 25, 28] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 32, 34] [1, 2, 8, 16, 17, 27, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [4, 5, 6, 7, 9, 11, 12, 14, 18, 20, 21, 22, 24, 25, 28] [25] [4, 5, 6, 7, 9, 11, 12, 14, 18, 20, 21, 22, 24, 28] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 19, 20, 22, 23, 24, 26, 27, 28, 30, 33, 34] [1, 2, 8, 25, 29, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [4, 5, 6, 7, 9, 11, 12, 14, 18, 20, 21, 22, 24, 28] [9] [4, 5, 6, 7, 11, 12, 14, 18, 20, 21, 22, 24, 28] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 19, 20, 23, 24, 25, 26, 27, 28, 31, 32] [1, 2, 9, 13, 33, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 13 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 7, 10, 11, 12] [0, 5, 6, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 3, 4, 7, 10, 11, 12, 13] [0, 1, 8, 9, 15, 16, 21, 23, 24, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 18 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [11, 12, 13, 14, 15, 16, 17] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [11, 12, 13, 14, 15, 16, 17, 18] [0, 2, 3, 4, 5, 6, 8, 9, 19, 20, 22, 23, 24, 26, 30, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 6, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [2, 6, 10, 11, 12, 13, 14] [0, 1, 8, 9, 15, 17, 18, 19, 24, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [11, 12, 13, 14, 15, 16] [0, 2, 3, 4, 7, 8, 18, 19, 20, 29, 30, 31, 32, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [10, 11] [1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [10, 11, 12] [0, 1, 3, 4, 5, 8, 9, 14, 17, 18, 21, 22, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 9 [3, 4] [3] [4] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_31281.split hK 0 [4, 5, 11] [4, 5] [11] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_31281.leaf M h hK [0, 2, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 28, 30, 32, 33, 34] [1, 3, 8, 9, 10, 11, 36] (by decide)
    intro hK
    exact L_lib_31281.leaf M h hK [0, 11, 12, 18, 23, 24, 25, 26, 28, 30] [1, 3, 5, 8, 9, 13, 15, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [2, 5, 6, 7, 10, 11] [2, 6, 7] [5, 10, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 4, 5, 8, 9, 10, 11, 12, 13, 15, 21, 22, 23, 25, 26, 27, 28, 29] [0, 2, 3, 6, 7, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [5, 10, 11] [10] [5, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 4, 5, 7, 8, 9, 12, 13, 15, 19, 20, 21, 23, 24, 25, 29, 31, 32, 33, 34, 35] [0, 3, 10, 16, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 3 [5, 11] [11] [5] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 11, 12, 14, 18, 20, 21, 22, 24, 26, 29, 30] [1, 4, 5, 6, 7, 8, 9, 16, 17, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 4 [1, 6, 7, 10, 11] [1, 10, 11] [6, 7] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 5, 6, 12, 13, 14, 19, 20, 26, 29, 30, 32] [1, 4, 8, 9, 10, 11, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 4 [6, 7] [7] [6] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 2, 3, 5, 6, 10, 11, 12, 13, 14, 17, 18, 26, 28, 29, 30, 33, 34] [1, 4, 7, 8, 9, 22, 23, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [2, 7, 10, 11] [2, 10] [7, 11] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 4, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 21, 32, 33, 34, 35] [0, 2, 3, 5, 10, 14, 18, 22, 23, 24, 28, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 5 [7, 11] [11] [7] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 5, 10, 11, 12, 16, 18, 23, 24, 26, 29, 30, 31, 32, 33, 34] [1, 4, 6, 7, 8, 9, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 6 [1, 10, 11] [1, 11] [10] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 4, 6, 8, 9, 11, 12, 13, 16, 17, 20, 21, 27, 29, 33] [0, 2, 3, 5, 7, 10, 18, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [4, 5, 6, 7, 11, 12, 14, 18, 20, 21, 22, 24, 28] [7, 11, 12, 20, 21, 28] [4, 5, 6, 14, 18, 22, 24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [1, 2, 7, 8, 11, 12, 13, 16, 17, 19, 20, 21, 28, 29, 32, 33, 34, 35] [0, 3, 4, 5, 6, 10, 22, 25, 26, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [4, 5, 6, 14, 18, 22, 24] [4] [5, 6, 14, 18, 22, 24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 5, 6, 7, 10, 11, 12, 15, 16, 19, 20, 21, 22, 24, 28, 30, 31, 32] [1, 2, 4, 8, 9, 13, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [5, 6, 14, 18, 22, 24] [14] [5, 6, 18, 22, 24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 9, 10, 11, 12, 18, 19, 20, 21, 22, 23, 24, 28] [1, 2, 13, 14, 15, 17, 26, 27, 29, 31, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [5, 6, 18, 22, 24] [6] [5, 18, 22, 24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 7, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 33, 34] [1, 2, 6, 8, 13, 26, 27, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [5, 18, 22, 24] [18] [5, 22, 24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 10, 11, 12, 14, 15, 16, 22, 24, 32, 34] [1, 2, 7, 8, 9, 17, 18, 19, 20, 21, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [5, 22, 24] [22] [5, 24] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_31281.split hK 7 [10, 11] [10] [11] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_31281.leaf M h hK [1, 2, 12, 13, 14, 15, 18, 19, 22, 23, 31] [0, 3, 4, 5, 6, 7, 10, 16, 20, 34, 36] (by decide)
    intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 11, 12, 16, 18, 19, 20, 25, 26, 27, 28, 31, 32] [1, 2, 8, 15, 22, 23, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 7 [10, 11] [10] [11] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_31281.split hK 2 [5, 24] [5] [24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_31281.leaf M h hK [0, 3, 4, 6, 7, 10, 12, 13, 14, 17, 18, 23, 24, 30, 31, 32] [1, 2, 5, 9, 11, 15, 19, 21, 36] (by decide)
    intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 10, 12, 13, 14, 18, 20, 21, 22, 34] [1, 2, 8, 11, 15, 17, 23, 24, 25, 31, 36] (by decide)
  intro hK
  refine L_lib_31281.split hK 2 [5, 24] [5] [24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31281.leaf M h hK [0, 3, 4, 6, 7, 11, 12, 17, 18, 23, 24, 25, 26, 27, 28, 31, 32, 34] [1, 2, 5, 8, 19, 21, 36] (by decide)
  intro hK
  exact L_lib_31281.leaf M h hK [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 34] [1, 2, 24, 25, 36] (by decide)
