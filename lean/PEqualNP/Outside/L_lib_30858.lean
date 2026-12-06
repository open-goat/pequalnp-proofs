import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30858

def Nl : List (List ℕ) := [[1, 9], [2, 13], [3, 15], [4, 17], [5, 18], [6, 19], [7, 20], [8, 22], [0, 23], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [2, 3], [3, 16], [3, 4], [4, 5], [5, 6], [6, 7], [7, 21], [7, 8], [0, 8], [0, 24], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 25 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 25) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 25 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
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

def Y0 (v : ℕ) : List ℕ := (List.range 25).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 25).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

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
  X.all (fun v => (decide (v < 25) && (Nl.getD v []).any (fun w => X.contains w)) ||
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
  A.contains 3 && B.contains 21 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 21 ∧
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
  have hp : ∀ i, f^[i] 3 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 21 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 3, fun i => g^[i] 21, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_30858

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_30858 : (
let N : List (List ℕ) := [[1, 9], [2, 13], [3, 15], [4, 17], [5, 18], [6, 19], [7, 20], [8, 22], [0, 23], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [2, 3], [3, 16], [3, 4], [4, 5], [5, 6], [6, 7], [7, 21], [7, 8], [0, 8], [0, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  have hK := L_lib_30858.init M h
  refine L_lib_30858.split hK 24 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [2,4,6,8,9,10,11,12,15,16,18,20,21,23] [3,5,7,13,14,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,13,14,17,19,22] [2,4,6,8,9,10,11,12,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 12 [0,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24] [0,3,5,7,9,10,11,13,14,17,19,22] [4,6,8,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,13,14,17,19,22] [1,2,4,6,8,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 1 [0,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24] [4,6,8,11,12,15,16,18,20,21,23,24] [0,3,5,7,9,10,14,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,13,17,19,22] [1,4,6,8,11,12,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 24 [3,5,7,13,14,17,19,22] [13] [3,5,7,14,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,9,10,11,14,17,19,22] [2,4,6,8,13,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 23 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] [2,4,6,8,10,11,12,15,16,18,20,21] [1,3,5,7,9,13,14,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,9,13,14,17,19,22,24] [2,4,6,8,10,11,12,15,16,18,20,21,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 23 [1,3,5,7,9,13,14,17,19,22] [9] [1,3,5,7,13,14,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,11,12,13,14,17,19,22] [2,4,6,8,9,10,15,16,18,20,21,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 14 [0,1,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24] [1,4,6,8,13,15,16,18,20,21,23,24] [0,5,7,9,10,11,12,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,17,19,22] [1,4,6,8,13,14,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 14 [0,5,7,9,10,11,12,17,19,22] [12] [0,5,7,9,10,11,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,15,17,18,22] [1,8,12,13,14,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,22,23,24] [0,2,4,6,9,10,11,12,15,16,18,20] [1,3,5,13,14,17,19,22,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,8,13,14,17,19,22,23,24] [0,2,4,6,9,10,11,12,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [1,3,5,13,14,17,19,22,23,24] [1] [3,5,13,14,17,19,22,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [3,5,7,8,14,17,19,22,23,24] [1,2,4,6,9,10,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [3,5,13,14,17,19,22,23,24] [22] [3,5,13,14,17,19,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,8,11,12,13,14,17,19,23,24] [0,2,4,6,9,10,15,16,18,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [3,5,13,14,17,19,23,24] [24] [3,5,13,14,17,19,23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,8,13,14,17,19,22,23] [0,2,4,6,9,10,15,16,18,20,21,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24] [1,3,5,7,12,13,14,17,19,23,24] [2,4,6,9,10,11,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,12,13,14,17,19,22,23,24] [0,2,4,6,8,9,10,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [2,4,6,9,10,11,15,16,18,20,21] [11] [2,4,6,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,11,13,14,17,19,22] [0,2,4,6,8,9,10,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [2,4,6,9,10,15,16,18,20,21] [2] [4,6,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,2,3,5,7,13,14,17,19,22] [0,4,6,8,9,10,11,12,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 13 [0,1,3,4,5,6,7,8,9,10,11,12,15,16,17,18,19,20,21,22,23,24] [1,4,6,8,12,16,18,20,21,23,24] [0,3,5,7,9,10,11,15,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,15,17,19,22] [1,4,6,8,12,13,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 13 [0,3,5,7,9,10,11,15,17,19,22] [15] [0,3,5,7,9,10,11,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,17,19,22] [1,4,6,8,13,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 24 [3,5,7,14,17,19,22] [14] [3,5,7,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,9,10,11,12,13,17,19,22] [2,4,6,8,14,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [3,5,13,14,17,19,23] [14] [3,5,13,17,19,23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [3,5,7,8,17,19,22,23,24] [0,1,2,4,6,9,10,14,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 23 [1,3,5,7,13,14,17,19,22] [14] [1,3,5,7,13,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,9,10,11,13,17,19,22] [2,4,6,8,14,15,16,18,20,21,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 13 [0,3,5,7,9,10,11,17,19,22] [11] [0,3,5,7,9,10,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,14,17,18,22] [1,8,11,12,13,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 8 [1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24] [2,4,6,9,10,12,15,16,18,20,21] [1,3,5,7,11,13,14,17,19,22,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,13,14,17,19,22,24] [2,4,6,8,9,10,12,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 8 [1,3,5,7,11,13,14,17,19,22,24] [11] [1,3,5,7,13,14,17,19,22,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,9,13,14,17,19,22,24] [2,4,6,8,11,12,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [3,5,13,17,19,23] [23] [3,5,13,17,19] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,8,13,14,17,19,22,24] [0,2,4,6,9,10,15,16,18,20,21,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 8 [1,3,5,7,13,14,17,19,22,24] [14] [1,3,5,7,13,17,19,22,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,9,10,11,12,13,17,19,22] [2,4,6,8,14,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 11 [0,2,3,4,5,6,7,8,9,10,13,14,15,16,17,18,19,20,21,22,23,24] [0,3,5,7,9,10,13,14,17,19,22] [2,4,6,8,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,13,14,17,19,22] [1,2,4,6,8,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 7 [0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24] [1,3,5,11,13,14,17,19,23,24] [0,2,4,6,9,10,12,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,11,13,14,17,19,23,24] [0,2,4,6,8,9,10,12,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 7 [0,2,4,6,9,10,12,15,16,18,20,21] [12] [0,2,4,6,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,12,13,14,17,19] [0,2,4,6,8,9,10,15,16,18,20,21,22,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 19 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,24] [1,3,5,8,11,13,14,17,22,23,24] [0,2,4,9,10,12,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,22,23,24] [0,2,4,6,7,9,10,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 19 [0,2,4,9,10,12,15,16,18,20,21] [12] [0,2,4,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,11,12,13,14,17,19,23,24] [0,2,4,6,7,9,10,15,16,18,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 10 [0,1,3,4,5,6,7,8,9,12,13,14,15,16,17,18,19,20,21,22,23,24] [0,3,5,7,9,13,14,17,19,22] [1,4,6,8,12,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,13,14,17,19,22] [1,2,4,6,8,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 5 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,24] [1,3,8,13,14,17,22,23,24] [0,2,4,7,9,10,11,12,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,8,13,14,17,22,23,24] [0,2,4,6,7,9,10,11,12,15,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 5 [0,2,4,7,9,10,11,12,15,16,18,20,21] [11,12] [0,2,4,7,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,11,12,13,14,17,24] [0,2,4,6,7,9,10,15,16,18,19,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 9 [0,2,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,22,23,24] [0,3,5,7,13,14,17,19,22] [2,4,6,8,11,12,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,3,5,7,9,13,14,17,19,22] [1,2,4,6,8,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 17 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24] [1,3,8,11,13,14,23,24] [0,2,6,7,9,10,12,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,8,11,13,14,17,23,24] [0,2,4,6,7,9,10,12,15,16,18,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 17 [0,2,6,7,9,10,12,15,16,18,19,20,21,22] [12] [0,2,6,7,9,10,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,11,12,13,14,17,24] [0,2,4,6,8,9,10,15,16,18,19,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 0 [2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] [3,5,7,13,14,17,19,22] [2,4,6,8,10,11,12,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,3,5,7,13,14,17,19,22] [1,2,4,6,8,9,10,11,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 3 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24] [1,8,13,14,23,24] [0,2,5,6,7,9,10,11,12,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,8,13,14,23,24] [0,2,4,6,7,9,10,11,12,15,16,18,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,11,12,15,16,18,19,20,21,22] [12] [0,2,5,6,7,9,10,11,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,12,13,14,24] [0,2,4,5,6,8,9,10,15,16,18,19,20,21,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,11,15,16,18,19,20,21,22] [11] [0,2,5,6,7,9,10,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,11,13,14] [0,2,4,5,6,8,9,10,15,16,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [3,5,13,17,19] [13] [3,5,17,19] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [3,5,7,17,19] [22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,8,17,19,23,24] [0,1,2,4,6,10,11,12,13,14,15,16,18,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [3,5,7,17,19,22] [1,13,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,8,17,19,22] [2,4,6,11,12,13,14,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [3,5,7,9,17,19,22] [0,10,14] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,8,9,17,19,22,23,24] [2,4,6,12,13,14,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [0,2,4,6,15,16] [9,10,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,7,12,13,14,15,16,17] [8,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20,21] [0,9,10] [2,4,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,8,15,16,18,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [13] [1,3,5,7,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,7,10,11,12,14,17,19,22,24] [2,4,6,8,13,15,16,18,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [0,2,4,7,9,10,15,16,18,20,21] [2,10] [0,4,7,9,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,10,12,13,14,17] [4,6,7,8,15,16,18,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [0,4,7,9,15,16,18,20,21] [0,9] [4,7,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,9,11,12,13,14,17] [2,4,6,7,8,15,16,18,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [1,2,3,4,5,6,9,10,11,14,15,16] [0,8,12,13,17,18,19,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,6,9,10,11,14,15,16,20] [7,8,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,8,12,13,17,18,19,22,23,24] [12,17,19] [0,8,13,18,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,8,13,18,22,23,24] [18] [0,8,13,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,6,15,16,18,20] [5,7,8,17,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [24] [2,4,6,8,15,16,18,20,21,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,14,17,19,22,24] [1,2,4,6,13,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,15,16,18,19,20,21,22] [0,9,10] [2,5,6,7,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,9,10,11,13,14] [2,4,5,7,8,12,15,16,17,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,23,24] [23] [1,4,6,8,12,15,16,18,20,21,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,14,17,19,22,23] [1,2,4,6,8,13,15,16,18,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 8 [1,13,24] [13] [1,24] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 1 [0,10,14] [0,14] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,7,14,17,19,22,24] [2,4,6,8,9,10,11,12,13,15,16,18,20,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,7,10,11,17,19,22,24] [2,4,6,8,12,13,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,23,24] [23] [4,6,8,15,16,18,20,21,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,13,14,17,19,22,23] [1,2,4,6,8,15,16,18,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [0,10,14] [0,10] [14] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [4,15,16] [7,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,13,15,16,17] [0,1,7,10,11,12,19,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [0,2,6,7,9,10,15,16,18,19,20,21,22] [2,15] [0,6,7,9,10,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,12,13,15,17] [0,1,4,5,6,7,8,10,11,16,18,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [2,3,4,12,13,15,17] [0,1,7,8,9,10,11,14,16,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,13,15,17,18] [0,1,8,9,10,11,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [9,10,18,20,21] [9,10,21] [18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [0,8,13,22,23,24] [8,13,22,23,24] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,8,12,13,16,17,18,19,20,22,23,24] [0,1,7,9,10,11,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [9,10,21] [21] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,7,17,19,22] [1,3] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,18,20] [5,7,8,17,19,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,7,11,17,19] [0,9,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,9,10,22] [22] [0,9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [2,4,15,16,18,20,21] [2,15] [4,16,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,6,9,10,15,16,18,20,21] [6,15,18,20] [4,9,10,16,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,16,21] [4,16] [9,10,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [9,10,21] [21] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,9,10] [0] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,16,18,20,21] [4,16,18] [20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [7,18,20,21] [18] [7,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,17,18] [1,7,8,9,10,11,12,13,14,19,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [5,7,17,19] [0,3,9,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,3,9,10,22] [0,22] [3,9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,14,17,19] [0,1,4,6,8,13,15,16,18,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [4,6,8,18,20,21,23] [2,10,11,12,15,16,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,9,10,11,13,14,17,19,24] [0,4,6,8,18,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 0 [2,10,11,12,15,16,24] [2,15] [10,11,12,16,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,15,17,18,19,22] [1,8,9,10,11,13,14,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,24] [24] [4,6,8,15,16,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,7,9,10,11,12,14,17,19,22,23,24] [0,1,2,4,6,8,13,15,16,18,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [0,6,7,9,10,16,18,19,20,21,22] [0] [6,7,9,10,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,11,12,13,14,17,23] [2,4,5,7,9,10,15,16,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,7,9,10,16,18,19,20,21,22] [22] [6,7,9,10,16,18,19,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 3 [2,5,6,7,15,16,18,19,20,21,22] [22] [2,5,6,7,15,16,18,19,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,8,11,12,13,14,22,23,24] [0,2,4,5,7,9,10,15,16,18,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 18 [0,1,7,8,9,10,11,14,16,19,20,21,22,23,24] [16] [0,1,7,8,9,10,11,14,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,12,16,18] [1,5,6,8,9,10,11,13,14,17,19,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [2,3,5,16,17,18] [0,1,4,8,9,10,11,12,13,14,15,19,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,6,16,17,18] [0,1,7,9,10,11,12,13,14,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,1,4,8,9,10,11,12,13,14,15,19,21,22,23,24] [4,15] [0,1,8,9,10,11,12,13,14,19,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,6,15,17,18] [0,1,5,7,8,9,10,11,12,13,14,19,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,1,8,9,10,11,12,13,14,19,21,22,23,24] [12] [0,1,8,9,10,11,13,14,19,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,6,12,16,17] [0,1,7,9,10,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [2,3,15,16,17] [0,1,6,7,8,9,10,11,12,13,14,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,15,16,17] [0,1,5,7,9,10,11,13,14,19,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [9,10] [10] [9] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 14 [9,10] [9] [10] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,5,7,10,17,19,22] [1,4,6,8,9,11,12,13,14,15,16,18,20,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,12,15,16,18,20,21,23,24] [11] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 0 [10,11,12,16,24] [10,11,12,16] [24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [0,10,11,22] [5,7,9,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,9,17,19] [9] [5,7,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,15,16,17,18,20] [1,8,9,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,8,13,22,23,24] [0,22] [8,13,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,18,20,21] [20] [7,18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,11,12,13,14,17,20,23,24] [0,2,4,6,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [2,4,15,16,18,20,21] [2,15] [4,16,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,13,14,15,17,19,22,23,24] [4,6,7,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,16,18,20,21] [20] [4,16,18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,7,8,9,10,11,14,16,19,20,21,22,23,24] [0,7,9,10,16,19,21,22] [1,8,11,14,20,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [2,5,6,7,15,16,18,19,20,21,22] [6,18,20] [2,5,7,15,16,19,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,6,8,12,13,14,18,20,23,24] [0,2,4,5,7,9,10,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [2,5,7,15,16,19,21,22] [2] [5,7,15,16,19,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,8,23,24] [4,6,7,16,18,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [0,2,5,7,9,10,11,12,15,17,19,21,22] [1,6,8,13,14,18,20,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,20,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [1,6,8,13,14,18,20,23,24] [8,24] [1,6,13,14,18,20,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,7,13,14,17,18,19,20] [0,2,8,9,10,11,12,15,16,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [1,6,13,14,18,20,23] [14] [1,6,13,18,20,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,7,18,19,20] [0,2,8,9,10,11,12,14,15,16,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,24] [4] [6,8,15,16,18,20,21,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,17,19,22] [1,2,6,8,13,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,1,2,3,10,11,13,14,15,17,22,24] [6,7,8,9,12,16,19,20,21,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,10,11,13,14,15,17,22,24] [5,6,7,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,7,8,9,12,16,19,20,21,23] [7,9,16,19,21] [6,8,12,20,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,6,9,10,15,16,18,20,21] [18] [4,6,9,10,15,16,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,17,18,19,22] [1,2,4,6,8,10,11,12,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23] [18] [2,4,6,8,15,16,20,21,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,17,18,19,22] [1,2,4,6,8,12,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [0,2,8,9,10,11,12,14,21,22,23,24] [1,4,5,6,7,13,17,18,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,7,17,18,20] [0,2,8,9,10,11,12,14,15,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [1,4,5,6,7,13,17,18,19,20] [5,7,17,19] [1,4,6,13,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,20,23,24] [0,2,5,7,9,10,12,15,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [6,8,15,16,18,20,21,24] [16] [6,8,15,18,20,21,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,14,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,8,15,16,20,21,23] [16] [2,4,6,8,15,20,21,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,24] [16] [1,4,6,8,12,15,18,20,21,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,14,16,17,19,22] [1,2,4,6,8,11,13,15,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,6,8,12,15,18,20,21,24] [6] [1,4,8,12,15,18,20,21,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,6,7,9,10,17,19,22] [1,2,4,8,11,13,14,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [4] [2,6,8,10,11,12,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,7,19,22] [1,2,6,8,9,11,13,14,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [0,5,7,9,10,17,19,21,22] [1,4,6,8,11,12,13,14,16,18,20,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [1,4,6,8,11,12,13,14,16,18,20,23,24] [11,12] [1,4,6,8,13,14,16,18,20,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,19,20,23,24] [0,2,7,9,10,11,12,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,8,15,20,21,23] [15] [2,4,6,8,20,21,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,15,17,19,22] [1,2,4,6,8,12,13,14,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,6,8,10,11,12,15,16,18,20,21,23,24] [15] [2,6,8,10,11,12,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,15,17,19,22] [1,2,4,6,8,9,11,13,14,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [0,2,3,4,9,10,15,18] [1,5,8,11,12,13,14,16,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,18] [1,5,7,8,11,12,13,14,17,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,11,12,13,14,16,17,19,21,22,23,24] [11,12] [1,5,8,13,14,16,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,18] [0,1,5,7,8,9,13,14,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,16,17,19,21,22,23,24] [16] [1,5,8,13,14,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,16,18] [0,1,5,7,12,13,14,17,19,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [22] [1,5,8,13,14,17,19,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [18,20] [18] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 1 [0,10] [10] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,6,7,14,15,16,17,18] [1,8,9,10,11,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 4 [6,8,12,20,23] [6,8,12,20] [23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [7,18,21] [18] [7,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,14,15,16,17,18] [0,1,7,12,19,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [8,13,23,24] [13,24] [8,23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,18,19,20,24] [0,2,4,8,9,10,11,12,15,16,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [6,8,15,18,20,21,24] [6,8,18,20,21] [15,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,13,14,16,23,24] [0,5,6,7,8,9,10,11,12,18,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [15,24] [24] [15] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,14,18] [0,8,9,10,11,12,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [1,4,6,8,13,14,16,18,20,23,24] [1,4,6,8,14,16,18,20,23,24] [13] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,15,17,19,22] [1,2,4,6,8,14,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,14,15,16,18,19,22] [1,2,8,13,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,16,18,21] [4,16,18] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [5,17,19] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,12,18,20,22] [1,5,8,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,18,21] [18] [7,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [1,6,13,18,20,23] [1,13,23] [6,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,14,19,20] [0,1,2,8,10,11,13,15,16,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [1,8,11,14,20,23,24] [8,11,14,24] [1,20,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,7,17,20] [0,2,4,8,9,10,11,12,13,14,15,16,18,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,8,12,20,23] [8,23] [6,12,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,13,14,17,23,24] [0,2,6,7,9,10,11,12,15,16,18,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,12,20] [12] [6,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,24] [0,2,5,6,8,9,10,15,16,17,18,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,17,19] [1,3,7,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,11,12,13,14,15,18,22] [5,8,17,19,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,23,24] [1,5,13,14,23,24] [8,17,19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,5,6,12,13,14,18,23,24] [7,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [8,17,19,21] [17,19] [8,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,17,19,20] [0,2,4,6,8,9,10,14,15,16,18,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [9,10,18,20,21] [9] [10,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [2,4,6,8,11,12,15,16,18,20,21,23,24] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19] [0,2,4,6,8,11,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,9,12,13,14,17,19] [0,2,4,6,8,10,15,16,18,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [10,18,20,21] [21] [10,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 20 [0,8,13,22,23,24] [0,22,23,24] [8,13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [0,22] [5,7,9,10,11,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,15,18,19,20] [0,1,8,13,14,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,9,10,11,17,19] [9] [5,7,10,11,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,15,16,17,18,20] [1,8,9,13,14,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [10,18,20] [10] [18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,15,16,18,20,21,23,24] [11,12] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,12,13,14,17,19] [0,2,4,6,8,9,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 9 [11,12] [12] [11] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19] [0,2,4,6,8,9,12,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,24] [4,6,8,15,16,18,20,21] [24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,14,17,19] [0,4,6,8,9,11,12,15,16,18,20,21,23] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,15,16,17,19] [0,4,6,8,9,11,12,18,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,10,11,17,19] [10,11] [5,7,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,8,13,22,23,24] [0,22] [8,13,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [2,4,15,16,18,20,21] [2,15] [4,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,13,14,15,17,19,22,23,24] [4,6,7,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,16,18,20,21] [20] [4,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [20] [4,7,15,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,11,12,13,14,17,20,23,24] [0,2,4,6,7,9,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,15,16,18,21] [15] [4,7,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,11,13,14,15,17,22,24] [4,6,7,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [2,5,6,7,15,16,18,19,20,21,22] [6,18,20] [2,5,7,15,16,19,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,6,8,12,13,14,18,20,23,24] [0,2,4,5,7,9,10,15,16,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [2,5,7,15,16,19,21,22] [2] [5,7,15,16,19,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,8,23,24] [4,6,7,16,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [0,2,5,7,9,10,11,12,15,17,19,21,22] [1,6,8,13,14,18,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,20,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [1,6,8,13,14,18,20,23,24] [8,24] [1,6,13,14,18,20,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,7,13,14,17,18,19,20] [0,2,8,9,10,11,12,15,16,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [1,6,13,14,18,20,23] [14] [1,6,13,18,20,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,6,7,18,19,20] [0,2,8,9,10,11,12,14,15,16,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,24] [4] [6,8,15,16,18,20,21,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,17,19,22] [1,2,6,8,13,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,1,2,3,10,11,13,14,15,17,22,24] [6,7,8,9,12,16,19,20,21,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,10,11,13,14,15,17,22,24] [5,6,7,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,8,9,12,16,19,20,21,23] [7,9,16,19,21] [6,8,12,20,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [4,6,9,10,15,16,18,20,21] [18] [4,6,9,10,15,16,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,17,18,19,22] [1,2,4,6,8,10,11,12,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23] [18] [2,4,6,8,15,16,20,21,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,17,18,19,22] [1,2,4,6,8,12,13,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [0,2,8,9,10,11,12,14,21,22,23,24] [1,4,5,6,7,13,17,18,19,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,7,17,18,20] [0,2,8,9,10,11,12,14,15,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [1,4,5,6,7,13,17,18,19,20] [5,7,17,19] [1,4,6,13,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,20,23,24] [0,2,5,7,9,10,12,15,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,16,18,21] [16] [4,7,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,16,17] [0,1,2,4,6,7,9,10,13,14,15,18,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [6,8,15,16,18,20,21,24] [16] [6,8,15,18,20,21,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,14,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,16,20,21,23] [16] [2,4,6,8,15,20,21,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,24] [16] [1,4,6,8,12,15,18,20,21,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,14,16,17,19,22] [1,2,4,6,8,11,13,15,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,2,4,7,9,10,15,16,19,21,22] [1,3,8,11,12,13,14,17,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [1,3,8,11,12,13,14,17,20,23,24] [3] [1,8,11,12,13,14,17,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,10,15,16,18] [0,1,5,7,9,11,12,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [4] [2,6,8,10,11,12,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,4,5,7,19,22] [1,2,6,8,9,11,13,14,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [0,5,7,9,10,17,19,21,22] [1,4,6,8,11,12,13,14,16,18,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [1,4,6,8,11,12,13,14,16,18,20,23,24] [11,12] [1,4,6,8,13,14,16,18,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,19,20,23,24] [0,2,7,9,10,11,12,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,20,21,23] [15] [2,4,6,8,20,21,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,15,17,19,22] [1,2,4,6,8,12,13,14,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,6,8,10,11,12,15,16,18,20,21,23,24] [15] [2,6,8,10,11,12,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,15,17,19,22] [1,2,4,6,8,9,11,13,14,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [0,2,3,4,9,10,15,18] [1,5,8,11,12,13,14,16,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,18] [1,5,7,8,11,12,13,14,17,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,11,12,13,14,16,17,19,21,22,23,24] [11,12] [1,5,8,13,14,16,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,18] [0,1,5,7,8,9,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,13,14,16,17,19,21,22,23,24] [16] [1,5,8,13,14,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,16,18] [0,1,5,7,12,13,14,17,19,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [22] [1,5,8,13,14,17,19,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [18,20] [20] [18] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 19 [4,16,18,21] [4,16,18] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [5,17,19] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,12,18,20,22] [1,5,8,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,18,21] [4,18] [7,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [1,6,13,18,20,23] [1,13,23] [6,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,14,19,20] [0,1,2,8,10,11,13,15,16,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,8,12,20,23] [8,23] [6,12,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,13,14,17,23,24] [0,2,6,7,9,10,11,12,15,16,18,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,12,20] [12] [6,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,24] [0,2,5,6,8,9,10,15,16,17,18,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,17,19] [1,3,7,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,11,12,13,14,15,18,22] [5,8,17,19,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [1,8,11,12,13,14,17,20,23,24] [8,11,12,13,14,24] [1,17,20,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,7,17,20] [0,2,4,8,9,10,11,12,13,14,15,16,18,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [1,17,20,23] [17] [1,20,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,9,10,16,17,18,22] [1,5,6,7,8,12,13,14,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,23,24] [1,5,13,14,23,24] [8,17,19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,5,6,12,13,14,18,23,24] [7,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [8,17,19,21] [17,19] [8,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,17,19,20] [0,2,4,6,8,9,10,14,15,16,18,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,8,12,20,23] [6,8,12,20] [23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [8,13,23,24] [13,24] [8,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,18,19,20,24] [0,2,4,8,9,10,11,12,15,16,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [6,8,15,18,20,21,24] [6,8,18,20,21] [15,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,13,14,16,23,24] [0,5,6,7,8,9,10,11,12,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [15,24] [24] [15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,14,18] [0,8,9,10,11,12,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [1,4,6,8,13,14,16,18,20,23,24] [1,4,6,8,14,16,18,20,23,24] [13] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,15,17,19,22] [1,2,4,6,8,14,16,18,20,21,23,24] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,14,15,16,18,19,22] [1,2,8,13,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [3,5,17,19] [19] [3,5,17] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 5 [0,2,4,7,9,10,15,16,18,20,21] [0,2,7,9,10,16,18] [4,15,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,5,7,9,10,12,14,16,17,18,22,23] [6,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,15,20,21] [4,15] [20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,5,8,9,11,13,14,15,16,18] [6,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [5,17] [0,3,7,9,10,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,14,15,18,22] [1,5,8,11,12,13,17,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,17] [0,7,9,10,11,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,11,12,15,16,18,22] [1,5,8,13,14,17,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [5] [1,3,7,13,17,19,22,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,14,16,17,18,19,22,24] [5,8,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,2,6,7,9,10,15,16,18,19,20,21,22] [2,7,9,10] [0,6,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,7,8,9,10,12,14,17,23,24] [4,5,6,15,16,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,6,15,16,18,19,20,21,22] [22] [0,6,15,16,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,7,8,11,13,14,17,22,23,24] [0,2,4,6,9,10,12,15,16,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,15,16,18,19,20,21,22] [0,2,7,15,22] [5,6,9,10,16,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,7,8,11,12,14,15,22] [4,5,6,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [5,6,9,10,16,18,19,20,21] [10,16] [5,6,9,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,10,12,13,14,16] [4,5,6,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20,21] [21] [0,2,4,9,10,15,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,8,9,10,11,13,14,16,18,20,23,24] [5,17,19,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,1,2,3,8,11,13,15,17,24] [6,7,9,10,12,14,16,19,20,21,22,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,8,11,13,15,17,24] [5,6,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,9,10,12,14,16,19,20,21,22,23] [9,14,16,23] [6,7,10,12,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,9,13,14,15,16,23] [5,6,17,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,10,12,19,20,21,22] [10,12] [6,7,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,10,12,16,17] [5,6,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [3,4,15,17,18] [0,1,2,5,8,9,10,11,12,13,14,16,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,6,15,17,18] [0,1,5,7,8,9,10,11,12,13,14,19,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,7,9,10,11,19,22] [0,10,11,22] [7,9,19] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [2,4,6,15,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [0,6,15,16,18,19,20,21] [15,16] [0,6,18,19,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,15,16,17] [0,1,7,10,11,13,14,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [2,15] [0,4,9,10,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,1,2,5,8,9,10,11,12,13,14,16,19,21,22,23,24] [2,5,12,16] [0,1,8,9,10,11,13,14,19,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,12,16,17] [0,1,7,9,10,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [3,5,6,15,16,17,18,19] [0,1,2,4,8,9,10,11,12,13,14,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,8,10,11,12,13,14,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,9,10,21] [9] [0,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [2,4,6,8,11,12,15,16,18,20,21,23,24] [10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19] [0,2,4,6,8,11,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,12,13,14,17,19] [0,2,4,6,8,10,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,10,11,22] [22] [0,10,11] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [0,4,9,10,16,18] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,10,21] [0,10] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,2,4,8,9,10,11,12,13,14,22,23,24] [0,1,2,4,9,10,11,12,22,23,24] [8,13,14] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,6,9,10,15,16,18,20,21] [6,15,18,20] [4,9,10,16,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,16,21] [4,16] [9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [2,3,4,12,16,17] [0,1,7,8,9,10,11,13,14,15,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,16,17,18] [0,1,5,6,8,10,11,13,14,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,10,21] [10] [9,21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,12,15,16,18,20,21,23,24] [11] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,21] [21] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [0,4,9,10,16] [18,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,9,10,11,13,14,15,16,17,19,24] [6,7,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [18,20] [18] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,14,15,18,19] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,17,19] [3,7,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [0,6,18,19,20,21] [0] [6,18,19,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,9,13,14,17,23] [2,4,5,6,7,10,15,16,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,1,8,9,10,11,13,14,19,21,22,23,24] [0,8,9,10,11,13,14,19] [1,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,11,12,13,14,17,18,19] [7,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [1,21,22,23,24] [1,23,24] [21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,11,15,19,23,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,2,4,8,9,10,11,12,13,14,22,23,24] [0,1,4,8,9,11,13,14,24] [2,10,12,22,23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,10,21] [21] [0,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [2,10,12,22,23] [2,10,23] [12,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,13,14,15,17,18,20,23,24] [5,7,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [12,22] [12] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [2,4,6,8,10,11,12,15,16,18,20,21] [23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [2,3,4,6,10,11,12,15,17,18] [0,1,5,8,9,13,14,16,19,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,15,17,18,20] [0,1,5,7,8,9,13,14,19,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,5,8,9,13,14,16,19,22,23,24] [16] [0,1,5,8,9,13,14,19,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,12,16,18,20] [1,5,7,8,9,10,11,13,14,17,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,2,5,8,9,10,11,12,13,14,16,19,21,22,23,24] [2,10,11,12] [0,1,5,8,9,13,14,16,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,18] [0,1,5,7,8,9,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,5,8,9,13,14,16,19,21,22,23,24] [5] [0,1,8,9,13,14,16,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,15,17,18] [1,7,8,9,11,12,13,14,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [2,3,4,11,12,17] [0,1,7,8,9,10,13,14,15,16,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,11,12,17,18] [0,1,5,6,7,8,9,13,14,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,7,8,9,10,13,14,15,16,19,20,21,22,23,24] [10,15,16] [0,1,7,8,9,13,14,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,10,15,16,18] [0,1,5,7,9,11,12,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [7,9,19] [7] [9,19] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [0,2,4,9,10,16,18] [15,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [15,20] [15] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,17,19] [3,7,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,9,13,14,19,22,23,24] [1,5,8,13,14,19,23,24] [0,9,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [9,19] [9] [19] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [2,4,6,10,15,16,18,20] [0,9,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,15,16,17,18,20] [1,8,9,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,6,9,10,15,16,18,20,21] [6,15,18,20] [4,9,10,16,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,16,21] [4,16] [9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,10,21] [10] [9,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,10,17,19,22] [1,4,6,8,9,11,12,13,14,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [4,16,18] [0,2,9,10,15,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,9,10,15,20] [2,15] [0,9,10,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [2,4,6,10,12,16,18] [8,11,15,20,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,10,12,16,17,18,22] [1,8,9,11,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,9,21] [9] [0,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19] [0,2,4,6,8,11,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [8,11,15,20,21,23,24] [11] [8,15,20,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,7,10,11,12,17,19,22] [1,4,6,8,9,13,14,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [8,15,20,21,23,24] [15] [8,20,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,15,17,18,19,22] [1,8,9,10,11,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,21] [9] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,9,10,20] [0,9,10] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,9,13,14,19,22,23,24] [0,1,5,9,13,14,19,23,24] [8,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,9,13,14,17,19,20,23,24] [2,4,6,7,10,12,15,16,18,21,22] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,19,20,21,22] [7,22] [6,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,12,16,22] [1,6,8,13,14,18,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,6,15,16,18,19,20,21] [0,15] [6,16,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,15,17,22] [1,6,8,11,12,13,14,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,16,18,19,20,21] [16] [6,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,15,16,17] [0,1,7,10,11,13,14,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [5,6,9,18,19,20,21] [9] [5,6,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,22] [1,5,6,8,11,12,13,14,17,18,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,5,8,9,13,14,19,22,23,24] [0,5,9,22] [1,8,13,14,19,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,7,8,9,13,14,19,20,21,22,23,24] [0,7,9,21,22] [1,8,13,14,19,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [20] [0,2,4,9,10,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,8,9,13,14,16,19,21,22,23,24] [0,9,16,22] [1,8,13,14,19,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,16,17,18,22] [1,5,7,8,11,12,13,14,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [20,21] [20] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,17,18,20,22] [1,6,8,13,14,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,19,20,21] [20] [6,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,16,20,22] [1,5,6,8,13,14,17,18,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [1,8,13,14,19,20,23,24] [20] [1,8,13,14,19,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18] [4,15,16,18] [0,2,9,10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [4,6,15,16,18,20,21] [0,2,9,10] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,17,19,22] [4,6,7,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,19,21] [21] [6,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,13,14,17,19,20,22,23,24] [0,2,4,7,9,10,11,12,15,16,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [4,6,9,10,15,16,18,20,21] [6,18,21] [4,9,10,15,16,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,9,10,11,13,14,15,16,17,19,24] [6,7,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [0,3,7,9,10,19,22] [22] [0,3,7,9,10,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,14,15,16,17,19] [1,6,8,13,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 8 [1,3,7,13,17,19,22,24] [22] [1,3,7,13,17,19,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,6,7,9,10,19,20] [8,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [22] [0,3,5,7,9,10,14,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,17,19] [1,4,6,8,15,16,18,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [0,7,9,10,11,12,21,22] [1,4,5,6,8,13,14,16,17,18,19,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,19,20,23,24] [0,2,7,9,10,11,12,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [0,2,7,9,10,12,15,21] [1,5,6,8,11,13,14,17,18,19,20,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,19,20,22,23,24] [0,2,7,9,10,12,15,16,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,19] [19] [6] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 20 [1,8,13,14,19,23,24] [1,8,13,14,23,24] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [1,8,13,14,19,23,24] [1,8,13,14,23,24] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,17,19,20] [1,2,4,7,8,12,13,14,15,16,18,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,18,19,20,21] [6,18,19,20] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,6,17,18,19,20] [1,2,4,5,8,9,10,12,13,14,15,16,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,8,13,14,19,21,23,24] [1,8,13,14,23,24] [19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [0,3,7,9,10,19] [0,7,9,10] [3,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [5,6,18,19,20,21] [6,18,19,20] [5,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,6,13,14,18,19,20] [0,2,4,5,7,8,9,10,11,12,15,16,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,17] [3,7,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,7,11,12,13,14,18,19,22] [5,6,8,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,7,19,22] [7,22] [3,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,7,13,17,19,24] [17] [1,3,7,13,19,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,13,14,15,18,19,22,23] [5,6,8,17,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,23,24] [8,21,23,24] [4,6,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,18,19,20] [0,7,8,9,10,11,12,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,9,10] [2] [0,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,13,14,17,19] [0,4,6,7,8,9,10,11,12,15,16,18,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,20] [4,15,16] [9,10,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,9,10] [2] [0,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19] [0,7,9,10] [3,5,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,8,12,13,16,17,18,19,20,22,23,24] [0,1,7,9,10,11,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,7,13,19,24] [13] [1,3,7,19,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,7,14,17,19,22,24] [2,4,6,8,9,10,11,12,13,15,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [17] [1,3,5,7,13,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,16,19,22] [6,8,17,18,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,13,19,22] [5] [1,3,7,13,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,14,15,19,22] [5,6,8,18,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,7,13,19,22] [13] [1,3,7,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,7,14,17,19,22] [2,4,6,8,9,10,13,15,16,18,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,7,19,22] [7] [1,3,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,9,13,14,16,17,18,19,20,24] [7,8,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [8,21,23] [2,4,6,15,16,18,20,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,6,13,15,17,19,20] [0,8,9,10,11,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20,24] [24] [2,4,6,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,6,12,13,14,15,16,18,19,20] [0,7,9,10,11,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,23,24] [8,21,23,24] [1,4,6,12,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,15,16,17,18,19,20] [0,8,9,10,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [1,5,6,8,11,13,14,17,18,19,20,22,23,24] [1,8,11,23,24] [5,6,13,14,17,18,19,20,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,14,18,19,20] [1,2,8,11,15,16,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [5,6,13,14,17,18,19,20,22] [14,22] [5,6,13,17,18,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,19,20] [0,2,7,9,10,11,12,14,15,16,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [0,2,7,8,9,10,11,12,13,21,23,24] [1,4,5,6,14,17,18,19,20,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,14,17,19,20] [0,2,7,8,9,10,11,12,13,15,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [1,4,5,6,14,17,18,19,20,22] [1,14] [4,5,6,17,18,19,20,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,18,19,20] [0,1,2,8,10,14,15,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,6,17,18,19,20,22] [5] [4,6,17,18,19,20,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,17,18,19,20] [0,2,5,8,9,10,11,12,14,15,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [1,4,5,6,8,13,14,16,17,18,19,20,23,24] [24] [1,4,5,6,8,13,14,16,17,18,19,20,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,6,11,13,14,18,19,20] [0,2,7,9,10,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,10,20] [10] [9,20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,12,15,16,18,20,21,23,24] [11] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,20] [20] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 6 [19,21] [21] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,13,14,17,19,20,22] [0,2,4,6,8,9,10,11,12,15,16,18,21,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,11,12,13,14,17,18,19] [7,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [2,4,6,8,10,11,12,15,16,18,20,21] [23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,23,24] [18] [4,6,8,15,16,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,17,18,19,22] [1,2,4,6,8,13,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [18] [2,4,6,8,15,16,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,17,18,19,22] [1,2,4,6,8,12,13,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,23,24] [18] [1,4,6,8,12,15,16,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,17,18,19,22] [1,2,4,6,8,11,13,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [18] [2,4,6,8,10,11,12,15,16,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,17,18,19,22] [1,2,4,6,8,10,11,13,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,2,9,10] [2,10] [0,9] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [4,6,8,11,12,15,16,18,20,21,23,24] [2] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,10,14,17,19] [0,4,6,7,8,9,11,12,15,16,18,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,9,10] [10] [0,2,9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,12,13,14,17,19] [0,2,4,6,8,9,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [0,3,7,9,10,19] [0,7,9] [3,10,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,10,11,12,14,16,17,18,19] [0,1,6,7,9,13,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,20] [10] [4,9,15,16,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,15,16,20] [20] [4,9,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,5,8,10,11,12,14,17,18,19] [6,7,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,20,21,23,24] [6,8,20,21,23,24] [2,4,10,11,12,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,15,16] [9] [4,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [2,10] [10] [2] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,6,8,15,16,20,21,23,24] [4,6,8,15,16,20,21,23] [24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,13,14,17,19] [0,4,6,7,8,9,10,11,12,15,16,18,20,21,22,23] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,13,17,19] [0,7,8,9,10,11,12,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [4,9,10,15,16,20] [4,10,15,16] [9,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,9,11,12,13,14,17,19,23,24] [2,4,6,7,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,8,15,16,18,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,9] [0] [9] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 22 [9,20] [20] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,5,8,10,11,12,14,17,18,19] [6,7,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,20,21,23,24] [2,4,6,8,10,11,12,15,16,20,21] [23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,20,21,23,24] [2,4,6,8,10,11,12,15,16,21,24] [20,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,9,13,14,17,19] [0,2,4,6,7,8,10,11,12,15,16,18,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [9,20] [9] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [1,8,13,14,19,23,24] [1,8,13,14,23,24] [19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,8,9,11,12,13,14,17,18,23,24] [5,6,7,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [1,8,13,14,19,23,24] [1,8,13,14,23,24] [19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,18,19,20,21] [6,18,19,20] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,6,17,18,19,20] [1,2,4,5,8,9,10,12,13,14,15,16,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,8,13,14,19,21,23,24] [1,8,13,14,23,24] [19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [19,21] [21] [19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,13,14,17,19,20,22] [0,2,4,6,8,9,10,11,12,15,16,18,21,24] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,11,12,13,14,17,18,19] [7,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 21 [3,5,17] [5] [3,17] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,1,2,3,4,7,8,9,11,12,15,16,17,19,22,23,24] [10,13,14,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,7,8,9,11,12,15,16,17,18,19,22,23,24] [5,6,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [10,13,14,20,21] [13,14] [10,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,7,8,11,12,13,14,16,18,23,24] [5,6,17,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [10,20,21] [10] [20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,10,11,12,14,16,17,18,22,23] [5,6,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,15,16,18,19,20,21,22] [0,2,7,9,19,22] [5,6,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,7,9,12,19,22,23,24] [4,5,6,15,16,17,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [5,6,10,15,16,18,20,21] [10,16] [5,6,15,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,10,12,13,14,16] [4,5,6,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [5,6,15,18,20,21] [15] [5,6,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,7,8,11,12,14,15,22] [4,5,6,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,2,6,7,9,10,15,16,18,19,20,21,22] [0,7,9,16,22] [2,6,10,15,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,7,9,13,14,16,17,22,24] [4,5,6,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [2,6,10,15,18,19,20,21] [2,10] [6,15,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,7,8,9,10,12,14,17,23,24] [4,5,6,15,16,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,15,18,19,20,21] [19] [6,15,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,7,8,12,13,14,17,19,23,24] [4,5,6,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [4,6,9,10,15,16,18,20,21] [6] [4,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,7,17,22] [0,2,4,8,9,10,12,13,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20,21] [21] [0,2,4,9,10,15,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,8,9,10,11,13,14,16,18,20,23,24] [5,17,19,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [0,2,4,7,9,10,15,16,18,20,21] [20,21] [0,2,4,7,9,10,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,8,9,10,12,13,18,24] [5,17,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,23,24] [6] [4,8,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,6,7,9,10,11,12,17,19,22] [1,2,4,8,13,14,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [6] [0,2,4,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,7,17,19] [1,2,4,8,10,15,16,18,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,1,2,3,7,8,9,10,12,13,14,19] [6,11,15,16,17,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,7,8,9,10,12,13,14,19] [5,6,17,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,11,15,16,17,20,21,22,23,24] [11,15,17,24] [6,16,20,21,22,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,8,11,13,15,17,24] [5,6,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,16,20,21,22,23] [16,23] [6,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,9,13,14,15,16,23] [5,6,17,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [0,2,4,7,9,10,15,16,18] [18] [0,2,4,7,9,10,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,17,18] [0,1,2,4,6,8,9,10,11,13,14,15,16,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [6] [2,4,8,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,6,7,9,10,11,14,17,22] [1,2,4,8,12,13,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [1,3,5,8,11,12,13,14,17,22,23,24] [0,2,4,9,10,15,16,18,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,22,23,24] [0,2,4,7,9,10,15,16,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,2,4,9,10,15,16,18,19,21] [19] [0,2,4,9,10,15,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,12,13,14,17,19,23,24] [0,2,4,7,8,9,10,15,16,18,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [4,9,10,15,16,18,20,21] [20] [4,9,10,15,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,13,14,17,19,20,22] [0,2,4,6,8,9,10,11,12,15,16,18,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [0,2,4,7,9,10,15,16] [0] [2,4,7,9,10,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,8,11,12,13,14,17,24] [2,4,6,7,9,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,20,21] [20] [0,2,4,9,10,15,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,17,19,20] [0,2,4,6,8,9,10,14,15,16,18,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,23,24] [6] [1,4,8,12,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,6,7,9,10,17,19,22] [1,2,4,8,11,13,14,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [6] [2,4,8,10,11,12,15,16,18,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,6,7,17,19,22] [1,2,4,8,10,12,13,14,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,7,17,19] [3,22] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 6 [0,2,4,9,10,15,16,18,21] [0,2,4,9,10,16,18] [15,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,11,12,16,18,22] [5,7,8,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [20] [4,8,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,13,14,17,19,20,22] [1,2,4,6,8,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,8,15,16,18,20,21,23,24] [20] [2,4,8,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,13,14,17,19,20,22] [1,2,4,6,8,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,8,12,15,16,18,20,21,23,24] [20] [1,4,8,12,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,17,19,20,22] [1,2,4,6,8,13,14,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [20] [2,4,6,8,11,12,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,17,19,20,22] [1,2,4,6,8,11,12,14,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [20] [2,4,8,10,11,12,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,17,19,20,22] [1,2,4,6,8,9,13,14,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [3,4,6,15,16,18] [0,1,2,5,8,9,10,11,12,13,14,17,19,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,15,16,18,20] [5,7,8,17,19,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [15,21] [15] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 24 [5,7,17,19] [5,7,19] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,13,14,15,17,18,22] [5,7,8,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [0,5,7,9,10,11,19,22] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,6,15,17,18] [0,1,5,7,8,9,10,11,12,13,14,19,20,21,22,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,18] [1,5,7,8,11,12,13,14,17,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,20,21,22] [22] [6,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 24 [5,7,17,19] [5,7,19] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,9,10,11,12,13,14,16,22] [5,7,8,18,19,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,14,16,22] [5,6,8,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [18] [4,9,10,15,16,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,17,18,19,22] [1,2,4,6,8,10,11,12,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,18,21,23,24] [18] [4,8,15,16,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,17,18,19,22] [1,2,4,6,8,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [18] [0,2,4,9,10,15,16,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,17,18,19] [0,1,2,4,6,8,9,13,14,15,16,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,8,15,16,18,21,23,24] [18] [2,4,8,15,16,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,17,18,19,22] [1,2,4,6,8,12,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [18] [0,2,4,9,10,15,16,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,8,12,15,16,18,21,23,24] [18] [1,4,8,12,15,16,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,17,18,19,22] [1,2,4,6,8,11,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,21,23,24] [18] [2,4,8,10,11,12,15,16,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,17,18,19,22] [1,2,4,6,8,10,11,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [5,7,17,19] [7,19] [5,17] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,9,10,15,16] [4,7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,9,10,11,12,13,14,15,16,17] [7,8,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [7,19] [19] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,5,7,11,13,14,15,16,17,20,22] [6,8,18,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,20] [0,9,10] [2,4,15,16,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,8,15,16,18,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,2,5,8,9,10,11,12,13,14,17,19,22,23,24] [0,1,2,9,10,13,17,22] [5,8,11,12,14,19,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [5,8,11,12,14,19,23,24] [5,12,14,19] [8,11,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 18 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 4 [6,20,21] [21] [6,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [8,11,23,24] [11] [8,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,4,5,6,9,10,11,14,15,16,20] [7,8,19,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 3 [5,6,18,20,21] [6,18,20] [5,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,6,8,12,13,14,18,20,23,24] [0,2,4,5,7,9,10,15,16,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,15,18,20,21] [6,20] [15,18,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,6,8,11,13,14,17,20,22,23,24] [0,2,4,5,7,9,10,12,15,16,18,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [2,4,15,16,20] [20] [2,4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16,21] [21] [4,9,10,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,9,10,11,13,14,15,16,17,19,24] [6,7,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,8,15,16,21,23,24] [8,21] [4,15,16,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,14,15,16,18,19] [0,6,7,8,9,10,11,12,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,11,17,19] [0,7,9,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [2,4,15,16] [2,15] [4,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,7,9,10,22] [9,10,22] [0,7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [4,7] [4] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,7] [7] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16] [9,10,15,16] [4] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,7,11,12,16,17,19,20,22] [0,1,8,13,14,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,20,21] [20] [6,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,19,20,22] [5,6,8,17,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,20] [20] [0,2,4,9,10,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,21] [21] [4,9,10,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,9,10,11,13,14,15,16,17,19,24] [6,7,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [5,17] [17] [5] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 17 [6,15,18,20,21] [20,21] [6,15,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,13,15,16,19,22] [8,17,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 3 [5,6,18,20,21] [5] [6,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,7,11,12,13,14,19,22] [2,4,6,8,9,10,15,16,17,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,15,18] [15] [6,18] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 12 [4,8,15,16,21,23,24] [4,8,16,21,24] [15,23] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,13,14,15,17] [0,4,6,8,9,10,11,12,16,18,19,20,21,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [0,7,10,11,19,22] [5,9,17] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [3,15,16,17] [0,1,7,10,11,13,14,19,21,22] (by decide)
          intro hK
          refine L_lib_30858.split hK 14 [5,9,17] [5] [9,17] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,15,17,22] [1,5,6,8,11,12,13,14,20,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 14 [9,17] [9] [17] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,10,11,12,15,17] [0,1,8,9,13,14,21,22,23] (by decide)
          intro hK
          refine L_lib_30858.split hK 18 [20,21] [20] [21] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 3 [6,18,20,21] [6,20] [18,21] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,15,20,22] [1,4,8,11,13,14,17,18,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [0,5,7,19,22] [3,9,10,17] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,9,10,12,15,16,17] [0,1,5,6,7,11,13,19,20,21,22,23] (by decide)
          intro hK
          refine L_lib_30858.split hK 13 [3,9,10,17] [10] [3,9,17] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,15,17] [0,1,7,10,11,12,13,19,21,22] (by decide)
          intro hK
          refine L_lib_30858.split hK 22 [4,9,10,15,16] [4] [9,10,15,16] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,8,9,10,11,12,13,14,15,16,17,23,24] [4,5,6,7,18,19,21,22] (by decide)
          intro hK
          refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [5,7,22] [1,3,13,17,19] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,1,2,3,9,11,14,15,16,17,24] [5,6,7,8,21,22,23] (by decide)
          intro hK
          refine L_lib_30858.split hK 10 [1,4,8,12,15,16,21,23,24] [4,21,23,24] [1,8,12,15,16] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,15,16,17] [0,4,6,7,9,10,18,19,20,21,22,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,21] [4,16,21] [0,2,9,10,15] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,10,12,15,17] [4,5,6,7,16,19,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,5,7,10,19] [3,9,14,17,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,12,13,15,17] [0,1,4,5,6,7,8,10,11,16,18,19,20,21,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [0,1,2,5,8,9,10,11,12,13,14,17,19,22,23,24] [1,5,8,11,13,14,17,19,22,23,24] [0,2,9,10,12] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,22,23,24] [0,2,4,7,9,10,15,16,18,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [0,2,9,10,12] [0,2,9,10] [12] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [17] [1,3,5,7,13,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,16,19,22] [6,8,17,18,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [17] [0,5,7,9,10,11,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [17] [0,3,5,7,9,10,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,14,19,22] [1,6,8,13,17,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,2,5,8,9,10,11,12,13,14,17,19,22,23,24] [1,11,13,14,17] [0,2,5,8,9,10,12,19,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,6,11,13,14,17,18,20] [0,2,4,5,7,8,9,10,12,15,16,19,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16] [15] [4,9,10,16] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 12 [4,8,15,16,21,23,24] [4,8,16,21,23,24] [15] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,2,3,5,7,15,17,19,22] [0,4,6,8,9,10,11,12,16,18,20,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16] [0,9,10] [2,4,15,16] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
          intro hK
          refine L_lib_30858.split hK 19 [2,4,15,16] [2] [4,15,16] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,5,13,14,17,19] [0,4,6,7,8,9,10,11,12,15,16,18,20,21,22,23] (by decide)
          intro hK
          refine L_lib_30858.split hK 14 [0,5,7,9,10,11,19,22] [0,9,10,11] [5,7,19,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,9,10] [4,7,15,16] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,5,9,10,14,17,24] [4,6,7,15,16,18,19,20,21,22] (by decide)
          intro hK
          refine L_lib_30858.split hK 11 [2,4,8,15,16,21,23,24] [8,21,23,24] [2,4,15,16] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,14,15,16,18,19,22] [0,8,9,10,11,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 11 [2,4,15,16] [4] [2,15,16] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,5,7,12,15,17,19,22] [0,4,6,8,9,10,11,18,20,21,23] (by decide)
          intro hK
          refine L_lib_30858.split hK 13 [0,3,5,7,9,10,19,22] [0,10,22] [3,5,7,9,19] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,4,5,12,15,16,19] [0,1,8,10,11,13,20,21,22,23] (by decide)
          intro hK
          refine L_lib_30858.split hK 13 [3,5,7,9,19] [9] [3,5,7,19] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [3,4,5,14,15,16,19] [1,8,9,11,13,20,21,22,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 10 [1,4,8,12,15,16,21,23,24] [4,8,16,21] [1,12,15,23,24] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,2,3,5,7,13,15,17,19,22,24] [0,4,6,8,9,10,16,18,20,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 10 [1,12,15,23,24] [24] [1,12,15,23] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,2,3,4,5,11,12,13,14,15,16,17,18,19] [0,8,9,10,21,22,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,21,23,24] [4,8,21,23,24] [2,10,11,12,15,16] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,12,14,15,16,17,19,22] [0,4,6,8,18,20,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [0,2,5,8,9,10,12,19,22,23,24] [2,9,10,12] [0,5,8,19,22,23,24] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,18,20] [0,1,5,7,13,14,17,19,21,22,23] (by decide)
          intro hK
          refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,21] [2] [0,4,9,10,15,16,21] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,21,23,24] [6,8,21,23] [2,4,11,12,15,16,18,24] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,4,5,7,11,12,13,14,15,16,18,19,22] [0,6,8,9,20,21,23] (by decide)
          intro hK
          refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [1,4,6,8,14,16,18,20,21,23,24] [0,5,7,9,10,11,12,13,17,19,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,15,17,19,22] [1,2,4,6,8,14,16,18,20,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 2 [0,5,7,9,10,11,12,13,17,19,22] [0,9,10,12,13] [5,7,11,17,19,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [3,5,6,7,14,15,17,19,22] [0,2,8,9,10,12,13,20,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [0,5,8,19,22,23,24] [23,24] [0,5,8,19,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,4,6,13,14,15,18,20,23,24] [0,2,5,7,9,10,11,12,17,19,21,22] (by decide)
          intro hK
          refine L_lib_30858.split hK 2 [5,7,11,17,19,22] [11] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [3,5,6,7,15,17,20,22] [1,2,8,9,11,12,13,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [0,5,8,19,22] [8] [0,5,19,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
          intro hK
          refine L_lib_30858.split hK 18 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
          · intro hK
            refine L_lib_30858.split hK 20 [0,5,19,22] [5,19,22] [0] (by decide) (by decide) ?_ ?_
            · intro hK
              exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,22,23,24] [0,2,4,7,9,10,15,16,18,21] (by decide)
            intro hK
            refine L_lib_30858.split hK 14 [5,7,19,22] [5,7,19] [22] (by decide) (by decide) ?_ ?_
            · intro hK
              exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
            intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 14 [5,7,19,22] [5,19] [7,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 19 [4,15,16] [4,16] [15] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,16] [10] [4,9,16] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,21,23,24] [2,4,6,8,12,15,16,18,21,23,24] [11] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,21,23,24] [8,21,23,24] [2,4,10,11,12,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,16] [9] [4,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,8,15,16,21,23,24] [8,21,23,24] [4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,19,22] [0,6,8,9,10,11,12,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16] [0,9,10] [2,4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [2,4,15,16] [2] [4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,13,14,17,19] [0,4,6,7,8,9,10,11,12,15,16,18,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,9,10] [4,7,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,9,10,14,17,24] [4,6,7,15,16,18,19,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 11 [2,4,8,15,16,21,23,24] [8,21,23,24] [2,4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,14,15,16,18,19,22] [0,8,9,10,11,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,19,22] [0,9,10,11] [5,7,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,3,5,7,9,10,19,22] [0,10,22] [3,5,7,9,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,12,15,16,19] [0,1,8,10,11,13,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [3,5,7,9,19] [9] [3,5,7,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,14,15,16,19] [1,8,9,11,13,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 10 [1,4,8,12,15,16,21,23,24] [8,21,24] [1,4,12,15,16,23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,4,5,11,12,13,14,15,16,17,18,19] [0,8,9,10,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 10 [1,4,12,15,16,23] [23] [1,4,12,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,7,12,16,17,18,19,22] [0,6,8,9,10,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,2,5,8,9,10,12,19,22,23,24] [2,9,10,12] [0,5,8,19,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,18,20] [0,1,5,7,13,14,17,19,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,21] [2] [0,4,9,10,15,16,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,21,23,24] [6,8,18,21,23] [2,4,11,12,15,16,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,16,17,19,22,24] [0,6,8,9,18,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 9 [2,4,11,12,15,16,24] [24] [2,4,11,12,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,7,11,13,14,16,18,19,20,22] [0,8,9,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [1,2,6,8,12,13,14,20,21,23,24] [0,4,5,7,9,10,11,17,18,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,16,18,19,22] [1,2,6,8,12,13,14,15,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [0,4,5,7,9,10,11,17,18,19,22] [0,9,10] [4,5,7,11,17,18,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,5,7,13,14,16,19,22] [0,2,6,8,9,10,12,15,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [1,8,13,21,23,24] [0,4,5,6,7,9,10,11,12,14,16,17,18,19,20,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,14,15,16,18,19,22] [1,2,8,13,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 18 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 20 [0,5,8,19,22,23,24] [5,8,19,22,23,24] [0] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,22,23,24] [0,2,4,7,9,10,15,16,18,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 14 [5,7,19,22] [5,7,19] [22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [5,7,19,22] [5,19] [7,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,15,16] [4,16] [15] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,15,18,20,21] [15] [6,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,7,10,11,13,14,15,16,17,22] [5,6,8,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [17] [1,3,5,7,13,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,16,19,22] [6,8,17,18,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,5,8,9,10,11,12,13,14,17,19,22,23,24] [0,1,2,9,10,13,17,22] [5,8,11,12,14,19,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [17] [0,5,7,9,10,11,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [17] [0,3,5,7,9,10,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,14,19,22] [1,6,8,13,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [5,8,11,12,14,19,23,24] [5,8,11,14,19,23,24] [12] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,19,22] [5,11,19] [0,7,9,10,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16] [2,15] [0,4,9,10,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,7,9,10,22] [7,22] [0,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16] [4,15,16] [9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,9,10] [0] [9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,4,9,10,16] [4,16] [0,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,21] [4,15,16,21] [0,2,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,17,19,22] [4,6,7,15,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,21,23,24] [23,24] [4,8,15,16,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,9,10,11,12,14,17,19,22,23,24] [0,1,2,4,6,8,13,15,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,9,10] [2] [0,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2] [4,7,9,10,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,14,17] [0,4,6,8,9,10,11,12,15,16,18,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [0,3,5,7,9,10,19,22] [0] [3,5,7,9,10,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,12,15,16,17,19,22] [0,1,6,8,11,13,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,7,9,10,19,22] [22] [3,5,7,9,10,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,14,15,16,17,19] [1,6,8,13,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [5,8,11,12,14,19,23,24] [12] [5,8,11,14,19,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,12,16,18,20] [1,5,7,8,9,10,11,13,14,17,19,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,21,23,24] [2,4,15] [8,10,11,12,16,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,15,17,18,19,22] [1,8,9,10,11,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [22] [1,3,5,7,13,17,19,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,6,7,9,10,19,20] [8,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [22] [0,3,5,7,9,10,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,17,19] [1,4,6,8,15,16,18,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,10] [10] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [9,10] [9] [10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,10,17,19,22] [1,4,6,8,9,11,12,13,14,15,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,21,23,24] [2,4,6,8,12,15,16,18,21,23,24] [11] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [8,10,11,12,16,21,23,24] [8,10,11,12,16,21] [23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,22] [22] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [0,2,4,15,16] [9,10,18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,7,12,13,14,15,16,17] [8,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,10] [4,7,9,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,10,12,13,14,17] [4,6,7,8,15,16,18,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,9,15,16] [9] [4,7,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,9,11,12,13,14,17] [2,4,6,7,8,15,16,18,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [0,9,10] [2,4,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,8,15,16,18,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [1,2,3,4,5,6,9,10,11,14,15,16] [0,8,12,13,17,18,19,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,6,9,10,11,14,15,16,20] [7,8,19,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,8,12,13,17,18,19,22,23,24] [12,17,19] [0,8,13,18,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,8,13,18,22,23,24] [18] [0,8,13,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,15,16,18,20] [5,7,8,17,19,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [0,8,13,22,23,24] [8,13,22,23,24] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,22,23,24] [0,2,4,7,9,10,15,16,18,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [9,10,18,21] [21] [9,10,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [5,7,17,19,22] [1,3,13] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,18,20] [5,7,8,17,19,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,7,11,17,19] [0,9,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,9,10,22] [22] [0,9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,15,16,18] [9,10,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [9,10,21] [21] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,9,10] [0] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [2,4,15,16,18,20] [4,16,18] [2,15,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [2,15,20] [2,15] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [9,10] [10] [9] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,9,13,14,17,19,20,23,24] [2,4,6,7,10,12,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [2,4,8,10,11,12,15,16,18,20,21] [23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [9,10,18,21] [21] [9,10,18] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 5 [4,7,15,16] [4,15,16] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,5,9,10,11,12,13,14,15,16,17,18,23,24] [6,7,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,8,13,22,23,24] [0,22,23,24] [8,13] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [0] [3,5,7,9,10,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,9,10,12,14,15,18] [0,1,8,11,13,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [9,10,18] [9] [10,18] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [2,4,8,11,12,15,16,18,20,21,23,24] [10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19] [0,2,4,6,8,11,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,12,13,14,17,19] [0,2,4,6,8,10,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [0,22] [5,7,9,10,11,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,15,18,19,20] [0,1,8,13,14,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,9,10,11,17,19] [9] [5,7,10,11,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,15,16,17,18,20] [1,8,9,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [8,20,21,24] [2,4,10,11,12,15,16,18,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,13,17,18] [0,8,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [10,18] [18] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 4 [6,20,21,22] [6,20,21] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,10,11,13,14,15,17,22,24] [5,6,7,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,15,16,18,20,21,23,24] [11,12] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,12,13,14,17,19] [0,2,4,6,8,9,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 9 [11,12] [12] [11] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19] [0,2,4,6,8,9,12,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [4,8,15,16,18,20,21,23] [24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,14,17,19] [0,4,6,8,9,11,12,15,16,18,20,21,23] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,15,16,17,19] [0,4,6,8,9,11,12,18,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [0,5,7,17,19,22] [3,9,10] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 6 [0,2,4,9,10,15,16,18,21] [2,4,9,10,15,16,18] [0,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,15,16,18] [0,1,5,7,13,17,19,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [2,3,4,6,9,10,15,16,18] [0,1,5,8,11,12,13,14,17,19,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,15,16,18,20] [0,1,5,7,11,12,13,17,19,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,11,12,13,14,17,19,22,23,24] [12] [0,1,5,8,11,13,14,17,19,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,12,16,18,20] [0,1,5,7,10,11,13,17,19,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,21] [0] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 18 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,6,8,11,13,14,17,19,23] [2,4,7,9,10,12,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,5,7,17,19,22] [5,7,17,19] [0,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,14,18,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,4,9,10,15] [7,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,11,12,15,18] [0,1,6,8,13,19,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,7,11,17,19,22] [0,9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,18] [1,5,7,8,11,12,13,14,17,19,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,15,16,18] [9,10,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 4 [6,20,21,22] [20,21,22] [6] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,6,13,14,17,24] [2,4,7,9,10,15,16,19,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [9,10,21] [21] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,11,15,19,23,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,22] [0] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,12,15,16,17,19,22] [0,1,6,8,11,13,18,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,9,10] [0] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [0,2,4,9,10,15,16] [18,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,14,15,16,17,19] [1,6,8,13,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [18,21] [18] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,6,7,15,16,18] [1,8,9,10,11,12,13,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,10,12,13,16,17,18,22] [5,7,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [20] [4,8,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,13,14,17,19,20,22] [1,2,4,6,8,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,8,15,16,18,20,21,23,24] [20] [2,4,8,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,13,14,17,19,20,22] [1,2,4,6,8,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,8,12,15,16,18,20,21,23,24] [20] [1,4,8,12,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,17,19,20,22] [1,2,4,6,8,13,14,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [20] [2,4,6,8,11,12,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,17,19,20,22] [1,2,4,6,8,11,12,14,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [20] [2,4,8,10,11,12,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,17,19,20,22] [1,2,4,6,8,9,13,14,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,11,13,14,17,19,22,23,24] [1,5,8,11,13,14,17,19,22,23,24] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,22,23,24] [0,2,4,7,9,10,15,16,18,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,5,7,17,19,22] [5,7,17,19] [0,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,4,9,10,15] [7,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,11,12,15,18] [0,1,6,8,13,19,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [5,7,17,19,22] [1,3,13] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,18,20] [5,7,8,17,19,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,15,18,20,21] [15] [6,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,9,10,12,15,16,17] [0,1,5,6,7,11,13,19,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,7,11,17,19] [0,9,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,9,10,22] [22] [0,9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,15,16,18] [9,10,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [9,10,21] [21] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,22] [0] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,12,15,16,17,19,22] [0,1,6,8,11,13,18,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,9,10] [0] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [0,2,4,9,10,15,16] [18,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,14,15,16,17,19] [1,6,8,13,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [18,21] [21] [18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,7,15,16,18] [1,8,9,10,11,12,13,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,11,17,19] [0,7,9,10,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [2,15] [0,4,9,10,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,7,9,10,22] [0,7,22] [9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,4,9,10,15] [7,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,15,18,20,21] [15] [6,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,15,16,17] [0,1,7,10,11,13,14,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,5,7,17,19,22] [17] [0,5,7,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,14,19,22] [1,6,8,13,17,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [17] [1,3,5,7,13,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,16,19,22] [6,8,17,18,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,11,13,14,17,19,22,23,24] [11,17] [0,1,5,8,13,14,19,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,15,17,18,20] [0,1,5,7,8,9,13,14,19,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,19,22,23,24] [19] [0,1,5,8,13,14,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,7,22] [7,22] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [0,4,9,10,16,18] [20] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [1,5,8,13,14,22,23,24] [0] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 14 [7,22] [22] [7] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [9,10,15,16] [4,18,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,18,21] [4,18] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [0,4,9,10,16] [18,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,9,10,11,13,14,15,16,17,19,24] [6,7,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [18,20] [18] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,14,15,18,19] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [1,5,8,13,14,22,23,24] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,15,16,18] [9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [4,16,18] [0,9,10,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,21,23,24] [2,4,15,18] [8,10,11,12,16,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,15,17,18,19,22] [1,8,9,10,11,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,10,21] [21] [9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 19 [0,9,10,20] [0,9,10] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,11,13,14,17,19,22,23,24] [1,5,8,11,13,14,17,19,22,23,24] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [0,5,7,17,19,22] [0] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,12,15,16,17,19,22] [0,1,6,8,11,13,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,18,21,23,24] [23,24] [4,8,15,16,18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,9,10,11,12,14,17,19,22,23,24] [0,1,2,4,6,8,13,15,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2] [4,7,9,10,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,14,17] [0,4,6,8,9,10,11,12,15,16,18,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [2] [0,4,9,10,15,16,18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,10] [10] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [9,10] [9] [10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,10,17,19,22] [1,4,6,8,9,11,12,13,14,15,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,21,23,24] [2,4,6,8,12,15,16,18,21,23,24] [11] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [8,10,11,12,16,21,23,24] [8,10,11,12,16,21] [23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,9,10] [9] [3,10] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,10,15,16,18] [9,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,15,16,17,18,19,22] [0,1,8,9,13,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,2,4,9,10,15,16,18,21] [2,4,10,15,18] [0,9,16,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,15,18] [0,1,5,7,8,9,11,12,13,17,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,9,16,21] [16] [0,9,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,14,16,17,18] [0,1,5,7,9,10,11,12,13,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [2,4,10,16,18] [0,9,15,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,10,11,12,14,16,17,18,19] [0,1,6,7,9,13,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,9,15,20] [15] [0,9,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,14,15,16,19] [1,8,9,11,13,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [4,15,16,18] [0,2,9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,7,15,16,18] [1,8,9,10,11,12,13,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [2,4,10,12,15,18] [8,11,16,20,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,10,12,15,18,19,22] [1,8,9,13,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,9,10,21] [9] [0,2,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19] [0,2,4,6,8,11,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [2,3,4,5,6,12,16,17,18,19] [0,1,8,9,10,11,13,14,15,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,21] [21] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 19 [0,9,20] [0,9] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,9,21] [0,9] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,11,15,19,23,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,4,9,10] [7,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,4,5,8,9,10,12,13,14,17,23,24] [6,7,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,15,18,20,21] [15] [6,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,8,9,10,11,12,13,14,15,16,17,23,24] [4,5,6,7,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,8,9,10,11,13,14,15,22,23,24] [0,1,8,9,11,13,14,24] [10,15,22,23] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [10,15,22,23] [10,15,23] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,13,14,15,17,18,20,23,24] [5,7,19,21,22] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [8,11,16,20,21,23,24] [8,20,21,23,24] [11,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,15,18,20,21] [15] [6,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 13 [3,10] [10] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,15,17] [0,1,7,10,11,12,13,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [4,8,16,18,20,21,24] [15,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,13,14,15,17] [0,4,6,8,9,10,11,12,16,18,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [0,7,10,11,19,22] [5,9,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,15,16,17] [0,1,7,10,11,13,14,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,9,17] [5] [9,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,15,17,22] [1,5,6,8,11,12,13,14,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [9,17] [9] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,10,11,12,15,17] [0,1,8,9,13,14,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,2,4,9,10,15,16,18,21] [0,2,4,9,10,15,18] [16,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,18] [1,5,7,8,11,12,13,14,17,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [16,21] [16] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,16,18] [0,1,5,7,12,13,14,17,19,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [20,21] [20] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,20,21,22] [20,22] [6,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,16,20,22] [1,5,6,8,13,14,17,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [5,6,18,20,21] [5,6,20] [18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,15,20,22] [1,4,8,11,13,14,17,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,18,21] [9,10,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,8,9,10,11,12,13,14,15,16,17,23,24] [4,5,6,7,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [5,7,22] [1,3,13,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,9,11,14,15,16,17,24] [5,6,7,8,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,8,12,15,16,18,20,21,23,24] [4,18,20,21,23,24] [1,8,12,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,15,16,17] [0,4,6,7,9,10,18,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,5,7,10,19] [3,9,14,17,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,12,13,15,17] [0,1,4,5,6,7,8,10,11,16,18,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,8,15,16,18,20,21,23,24] [4,18,20,21] [2,8,15,16,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,8,13,14,15,16,17,23,24] [0,4,6,7,9,10,11,18,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [4,16,21] [0,2,9,10,15,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,10,12,15,17] [4,5,6,7,16,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,9,10,15,18] [18] [0,2,9,10,15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [1,4,5,7,8,10,11,12,18,19,21,22,23,24] [0,6,9,13,14,16,17,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,13,14,15,16,17] [1,2,4,5,7,8,10,11,12,18,19,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [0,6,9,13,14,16,17,20] [0,6,9,13,16,20] [14,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,15,17] [0,2,4,5,6,8,9,10,12,13,16,18,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [14,17] [14] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,15,16,17] [0,2,6,7,8,9,10,12,14,18,19,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [2] [0,4,9,10,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,13,14,17,19] [0,4,6,7,8,9,10,11,12,15,16,18,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,4,9,10,15,16,18,20] [18] [0,4,9,10,15,16,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,17,18,19] [0,1,2,4,6,8,9,13,14,15,16,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [4,18,21,23] [2,8,10,11,12,15,16,20,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,13,14,15,16,17] [0,4,5,7,18,19,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,8,10,11,12,15,16,20,24] [20] [2,8,10,11,12,15,16,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,6,7,17,20,22] [1,2,4,8,11,12,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,4,9,10,15,16,20] [9] [0,4,10,15,16,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,9,13,14,17,19] [0,2,4,6,7,8,10,11,12,15,16,18,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [1,6,8,11,13,14,15,17,18,20,21,23,24] [0,2,5,7,9,10,12,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,19,22] [1,6,8,11,13,14,15,16,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [1,3,5,6,8,11,13,14,17,19,22,23,24] [0,2,4,9,10,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,22,23,24] [0,2,4,7,9,10,15,16,18,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,2,4,9,10,12,15,16,18] [0,2,4,9,10,15,16,18] [12] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [17] [1,3,5,7,13,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,16,19,22] [6,8,17,18,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [17] [0,5,7,9,10,11,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,2,4,9,10,15,16,18,21] [4,15,18] [0,2,9,10,16,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,6,15,17,18] [0,1,5,7,8,9,10,11,12,13,14,19,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,10] [10] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 6 [0,2,9,10,16,21] [2,16] [0,9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,14,15,16,17] [0,1,7,8,9,10,11,13,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [4,15,16,18] [0,2,9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,7,15,16,18] [1,8,9,10,11,12,13,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [2,4,15,16] [0,9,10,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,12,15,16,19] [0,1,8,10,11,13,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [4,15,16,18] [2,8,10,11,12,20,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,6,7,14,15,16,18,22] [1,8,10,11,13,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [2,3,4,5,6,12,16,17,18,19] [0,1,8,9,10,11,13,14,15,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,9,10,18,20] [0,9,10] [18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,15,16,18,21] [9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,2,9,10,21] [21] [0,2,9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,17,19,22] [4,6,7,15,16,18,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,19,22] [7,22] [0,5,9,10,11,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,9,10,11,19] [0] [5,9,10,11,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [23,24] [4,8,15,16,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,7,9,10,11,12,14,17,19,22,23,24] [0,1,2,4,6,8,13,15,16,18,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,2,9,10] [2] [0,9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2] [4,7,9,10,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,14,17] [0,4,6,8,9,10,11,12,15,16,18,19,20,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [22] [1,3,5,7,13,17,19,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,6,7,9,10,19,20] [8,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [22] [0,3,5,7,9,10,14,17,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,17,19] [1,4,6,8,15,16,18,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [9,10] [10] [9] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,12,15,16,18,20,21,23,24] [11] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 0 [2,8,10,11,12,20,21,23,24] [2,8,10,11,12,20,21] [23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [18,20] [18] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 4 [6,20,21,22] [6,20,21] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,17,18,19] [0,1,2,4,6,8,9,13,14,15,16,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,9,10,11,19,22] [9,10,11,22] [0,5,7,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,5,7,19] [5,19] [0,7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,17,22] [1,5,6,8,13,14,18,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,7] [7] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,4,9,10,15] [7,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,9,10,21] [9,10] [0,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,6,9,10,16,17] [0,1,7,8,12,13,14,19,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [9,10,15,16] [4,18,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,18,21] [4,18] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,14,15,18,19] [7,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,8,9,10,11,13,14,15,22,23,24] [1,8,11,13,14,22,23,24] [0,9,10,15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,13,19,22] [5,7,19,22] [1,3,13] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,18,20] [5,7,8,17,19,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,9,10,21] [21] [0,2,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,19,22] [5,7,11,19] [0,9,10,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,9,10,22] [22] [0,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,15,16,18] [9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,10,21] [21] [9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,13,14,15,17,18,20,23,24] [5,7,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,9,10] [0] [9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [5,7,17,19] [0,3,9,10,14,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,12,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,9,10,14,22] [22] [0,3,9,10,14] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,17,19] [1,4,6,8,15,16,18,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [23,24] [4,8,15,16,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,9,10,11,12,14,17,19,22,23,24] [0,1,2,4,6,8,13,15,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,9,10] [2] [0,9,10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2] [4,7,9,10,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,14,17] [0,4,6,8,9,10,11,12,15,16,18,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,8,10,11,12,20,21,23,24] [2] [8,10,11,12,20,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,15,17,18,19,22] [1,8,9,10,11,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [22] [1,3,5,7,13,17,19,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,6,7,9,10,19,20] [8,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [9,10] [10] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [9,10] [9] [10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,10,17,19,22] [1,4,6,8,9,11,12,13,14,15,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,12,15,16,18,20,21,23,24] [11] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [8,10,11,12,20,21,23,24] [8,10,11,12,20,21] [23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,5,7,9,10,11,19,22] [5,7,11,19] [0,9,10,22] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 6 [0,2,9,10,16,21] [0,2,9,10,16] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,16,17,18,22] [1,5,7,8,11,12,13,14,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [20] [4,8,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,13,14,17,19,20,22] [1,2,4,6,8,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,8,15,16,18,20,21,23,24] [20] [2,4,8,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,13,14,17,19,20,22] [1,2,4,6,8,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,8,12,15,16,18,20,21,23,24] [20] [1,4,8,12,15,16,18,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,17,19,20,22] [1,2,4,6,8,13,14,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [0,2,3,4,6,9,10,15,16,18,22] [1,5,8,11,12,13,14,17,19,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [1,5,8,11,12,13,14,17,19,23,24] [12] [1,5,8,11,13,14,17,19,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,12,16,18,20] [1,5,7,8,9,10,11,13,14,17,19,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,11,19] [5,11,19] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,4,9,10,15] [7,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,16] [16] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,15,16,17] [1,7,8,10,11,12,13,14,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [0,2,4,9,10,16,18] [15,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [15,20] [15] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,2,9,10,16,21] [2,16] [0,9,10,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,6,16,17,18] [0,1,7,9,10,11,12,13,14,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20] [2,15] [0,4,9,10,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,9,10,22] [0,22] [9,10] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,4,9,10,15] [7,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,9,10,21] [9,10] [0,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,9,10,16,17] [0,1,7,8,12,13,14,19,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [2,4,15,16,18] [0,9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,9,10,21] [10] [0,9,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,15,18,19,20] [0,1,8,13,14,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [2,3,4,6,10,11,12,15,17,18] [0,1,5,8,9,13,14,16,19,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,15,17,18,20] [0,1,5,7,8,9,13,14,19,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,9,13,14,16,19,22,23,24] [5,16,19] [0,1,8,9,13,14,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,8,10,11,12,13,14,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,8,9,13,14,22,23,24] [9] [0,1,8,13,14,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,18,20] [0,1,5,7,13,14,17,19,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,16] [16] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [0,22] [22] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,10,15,16,17] [1,6,8,9,13,14,19,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,21] [21] [0,9] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,5,9,10,11,12,13,14,15,16,17,18,23,24] [6,7,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [4,8,18,20,21,23] [15,16,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,5,13,15,16,17,24] [0,4,6,8,9,10,11,12,18,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [15,16,24] [24] [15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,5,13,14,15,16,17,18] [0,8,9,10,11,12,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [9,10,15,16] [4,18,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 22 [4,18,21] [4,18] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,21] [0] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,11,15,19,23,24] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [0,4,9,10,16] [18,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,9,10,11,13,14,15,16,17,19,24] [6,7,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [18,20] [18] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,14,15,18,19] [7,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,8,13,14,22,23,24] [1,8,13,14,22,23,24] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [19] [1,3,5,7,13,17,22,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,7,10,11,13,14,17,22,23] [2,4,6,8,15,16,18,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [19] [0,3,5,7,9,10,14,17,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,13,14,15,17,18,22] [1,6,8,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,22] [22] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [0,4,9,10,16,18] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,21] [0] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,21] [0,9] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,8,13,14,22,23,24] [1,8,13,14,22,23,24] [0] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [9,10,15,16] [4,18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,9,10,15,16,17,19,22] [0,1,4,6,8,12,13,14,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [4,18,21] [4,18] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,21] [0] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,11,15,19,23,24] [7,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [0,4,9,10,16] [18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,9,10,11,13,14,15,16,17,19,24] [6,7,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [18,20] [18] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,14,15,18,19] [7,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,8,13,14,22,23,24] [1,8,13,14,22,23,24] [0] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [4,9,10,15,16,18,21] [4,15,16,18] [9,10,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,4,9,10,16,18,20] [4,16,18] [0,9,10,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,8,10,11,12,15,16,18,20,21,23,24] [2,4,15,18] [8,10,11,12,16,20,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,15,17,18,19,22] [1,8,9,10,11,13,14,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [2,3,4,6,12,16,18] [0,1,5,8,9,10,11,13,14,15,17,19,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,12,16,18,20] [1,5,7,8,9,10,11,13,14,17,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [9,10,21] [21] [9,10] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 19 [0,9,10,20] [0,9,10] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,11,12,13,14,17,18,19] [7,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2,4,9,10] [7,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,8,9,10,12,13,14,17,23,24] [6,7,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,9,10,11,13,14,15,17,19,22,23,24] [1,5,8,11,13,14,17,19,22,23,24] [0,9,10,15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,13,14,15,17,18,20,23,24] [5,7,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [4,8,15,16,18,20,21,23,24] [23,24] [4,8,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,9,10,11,12,14,17,19,22,23,24] [0,1,2,4,6,8,13,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [2,4,7,9,10,15,16] [2] [4,7,9,10,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,14,17] [0,4,6,8,9,10,11,12,15,16,18,19,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18,21] [2] [0,4,9,10,15,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [9,10] [10] [9] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 14 [9,10] [9] [10] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,10,17,19,22] [1,4,6,8,9,11,12,13,14,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,12,15,16,18,20,21,23,24] [11] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [8,10,11,12,16,20,21,23,24] [8,10,11,12,16,20,21] [23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 23 [1,3,5,7,13,17,19,22] [13] [1,3,5,7,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,3,5,7,10,14,17,19,22] [9] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,7,10,11,12,14,17,19,22,24] [2,4,6,8,13,15,16,18,20,21,23] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [0,1,3,5,7,9,17,19,22,24] [2,4,6,8,10,11,12,13,14,15,16,18,20,21,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [4,6,9,10,15,16,18,20,21] [15] [4,6,9,10,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,23,24] [4,6,8,16,18,20,21,23,24] [15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,7,15,17,19,22] [0,4,6,8,9,10,11,12,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [4,6,8,18,20,21,23] [2,15,16,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,7,12,15,17,19,22] [0,4,6,8,9,10,11,18,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,15,16,24] [24] [2,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,14,15,16,18,19,22] [0,8,9,10,11,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [0,9,10,11] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,23,24] [4,6,8,16,18,20,21] [1,12,15,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,7,13,15,17,19,22,24] [0,4,6,8,9,10,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [4,6,8,18,20,21,23,24] [2,10,11,12,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,12,14,15,16,17,19,22] [0,4,6,8,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20,21] [0,9,10] [2,4,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [2,4,15,16,18,20,21] [2] [4,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,13,14,17,19] [0,4,6,7,8,9,10,11,12,15,16,18,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [0,2,4,7,9,10,15,16,18,20,21] [0,2,9,10] [4,7,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,9,10,14,17,24] [4,6,7,15,16,18,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [0,9] [3,5,7,10,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,15,16,17,18,19,22] [0,1,8,9,13,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [6,8,20,21,23] [2,4,11,12,15,16,18,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,7,11,12,13,14,15,16,18,19,22] [0,6,8,9,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [2] [0,4,6,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,2,6,7,9,10,15,16,18,19,20,21,22] [0,9] [2,6,7,10,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,9,13,14,17,23] [2,4,5,6,7,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [2,6,7,10,15,16,18,19,20,21,22] [2] [6,7,10,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,8,14,17,23,24] [0,4,5,6,7,9,10,11,12,15,16,18,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,10,15,16,18,19,20,21,22] [10] [6,7,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,9,10,11,13,14,17,23,24] [2,4,5,7,15,16,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [1,4,6,8,14,16,18,20,21,23,24] [0,5,7,9,10,11,12,13,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,15,17,19,22] [1,2,4,6,8,14,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [0,5,7,9,10,11,12,13,17,19,22] [0,9,10,12,13] [5,7,11,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,7,14,15,17,19,22] [0,2,8,9,10,12,13,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [5,7,11,17,19,22] [11] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,7,15,17,20,22] [1,2,8,9,11,12,13,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [1,3,4,6,8,12,13,14,15,18,23,24] [0,2,5,9,10,11,16,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,2,5,9,10,11,16,17,19,22] [2,9,10,11] [0,5,16,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,18,20] [0,1,5,7,13,14,17,19,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,5,16,17,19,22] [16] [0,5,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,12,16,18,20] [1,5,7,8,9,10,11,13,14,17,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,15,16,18,19,20,21,22] [0,9] [2,5,6,7,10,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,9,12,13,14] [2,4,6,7,10,15,16,17,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [1,3,4,8,11,13,14,18,23,24] [0,2,5,9,10,12,15,16,17,19,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,2,5,9,10,12,15,16,17,19,21,22] [0,2,9,10,15] [5,12,16,17,19,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,18] [1,5,7,8,11,12,13,14,17,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [5,12,16,17,19,21,22] [16] [5,12,17,19,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,6,13,14,15,16,18] [0,1,2,5,7,10,12,17,19,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [5,12,17,19,21,22] [12] [5,17,19,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,18] [0,1,5,7,8,9,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,3,4,8,12,13,14,16,23,24] [0,2,7,9,10,11,15,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,8,12,13,14,16,18,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,2,7,9,10,11,15,17,19,20,21,22] [2,10,15] [0,7,9,11,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,10,15,16,18] [0,1,5,7,9,11,12,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,7,9,11,17,19,20,21,22] [11] [0,7,9,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,18] [0,2,5,7,9,10,17,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,3,11,12,13,14,16] [0,2,6,7,8,9,10,15,17,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,16] [0,2,5,6,7,9,10,17,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,2,6,7,8,9,10,15,17,19,20,21,22,23,24] [0,2,9,10] [6,7,8,15,17,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,9,10] [1,5,7,8,11,13,14,17,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,8,15,17,19,20,21,22,23,24] [23,24] [6,7,8,15,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,13,14,23,24] [0,2,5,6,7,9,10,11,12,17,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,5,17,19,22] [0,22] [5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19,22] [5,7,17,19] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,22] [0] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [5,17,19,21,22] [5,17,19] [21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [4,16,18] [15,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [15,20,21] [15] [20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,7,19] [3,17,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,17,22] [17] [3,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [5,7,17,19] [3,10,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4,6,15,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,7,9,17,19,20,21,22] [0,7,9,21,22] [17,19,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,12,15,23,24] [23,24] [1,12,15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,6,15,16,17,18,19,20] [0,8,9,10,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,8,15,17,19,20,21,22] [7,8,15,21,22] [6,17,19,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,19,20,23,24] [0,2,4,7,8,9,10,11,12,15,16,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [7,10,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,17,19,22] [22] [5,7,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,8,10,11,12,13,14,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [5,17,19,21,22] [22] [5,17,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [20] [4,15,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,7,22] [3,5,9,10,14,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [21] [0,4,6,9,10,15,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [0,2,7,8,9,10,11,12,13,21,23,24] [1,4,5,6,14,17,18,19,20,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,14,17,19,20] [0,2,7,8,9,10,11,12,13,15,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [1,4,5,6,14,17,18,19,20,22] [1] [4,5,6,14,17,18,19,20,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,13,14,16,17,19,20] [0,1,2,7,8,9,10,11,15,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [17,19,20] [19] [17,20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [5,17,19,21] [5,17] [19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,17,19] [5,17] [3,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,7,11,12,13,14,18,19,22] [5,6,8,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [5,17] [7,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [7,19] [19] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [17,20] [20] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 6 [5,17,19,21] [5,17,19] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,12,13,14,17,19,23,24] [0,2,4,7,8,9,10,15,16,18,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [5,17,19] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,17,19] [5,7,19] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,9,10,16,17,18,22] [1,5,6,7,8,12,13,14,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [5,7,17,19,22] [5,7,19,22] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,15,16,17,18] [0,2,5,6,7,9,10,12,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,5,17,19] [5,19] [3,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,12,15,17,18] [0,1,5,7,10,11,13,19,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,17,19] [19] [3,5,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,7,9,11,12,13,14,16,17,18,22] [6,8,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,17,19,20] [19] [6,17,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,19,22] [1,5,6,8,13,14,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,17,20] [20] [6,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,16,20,22] [1,5,6,8,13,14,17,18,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,15,16,18,21] [21] [4,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,12,18,20,22] [1,5,8,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,7,22] [1,3,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,9,12,13,14,15,17,18,24] [5,6,7,8,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 23 [1,3,17,19] [19] [1,3,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,10,11,12,13,16,17,18] [6,8,19,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [2,5,6,7,10,15,16,18,19,20,21,22] [2,5,6,7,10,15,20,22] [16,18,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,15,20,22] [1,4,8,11,13,14,17,18,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [16,18,19,21] [16,19] [18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,16,19,22] [1,5,6,8,11,12,13,14,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [3,5,9,10,14,17,19] [9,10] [3,5,14,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,12,13,15,17,18] [0,1,8,9,10,11,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [20,21] [4,7,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,11,12,15,16,18,22] [1,5,8,13,14,17,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,15,16,18,19,20,21,22] [6,18,20,21] [7,15,16,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [7,15,16,19,22] [7] [15,16,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,10,15,16,18,19] [1,6,7,8,9,13,14,17,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [5,7,19,22] [1,3,13,17,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,9,10,11,17,18] [5,6,7,8,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 8 [1,3,13,17,24] [13] [1,3,17,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,7,14,17,19,22,24] [2,4,6,8,9,10,11,12,13,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [4,5,6,14,17,18,19,20,22] [5,19] [4,6,14,17,18,20,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,13,14,17,18,24] [0,2,5,7,8,9,10,11,12,15,19,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [0,1,2,6,8,9,10,14,15,19,20,21,23] [5,7,11,12,13,17,18,22,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,17,18] [0,1,2,6,8,9,10,14,15,16,19,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [5,7,11,12,13,17,18,22,24] [7,11,12,22,24] [5,13,17,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,13,14,17,18] [0,2,7,9,10,11,12,15,16,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [5,13,17,18] [5] [13,17,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,8,11,13,14,17,18,23,24] [0,2,5,7,9,10,12,15,16,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [15,16,19,22] [15,16] [19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,19,22] [1,6,8,11,13,14,15,16,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,15,16,18] [4,16] [7,15,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,13,14,16] [0,2,6,7,9,10,17,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [3,5,14,17,19] [5] [3,14,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,11,12,15,17,19,22] [1,4,5,6,8,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [3,14,17,19] [19] [3,14,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,13,14,15,17,18,22] [1,6,8,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,17] [17] [6] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 16 [13,17,18] [13,18] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,14,17] [1,2,6,7,8,13,15,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [18,21] [18] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,15,16,18,19,22] [1,4,8,11,13,14,17,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18] [15,16] [4,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,18,20,22] [1,5,8,11,13,14,15,16,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [19,22] [22] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,11,13,14,18,19] [0,2,6,7,8,9,10,15,16,17,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,15,18] [7,15] [18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [5,17,19] [17,19] [5] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,6,17,19,20] [0,1,2,4,5,8,9,11,14,15,16,18,21,22,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,6,18,20] [1,2,7,8,9,10,12,14,15,16,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [7,15,18] [18] [7,15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,17,18] [0,1,2,4,6,8,9,10,11,13,14,15,16,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [19,22] [19] [22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,17] [5] [3,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,7,10,11,13,14,15,16,17,22] [5,6,8,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20] [0,4,9,10,15,16,20] [6,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [6,18] [18] [6] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [7,15] [15] [7] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,5,9,10,11,12,13,14,15,16,17,18,23,24] [6,7,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,15,16,18] [4,16,18] [15] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,13,14,15,17,19,22,23,24] [4,6,7,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [4,6,9,10,16,18,20,21] [10] [4,6,9,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [2,4,6,8,12,15,16,18,20,21,23,24] [11] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,10,11,13,14,17,19,22] [0,2,4,6,8,9,12,15,16,18,20,21,23,24] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,13,17,19,22] [0,4,6,8,9,11,12,15,16,18,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [4,6,9,16,18,20,21] [6,18,21] [4,9,16,20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20,21] [0,2,4,9,10,15,16] [18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,9,10,11,13,14,15,16,17,19,24] [6,7,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [0,2,4,7,9,10,15,16,18,20,21] [0,2,9,10] [4,7,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,9,10,14,17,24] [4,6,7,15,16,18,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [4] [7,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,8,9,10,12,13,14,17,23,24] [6,7,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,2,6,7,9,10,15,16,18,19,20,21,22] [2,9,10,16] [0,6,7,15,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,9,10,11,12,16,17,23,24] [4,6,7,18,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,6,7,15,18,19,20,21,22] [0] [6,7,15,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,9,13,14,17,23] [2,4,5,6,7,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,15,18,19,20,21,22] [15] [6,7,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,8,9,10,11,12,13,14,15,16,17,23,24] [4,5,6,7,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,15,16,18,19,20,21,22] [0,2,9,10] [5,6,7,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,9,10,14,23,24] [4,6,7,17,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,2,3,8,10,12,14,23,24] [0,6,7,9,11,13,15,16,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,8,10,12,14,23,24] [5,6,7,17,18,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [18,20,21] [21] [18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 21 [3,17] [17] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,8,9,10,11,13,14,16,18,20,23,24] [5,17,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,17,19] [3,7,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,17,19] [1,3,7,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,11,12,13,14,15,18,22] [5,8,17,19,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,17,19] [0,7,9,10,11,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,12,18,20,22] [1,5,8,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,7,9,10,11,22] [11] [0,7,9,10,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,17,20,22] [1,8,11,13,14,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [5,19] [1,3,7,13,17,22,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,7,9,10,11,12,13,14,15,16,17,18,20,22] [5,8,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [0,6,7,9,11,13,15,16,17,19,20,21,22] [15,16,17] [0,6,7,9,11,13,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,15,16,17] [0,1,5,7,9,10,11,13,14,19,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [2,3,5,16,17,18] [0,1,4,8,9,10,11,12,13,14,15,19,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,16,17,18] [0,1,7,9,10,11,12,13,14,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,1,4,8,9,10,11,12,13,14,15,19,21,22,23,24] [4,15] [0,1,8,9,10,11,12,13,14,19,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,15,17,18] [0,1,5,7,8,9,10,11,12,13,14,19,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,1,8,9,10,11,12,13,14,19,21,22,23,24] [12] [0,1,8,9,10,11,13,14,19,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,12,16,17] [0,1,7,9,10,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 22 [6,18,21] [6,18] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [0,7,9,10,22] [0,9,10] [7,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [7,15,16,18,20,21] [15,18] [7,16,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,23,24] [8,21,23,24] [4,6,15,16,18,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,13,14,15,16,18,20,22] [0,8,9,10,11,12,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,6,15,16,18,20] [20] [4,6,15,16,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,6,7,15,16,18,19,22] [0,8,9,10,11,12,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [0,9] [3,5,7,10,17,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,6,7,11,12,17,18,22] [0,1,8,9,13,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [8,21,23,24] [2,4,6,15,16,18,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,14,15,16,18,19,22] [0,8,9,10,11,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,9] [3,5,7,10,14,17,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,6,7,13,14,16,17,18,19,20,22] [0,1,8,9,11,12,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 4 [0,6,7,9,11,13,19,20,21,22] [0,9] [6,7,11,13,19,20,21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,9,10] [1,5,7,8,11,13,14,17,19,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 4 [6,7,11,13,19,20,21,22] [11] [6,7,13,19,20,21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,10,11,12,16] [0,1,6,7,9,13,14,18,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [0,1,8,9,10,11,13,14,19,21,22,23,24] [0,9,10,19] [1,8,11,13,14,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [1,8,11,13,14,21,22,23,24] [11] [1,8,13,14,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,11,12,15,17,18] [0,1,7,9,13,14,19,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [8,21,23,24] [2,4,6,11,12,15,16,18,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,7,11,13,14,16,18,19,20,22] [0,8,9,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [2] [0,4,6,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [2,3,4,6,10,11,12,15,17,18] [0,1,5,8,9,13,14,16,19,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,15,17,18,20] [0,1,5,7,8,9,13,14,19,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,9,13,14,16,19,22,23,24] [16] [0,1,5,8,9,13,14,19,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,12,16,18,20] [1,5,7,8,9,10,11,13,14,17,19,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,9,13,14,19,22,23,24] [9] [0,1,5,8,13,14,19,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,18,20] [0,1,5,7,13,14,17,19,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,19,22,23,24] [19] [0,1,5,8,13,14,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [0,1,8,9,10,12,20,21,23] [4,5,6,7,11,13,14,16,17,18,19,22,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,6,7,13,14,15,17,18,22] [0,1,2,8,9,10,12,20,21,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [4,5,6,7,11,13,14,16,17,18,19,22,24] [11,24] [4,5,6,7,13,14,16,17,18,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,6,7,17,18,19,22] [1,2,8,10,11,12,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [2,3,4,11,12,17] [0,1,7,8,9,10,13,14,15,16,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,11,12,17,18] [0,1,5,6,7,8,9,13,14,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 18 [0,1,7,8,9,10,13,14,15,16,19,20,21,22,23,24] [10,15,16] [0,1,7,8,9,13,14,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,10,15,16,18] [0,1,5,7,9,11,12,13,14,17,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [7,16,20,21] [16] [7,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 14 [7,22] [22] [7] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,5,10,15,16,17] [1,6,8,9,13,14,19,20,21,22,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [3,5,15,16,17] [1,7,8,10,11,12,13,14,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [7,20,21] [20] [7,21] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [0,1,5,8,13,14,23,24] [22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,1,3,5,8,9,13,14,17,20,23,24] [2,4,6,7,10,11,12,15,16,18,21,22] (by decide)
          intro hK
          refine L_lib_30858.split hK 14 [7,22] [7] [22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 24 [3,7,22] [7] [3,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4,6,10,15,16,18,21] [0,9,20] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,1,3,5,9,11,13,14,17,20,22,24] [2,4,6,7,10,12,15,16,18,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 7 [0,9,20] [0,9] [20] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [7,22] [22] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4,6,15,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 7 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [0,1,5,22,23,24] [8,13,14] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [8,13,14] [8,13] [14] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [3,4,6,14,15,18,20] [5,7,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [22] [6,7,18,19,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,9,10,11,12,17,22] [1,4,5,7,8,13,14,15,16,18,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [0,5,22] [1,8,13,14,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 4 [6,7,13,19,20,21,22] [7,19,21,22] [6,13,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,6,15,16,18] [18] [4,6,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,17,18,19,22] [1,2,4,6,8,13,14,15,16,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20] [18] [2,4,6,15,16,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,17,18,19,22] [1,2,4,6,8,12,13,14,15,16,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [4,5,6,7,13,14,16,17,18,19,22] [5,7,17,19,22] [4,6,13,14,16,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 11 [2,4,6,15,16,20] [15] [2,4,6,16,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,15,17,19,22] [1,2,4,6,8,12,13,14,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 18 [0,1,7,8,9,13,14,19,20,21,22,23,24] [0,7,9,19,21,22] [1,8,13,14,20,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,6,15,16] [6] [4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,6,7,9,10,11,12,17,19,22] [1,2,4,8,13,14,15,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [4,6,13,14,16,18] [13] [4,6,14,16,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,14,15,16,18,19,22] [1,2,8,13,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,15,16] [15] [4,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,15,17,19,22] [1,2,4,6,8,14,16,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [4,6,14,16,18] [14] [4,6,16,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,4,6,7,9,10,11,12,16,18,22] [1,2,8,13,14,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [1,8,13,14,21,22,23,24] [22] [1,8,13,14,21,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,16,17,18,22] [1,5,7,8,11,12,13,14,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 3 [5,6,7,15,16,18,19,20,21,22] [6,18,20] [5,7,15,16,19,21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,6,8,12,13,14,18,20,23,24] [0,2,4,5,7,9,10,15,16,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [0,2,5,7,9,10,11,12,15,17,19,21,22] [1,6,8,13,14,18,20,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,20,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [15] [0,4,6,9,10,16,18,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,2,3,5,7,13,14,15,17,19] [0,4,6,8,9,10,11,12,16,18,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,16,18,20,21] [18] [0,4,6,9,10,16,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [0,2,5,7,9,10,11,12,19,21,22] [1,4,6,8,13,14,17,18,20,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,16,18,20,23,24] [0,2,5,7,9,10,11,12,15,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [1,4,6,8,13,14,17,18,20,23,24] [1,6,8,13,20,23,24] [4,14,17,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,14,16,17,18,19,22] [1,2,6,8,13,15,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,14,17,18] [14] [4,17,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,4,5,6,7,9,10,11,12,16,17,18,19,20,22] [1,2,8,14,15,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,17,18] [17] [4,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,20,23,24] [0,2,5,7,9,10,12,15,17,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,16] [16] [4] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,14,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 16 [1,6,8,13,14,18,20,23,24] [1,6,8,13,18,20,23,24] [14] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,17,19,22] [1,2,6,8,13,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,6,7,9,10,11,12,17,18,19,20,22] [1,2,8,14,15,16,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,1,8,9,10,11,13,14,19,21,22,23,24] [0,8,9,10,11,13,14,19] [1,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,11,12,13,14,17,18,19] [7,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,21,22,23,24] [1,23,24] [21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,11,15,19,23,24] [7,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,15,16,18,20,21] [18] [7,15,16,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,11,13,18,23] [6,7,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [0,1,3,4,6,8,9,11,13,14,16,17,18,19,24] [2,5,10,12,15,22,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [2,5,10,12,15,22,23] [2,5,12,15] [10,22,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,11,12,13,14,15,17,20] [7,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [10,22,23] [10,23] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,13,14,15,17,18,20,23,24] [5,7,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,7,22] [7] [3,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,7,9,10,22] [7] [0,9,10,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,7,13,17,22,24] [7,17] [1,3,13,22,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,10,15,18,20,22,24] [5,7,8,17,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [5,7,17,19] [0,3,9,10,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [5,7,17,19] [0,3,9,10,14,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,12,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [0,6,7,9,11,13,19,20,21,22] [9,13] [0,6,7,11,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,9,10,12,13,14,24] [5,7,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [0,6,7,11,19,20,21,22] [11] [0,6,7,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,15,17] [5,7,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [0,6,7,19,20,21,22] [0] [6,7,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,8,9,10,12,14,15,17,23,24] [6,7,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,2,3,4,8,9,11,12,13,14,17,23,24] [0,7,10,15,16,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,8,9,11,12,13,14,17,18,23,24] [5,6,7,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,7,10,15,16,19,20,21,22] [10] [0,7,15,16,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,8,9,10,11,12,13,18,23,24] [5,6,7,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [21] [0,2,4,6,9,10,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,9,10,22] [0,10,22] [9] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20] [2,4,6,15,16,18,20] [0,9,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [0,10,22] [22] [0,10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,10] [0,10] [9] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,6,8,15,16,17,18,19,20,22,23,24] [0,1,7,10,11,13,14,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [2,4,6,8,11,12,15,16,18,20,21,23,24] [10] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19] [0,2,4,6,8,11,12,15,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,7,9,12,13,14,17,19] [0,2,4,6,8,10,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20] [2,4,6,10,15,16,18,20] [0,9] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,15,16,17,18,20] [1,8,9,13,14,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,8,17,18,20,22,23,24] [0,1,7,9,12,13,14,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [18,20] [18] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 22 [6,18,21] [6,21] [18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,5,8,10,11,12,14,17,18,19] [6,7,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,23,24] [6,8,20,21,23,24] [4,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,7,13,14,18,19,22] [0,6,8,9,10,11,12,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [9,10,11,22] [0,5,7,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [0,5,7,17,19] [0] [5,7,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [7] [5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [0,7,9,22] [3,5,10,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,14,15,16,17,18,19] [0,1,6,7,8,9,11,13,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [0,6,7,9,11,13,15,16,17,19,20,21,22] [0,6,9,13,15,16,20,21] [7,11,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,17,18,19] [0,1,2,4,6,8,9,13,14,15,16,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [7,11,17,19,22] [11,17] [7,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,15,17] [5,7,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,19,22] [1,5,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [7,19,22] [7,22] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,12,16,22] [1,6,8,13,14,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 21 [3,17] [17] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,7,8,9,10,12,13,14,19] [5,6,17,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,15,16,18,20,21] [7,15,16,18] [20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,12,15,16,17,18,22] [1,6,8,11,13,14,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,10,17,19] [5,17] [3,10,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,14,15,18,22] [1,5,8,11,12,13,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [7,22] [6,18,19,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,15,17,22] [1,6,8,11,12,13,14,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5] [1,3,7,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,14,15,19,22] [5,6,8,18,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [6,8,20,21,23] [2,4,15,16,18,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,15,18,19] [0,6,8,9,10,11,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,15,16,18,24] [24] [2,4,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,14,15,16,18,19,22] [0,8,9,10,11,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,23,24] [6,8,20,21,23] [1,4,12,15,16,18,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,7,12,16,17,18,19,22] [0,6,8,9,10,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,12,15,16,18,24] [24] [1,4,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,11,12,13,14,15,16,17,18,19] [0,8,9,10,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [6,8,20,21,23,24] [2,4,10,11,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [8,20,21,23,24] [2,4,6,11,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,17,18,19] [0,7,8,9,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 9 [2,4,6,11,12,15,16,18] [6] [2,4,11,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,8,11,13,14,18,19,23,24] [0,6,7,9,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,9] [3,5,7,10,14,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,7,13,14,16,17,18,19,20,22] [0,1,8,9,11,12,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [5] [1,3,7,13,17,19,22,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,14,16,17,18,19,22,24] [5,8,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [5,6,7,15,16,18,19,20,21,22] [7,22] [5,6,15,16,18,19,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,22] [1,5,6,8,11,12,13,14,17,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [6,20,21] [0,2,4,9,10,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,9,10,15,16,18] [2] [0,4,9,10,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [1,3,5,6,8,11,12,13,14,17,18,23,24] [0,2,4,9,10,15,16,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,2,4,9,10,15,16,19,22] [0,2,4,9,10,15,16,22] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,10,19] [10] [3,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,7,17,19,22] [7] [1,3,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,9,13,14,16,17,18,19,20,24] [7,8,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [3,5,7,10,14,17,19,22] [7,22] [3,5,10,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,1,2,4,7,8,9,10,11,12,15,16,21,24] [3,13,14,17,19,20,22,23] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,17,19,20] [0,1,2,4,7,8,9,10,11,12,15,16,18,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [3,13,14,17,19,20,22,23] [13,14,22,23] [3,17,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,17,19,20] [1,2,4,7,8,12,13,14,15,16,18,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [3,17,19,20] [3,17] [19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,16,17,18] [0,1,5,6,8,10,11,13,14,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [19,20] [19] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [1,2,6,7,8,9,11,14,15,21,23,24] [0,5,10,12,13,17,18,19,20,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,17,18,19] [1,2,6,7,8,9,11,14,15,16,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [0,5,10,12,13,17,18,19,20,22] [0,10,12,13,22] [5,17,18,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,17,18,19] [0,2,8,9,10,11,12,13,15,16,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [5,17,18,19,20] [20] [5,17,18,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,7,11,13,14,17,18,19,22,24] [0,2,6,8,9,10,12,15,16,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [0,2,7,8,9,10,11,12,13,21,23,24] [1,4,5,6,14,17,18,19,20,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,14,17,19,20] [0,2,7,8,9,10,11,12,13,15,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [1,4,5,6,14,17,18,19,20,22] [1,6,14,20] [4,5,17,18,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,7,16,18,19,22] [1,2,6,8,12,13,14,15,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,17,18,19,22] [22] [4,5,17,18,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,11,12,13,14,17,18,19] [0,2,6,8,9,10,15,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [1,5,8,11,12,13,14,17,19,21,23,24] [0,2,3,4,9,10,15,16,18,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [0,2,3,4,9,10,15,16,18,22] [0,2,3,4,9,10,16,18,22] [15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,16,17,18,22] [1,5,7,8,11,12,13,14,19,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,15,17,18] [1,7,8,9,11,12,13,14,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,17,19] [3,7,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [1,3,5,8,12,13,14,17,19,23,24] [0,2,4,6,9,10,11,15,16,18,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,2,4,6,9,10,11,15,16,18,22] [0,9] [2,4,6,10,11,15,16,18,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,9,13,14,17,19,20,23,24] [2,4,6,7,10,12,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [2,4,6,10,11,15,16,18,22] [11] [2,4,6,10,15,16,18,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,11,13,14,17,19,20] [0,2,4,6,7,8,9,10,12,15,16,18,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [5,7,11,17,19] [0,9,10,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [5,7,17,19] [0,3,9,10,14,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,12,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,6,7,9,11,13,15,16,17,19,20,21,22] [15,16,17] [0,6,7,9,11,13,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,15,16,17] [0,1,5,7,9,10,11,13,14,19,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [2,3,5,16,17,18] [0,1,4,8,9,10,11,12,13,14,15,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,6,16,17,18] [0,1,7,9,10,11,12,13,14,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,4,8,9,10,11,12,13,14,15,19,21,22,23,24] [4,15] [0,1,8,9,10,11,12,13,14,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,6,15,17,18] [0,1,5,7,8,9,10,11,12,13,14,19,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,8,9,10,11,12,13,14,19,21,22,23,24] [12] [0,1,8,9,10,11,13,14,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,6,12,16,17] [0,1,7,9,10,11,13,14,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 22 [6,18,21] [6,18] [21] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 14 [0,9,10,22] [0,9,10] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [2,4,6,10,15,16,18,22] [2,4,6,10,15,16,18] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [0,2,4,6,9,10,15,16,18,21] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [2,4,6,10,15,16,18,22] [2,4,6,10,15,18] [16,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,13,14,15,17,18,20,23,24] [5,7,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [16,22] [16] [22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,6,8,9,11,13,14,16,17,18,19,20,24] [7,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [0,2,4,6,9,10,15,16,18,21] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [0,9,10,22] [0,10,22] [9] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,15,16,17,18,20] [1,8,9,13,14,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [4,9,16,20] [9] [4,16,20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [2,4,6,8,10,11,12,15,16,18,20,21] [23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,9,13,14,17,19,22,24] [0,2,4,6,8,10,11,12,15,16,18,20,21] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 12 [4,6,8,15,16,18,20,21,23,24] [8,21,23,24] [4,6,15,16,18,20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,4,6,7,13,14,15,16,18,20,22] [0,8,9,10,11,12,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 5 [0,2,4,7,9,10,15,16,18,20,21] [0,2,9,10] [4,7,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,5,9,10,14,17,24] [4,6,7,15,16,18,19,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 14 [0,5,7,9,10,11,17,19,22] [0] [5,7,9,10,11,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,4,5,7,11,12,16,17,19,20,22] [0,1,8,13,14,21,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 19 [0,2,4,9,10,15,16,18,20,21] [2] [0,4,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,5,13,14,17,19] [0,4,6,7,8,9,10,11,12,15,16,18,20,21,22,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 9 [2,4,6,8,11,12,15,16,18,20,21,23,24] [8,21,23,24] [2,4,6,11,12,15,16,18,20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,4,6,7,11,13,14,16,18,19,20,22] [0,8,9,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 7 [0,2,4,6,9,10,15,16,18,20,21] [2] [0,4,6,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,5,7,17,19] [0,4,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 17 [0,2,6,7,9,10,15,16,18,19,20,21,22] [2] [0,6,7,9,10,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,2,3,8,14,17,23,24] [0,4,5,6,7,9,10,11,12,15,16,18,19,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 20 [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24] [2,3,4,6,12,16,18] [0,1,5,8,9,10,11,13,14,15,17,19,22,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,4,6,12,16,18,20] [1,5,7,8,9,10,11,13,14,17,19,21,22,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [4,16,20] [16] [4,20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 12 [4,6,15,16,18,20] [4,6,18,20] [15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,16,17,19,22] [0,4,6,8,9,10,11,12,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,9,10,11,17,19,22] [9,10,11] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,4,9,10,15,16,18,20,21] [0,9,10] [4,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [4,6,8,18,20,21,23,24] [2,10,11,12,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,7,10,12,14,15,16,17,19,22] [0,4,6,8,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 9 [2,4,6,11,12,15,16,18,20] [6,18,20] [2,4,11,12,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,16,17,19,22,24] [0,6,8,9,18,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [8,21,23,24] [2,4,6,15,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,14,15,16,18,19,22] [0,8,9,10,11,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,23,24] [6,8,20,21,23] [1,4,12,15,16,18,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,7,12,16,17,18,19,22] [0,6,8,9,10,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [0,9] [3,5,7,10,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,15,16,17,18,19,22] [0,1,8,9,13,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,9] [3,5,7,10,14,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,7,13,14,16,17,18,19,20,22] [0,1,8,9,11,12,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,6,7,9,10,15,16,18,19,20,21,22] [0,9] [6,7,10,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,9,13,14,17,23] [2,4,5,6,7,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,10,15,16,18,19,20,21,22] [10] [6,7,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,9,10,11,13,14,17,23,24] [2,4,5,7,15,16,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [0,2,8,9,10,11,12,13,20,21,23,24] [1,4,5,6,7,14,17,18,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,7,16,17,19,22] [0,2,8,9,10,11,12,13,15,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [1,4,5,6,7,14,17,18,19,22] [1,6,14] [4,5,7,17,18,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,7,16,18,19,22] [1,2,6,8,12,13,14,15,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,15,16,18,19,20,21,22] [0,9] [2,5,6,7,10,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,9,12,13,14] [2,4,6,7,10,15,16,17,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,5,8,9,10,11,13,14,15,17,19,22,23,24] [9,10,11] [0,1,5,8,13,14,15,17,19,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,18,20] [0,1,5,7,13,14,17,19,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [0,6,8,9,10,20,21,23,24] [1,4,5,7,11,12,13,14,16,17,18,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,7,11,13,14,15,16,17,18,19,22] [0,2,6,8,9,10,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [1,4,5,7,11,12,13,14,16,17,18,19,22] [1,11,12,13] [4,5,7,14,16,17,18,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,16,17,18,19,20,22] [1,2,8,11,12,13,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [0,2,3,4,9,10,15,18] [1,5,8,11,12,13,14,16,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,18] [1,5,7,8,11,12,13,14,17,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,11,12,13,14,16,17,19,21,22,23,24] [11,12] [1,5,8,13,14,16,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,18] [0,1,5,7,8,9,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,13,14,16,17,19,21,22,23,24] [16] [1,5,8,13,14,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,16,18] [0,1,5,7,12,13,14,17,19,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [2,3,4,10,15,16] [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,10,15,16,18] [0,1,5,7,9,11,12,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,2,3,9,10] [1,6,7,8,11,12,13,14,15,16,17,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,9,10] [1,5,7,8,11,13,14,17,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [15,16] [15] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 2 [4,5,7,14,16,17,18,19,22] [4,14,16,18] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,15,17,19,22] [1,2,4,6,8,14,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [1,8,13,14,23,24] [5,17,19,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,13,14,15,17,19,22,23,24] [1,8,13,14,15,23,24] [0,5,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] [1,8,12,13,14,23,24] [0,7,9,11,17,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,12,13,14,16,18,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,7,9,11,17,19,20,21,22] [11] [0,7,9,17,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,18] [0,2,5,7,9,10,17,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [1,6,7,8,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,11,12,13,14,16] [6,7,8,15,17,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,16] [0,2,5,6,7,9,10,17,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,7,8,15,17,19,20,21,22,23,24] [23,24] [6,7,8,15,17,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,13,14,23,24] [0,2,5,6,7,9,10,11,12,17,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,5,17,19,22] [0,22] [5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [5,7,17,19,22] [5,7,17,19] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,22] [0] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [5,17,19,21,22] [5,17,19] [21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [4,16,18] [15,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [15,20,21] [15] [20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,7,19] [3,17,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,17,22] [17] [3,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [5,7,17,19] [3,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4,6,15,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,7,9,17,19,20,21,22] [0,7,9,21,22] [17,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,7,8,15,17,19,20,21,22] [7,8,15,21,22] [6,17,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,19,20,23,24] [0,2,4,7,8,9,10,11,12,15,16,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [7,10,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19,22] [22] [5,7,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,8,10,11,12,13,14,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [5,17,19,21,22] [22] [5,17,19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [20] [4,15,16,18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,7,17,18,19,22] [7] [4,5,17,18,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,14,17,19,20] [0,2,7,8,9,10,11,12,13,15,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,12,15,16,18,24] [24] [1,4,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,15,16,17,18,19,20] [0,8,9,10,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [3,5,7,10,14,17,19,22] [7,22] [3,5,10,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [21] [0,4,6,9,10,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [17,19,20] [19] [17,20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [5,17,19,21] [5,17] [19,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,5,17,19] [5,17] [3,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,7,11,12,13,14,18,19,22] [5,6,8,17,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [5,7,17,19] [5,17] [7,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [7,19] [19] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [17,20] [20] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 6 [5,17,19,21] [5,17,19] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,12,13,14,17,19,23,24] [0,2,4,7,8,9,10,15,16,18,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [5,7,17,19] [5,17,19] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [5,7,19] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,9,10,16,17,18,22] [1,5,6,7,8,12,13,14,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [5,7,17,19,22] [5,7,19,22] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,15,16,17,18] [0,2,5,6,7,9,10,12,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,17,19] [5,19] [3,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,15,17,18] [0,1,5,7,10,11,13,19,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,17,19] [19] [3,5,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,7,9,11,12,13,14,16,17,18,22] [6,8,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17,19,20] [19] [6,17,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,19,22] [1,5,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17,20] [20] [6,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,16,20,22] [1,5,6,8,13,14,17,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18,21] [21] [4,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,12,18,20,22] [1,5,8,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,17,18,19,22] [5,19] [4,17,18,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,13,14,17,18,24] [0,2,5,7,8,9,10,11,12,15,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,7,22] [1,3,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,9,12,13,14,15,17,18,24] [5,6,7,8,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,17,19] [19] [1,3,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,10,11,12,13,16,17,18] [6,8,19,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [2,5,6,7,10,15,16,18,19,20,21,22] [2,5,6,7,10,15,20,22] [16,18,19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,15,20,22] [1,4,8,11,13,14,17,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [16,18,19,21] [16,19] [18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,16,19,22] [1,5,6,8,11,12,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [3,5,10,14,17,19] [10] [3,5,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,13,15,17,18] [0,1,8,9,10,11,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [20,21] [4,7,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,11,12,15,16,18,22] [1,5,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,7,15,16,18,19,20,21,22] [6,18,20,21] [7,15,16,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [7,15,16,19,22] [7] [15,16,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,10,15,16,18,19] [1,6,7,8,9,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20] [6,20] [2,4,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,12,13,14,16,17,18] [0,5,6,8,9,10,11,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [5,7,19,22] [1,3,13,17,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,9,10,11,17,18] [5,6,7,8,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,13,17,24] [13] [1,3,17,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,7,14,17,19,22,24] [2,4,6,8,9,10,11,12,13,15,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [0,1,2,6,8,9,10,14,15,19,20,21,23] [5,7,11,12,13,17,18,22,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,17,18] [0,1,2,6,8,9,10,14,15,16,19,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [5,7,11,12,13,17,18,22,24] [7,11,12,22,24] [5,13,17,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,13,14,17,18] [0,2,7,9,10,11,12,15,16,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [5,13,17,18] [5] [13,17,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,11,13,14,17,18,23,24] [0,2,5,7,9,10,12,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [15,16,19,22] [15,16] [19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,19,22] [1,6,8,11,13,14,15,16,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18] [4,16] [7,15,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,13,14,16] [0,2,6,7,9,10,17,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [3,5,14,17,19] [5] [3,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,11,12,15,17,19,22] [1,4,5,6,8,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [3,14,17,19] [19] [3,14,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,13,14,15,17,18,22] [1,6,8,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,12,15,16,18] [18] [1,4,12,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,7,9,10,17,18,19,22] [1,2,4,5,6,8,11,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17] [17] [6] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 16 [13,17,18] [13,18] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,14,17] [1,2,6,7,8,13,15,16,18,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 3 [18,21] [18] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,15,16,18,19,22] [1,4,8,11,13,14,17,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,17,18,22] [18,22] [4,17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,16,17] [0,1,2,6,8,12,13,15,18,19,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,15,16,18] [15,16] [4,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,18,20,22] [1,5,8,11,13,14,15,16,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [19,22] [22] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,5,11,13,14,18,19] [0,2,6,7,8,9,10,15,16,17,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [7,15,18] [7,15] [18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,17] [17] [4] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,5,12,13,14,16,18,23,24] [0,2,6,8,9,10,15,17,19,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [17,19] [5] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,6,17,19,20] [0,1,2,4,5,8,9,11,14,15,16,18,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,18,20] [1,2,7,8,9,10,12,14,15,16,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,15,18] [18] [7,15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,17,18] [0,1,2,4,6,8,9,10,11,13,14,15,16,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [19,22] [19] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,17] [5] [3,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,7,10,11,13,14,15,16,17,22] [5,6,8,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20] [0,4,9,10,15,16,20] [6,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [6,18] [18] [6] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,15] [15] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,5,9,10,11,12,13,14,15,16,17,18,23,24] [6,7,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18] [4,16,18] [15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,13,14,15,17,19,22,23,24] [4,6,7,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [4,5,7,17,18,19,22] [4,18] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,14,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [15] [4,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,4,6,8,9,10,11,12,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [1,8,13,14,23,24] [5,17,19,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,16,18,23,24] [0,2,5,7,9,10,15,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [15] [4,7,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,13,14,15,17,24] [0,4,6,7,8,9,10,11,12,16,18,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,5,8,13,14,15,17,19,22,23,24] [1,8,13,14,23,24] [0,5,15,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,20,23,24] [0,2,5,7,9,10,12,15,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [4,5,7,14,16,17,18,19,22] [4,18] [5,7,14,16,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,13,14,16,17,19,22] [1,2,4,6,8,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [5,7,14,16,17,19,22] [14] [5,7,16,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,4,6,7,9,10,11,12,16,18,22] [1,2,8,13,14,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,15,16,18,19,20,21,22] [15] [6,7,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,13,14,15,17] [0,4,6,8,9,10,11,12,16,18,19,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] [1,11,12,13,14,23,24] [0,7,8,9,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,18,23,24] [0,2,5,7,8,9,10,15,17,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,7,8,9,17,19,20,21,22] [8] [0,7,9,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,8,13,14,16,18,23,24] [0,2,5,7,9,10,11,12,15,17,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [15] [0,4,6,9,10,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,5,7,13,14,15,17,19] [0,4,6,8,9,10,11,12,16,18,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [1,6,7,8,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,8,12,13,14,23,24] [6,7,11,15,16,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,8,12,13,14,23,24] [0,2,5,7,9,10,15,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,5,15,17,19,22] [0,15,22] [5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19,22] [5,7,17,19] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,15,22] [0,15] [22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,16,18,20,21] [4,16,18] [20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [5,17,19,21,22] [5,17,19] [21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,7,19] [3,17,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,17,22] [17] [3,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [5,7,17,19] [3,10,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,16,18,20,21] [4,6,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,7,9,17,19,20,21,22] [0,7,9,21,22] [17,19,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,16,18,20,21] [20] [4,16,18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,11,15,16,17,19,20,21,22] [7,11,15,16,21,22] [6,17,19,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,19,20,23,24] [0,2,4,7,8,9,10,11,12,15,16,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [7,10,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [5,7,17,19,22] [7] [5,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,14,17,19,20] [0,2,7,8,9,10,11,12,13,15,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,17,19,22] [22] [5,7,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,8,10,11,12,13,14,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [5,17,19,21,22] [22] [5,17,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,12,15,16,18,24] [24] [1,4,12,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,6,15,16,17,18,19,20] [0,8,9,10,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [3,5,7,10,14,17,19,22] [7,22] [3,5,10,14,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,4,6,9,10,16,18,20,21] [21] [0,4,6,9,10,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [17,19,20] [19] [17,20] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [5,17,19,21] [5,17] [19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,17,19] [5,17] [3,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,7,11,12,13,14,18,19,22] [5,6,8,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,19] [19] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,11,12,13,17,20,22] [4,8,16,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [5,17] [7,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [7,19] [19] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [17,20] [20] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 6 [5,17,19,21] [5,17,19] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,12,13,14,17,19,23,24] [0,2,4,7,8,9,10,15,16,18,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [5,17,19] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,16,18,21] [4,16,18] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,17,19] [5,17,19] [3] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,17,19] [5,7,19] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,9,10,16,17,18,22] [1,5,6,7,8,12,13,14,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,5,17,19] [5,19] [3,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,12,15,17,18] [0,1,5,7,10,11,13,19,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [5,17,19,22] [5,19] [17,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,13,14,17,18,24] [0,2,5,7,8,9,10,11,12,15,19,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [5,7,16,17,19,22] [5,7,19,22] [16,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,15,16,17,18] [0,2,5,6,7,9,10,12,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,17,19] [19] [3,5,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,7,9,11,12,13,14,16,17,18,22] [6,8,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,16,18,21] [21] [4,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,12,18,20,22] [1,5,8,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,17,19,20] [19] [6,17,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,19,22] [1,5,6,8,13,14,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,17,20] [20] [6,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,16,20,22] [1,5,6,8,13,14,17,18,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,16,18,20,21] [20,21] [4,7,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,11,12,15,16,18,22] [1,5,8,13,14,17,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,16,18,19,20,21,22] [6,18,20,21] [7,16,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [7,16,19,22] [7] [16,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,10,15,16,18,19] [1,6,7,8,9,13,14,17,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,7,22] [1,3,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,9,12,13,14,15,17,18,24] [5,6,7,8,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 23 [1,3,17,19] [19] [1,3,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,10,11,12,13,16,17,18] [6,8,19,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [2,5,6,7,10,15,16,18,19,20,21,22] [2,5,6,7,10,15,20,22] [16,18,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,15,20,22] [1,4,8,11,13,14,17,18,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [16,18,19,21] [16,19] [18,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,16,19,22] [1,5,6,8,11,12,13,14,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [3,5,10,14,17,19] [10] [3,5,14,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,12,13,15,17,18] [0,1,8,9,10,11,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20] [6,20] [2,4,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,12,13,14,16,17,18] [0,5,6,8,9,10,11,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [5,7,19,22] [1,3,13,17,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,9,10,11,17,18] [5,6,7,8,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 8 [1,3,13,17,24] [13] [1,3,17,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,7,14,17,19,22,24] [2,4,6,8,9,10,11,12,13,15,16,18,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,4,6,9,10,16,18,20] [6,20] [0,4,9,10,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [0,1,2,6,8,9,10,14,15,19,20,21,23] [5,7,11,12,13,17,18,22,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,17,18] [0,1,2,6,8,9,10,14,15,16,19,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [5,7,11,12,13,17,18,22,24] [7,11,12,22,24] [5,13,17,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,13,14,17,18] [0,2,7,9,10,11,12,15,16,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [5,13,17,18] [5] [13,17,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,8,11,13,14,17,18,23,24] [0,2,5,7,9,10,12,15,16,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [16,19,22] [16] [19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,19,22] [1,6,8,11,13,14,15,16,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,16,18] [4,16,18] [7] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,5,12,13,14,16,18,23,24] [0,2,6,8,9,10,15,17,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [19,22] [19] [22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,4,9,10,16,18] [0,4,9,10,16] [18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,17] [17] [6] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,4,10,11,13,14,15,17,22,24] [5,6,7,18,20,21] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 17 [0,6,7,9,10,15,16,18,19,20,21,22] [9,10,16] [0,6,7,15,18,19,20,21,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,2,3,9,10,11,12,16,17,23,24] [4,6,7,18,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 16 [0,1,2,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24] [0,1,2,8,10,11,12,13,15,21,23,24] [5,6,7,9,14,17,18,19,20,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [3,4,5,6,7,19,20,22] [0,1,2,8,10,11,12,13,15,16,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 22 [4,20] [4] [20] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 12 [4,6,15,16,18,20] [6,20] [4,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,19,22] [0,6,8,9,10,11,12,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,9,10,11,17,19,22] [9,10,11] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,7,15,16,17,18,19,22] [0,1,8,9,10,11,13,14,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [0,4,9,10,15,16,18,20,21] [0,9,10] [4,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,5,9,10,11,12,13,14,17,19] [2,4,6,7,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 9 [2,4,6,11,12,15,16,18,20] [6,18,20] [2,4,11,12,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,16,17,19,22,24] [0,6,8,9,18,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [5,6,7,9,14,17,18,19,20,22] [6,9,20] [5,7,14,17,18,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,5,7,11,13,14,17,18,19,22,24] [0,2,6,8,9,10,12,15,16,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [5,7,14,17,18,19,22] [14] [5,7,17,18,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,6,7,22] [1,2,8,9,10,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,8,15,16,18,20,21,23,24] [8,21,23,24] [2,4,6,15,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,14,15,16,18,19,22] [0,8,9,10,11,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,6,8,12,15,16,18,20,21,23,24] [6,8,20,21,23] [1,4,12,15,16,18,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,7,12,16,17,18,19,22] [0,6,8,9,10,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [0,3,5,7,9,10,17,19,22] [0,9] [3,5,7,10,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,15,16,17,18,19,22] [0,1,8,9,13,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [0,6,7,15,18,19,20,21,22] [0] [6,7,15,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,9,13,14,17,23] [2,4,5,6,7,10,15,16,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,15,18,19,20,21,22] [15] [6,7,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,8,9,10,11,12,13,14,15,16,17,23,24] [4,5,6,7,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,6,8,10,11,12,15,16,18,20,21,23,24] [6,8,20,21,23,24] [2,4,10,11,12,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,7,9,11,12,15,16,17,18,19,22] [0,6,8,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,24] [0,2,6,8,9,10,12,13,14,18,20,21,24] [1,4,5,7,11,17,19,22,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,7,19,22] [0,2,6,8,9,10,12,13,14,15,18,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [1,4,5,7,11,17,19,22,23] [1,23] [4,5,7,11,17,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,7,16,18,19,22] [1,2,6,8,12,13,14,15,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [0,2,5,6,7,9,10,15,16,18,19,20,21,22] [0,2,9,10] [5,6,7,15,16,18,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,2,3,9,10,14,23,24] [4,6,7,17,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,5,8,9,10,11,13,14,15,17,19,22,23,24] [9,10,11] [0,1,5,8,13,14,15,17,19,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,18,20] [0,1,5,7,13,14,17,19,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [0,1,8,9,10,12,20,21,23] [4,5,6,7,11,13,14,16,17,18,19,22,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,6,7,13,14,15,17,18,22] [0,1,2,8,9,10,12,20,21,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [4,5,6,7,11,13,14,16,17,18,19,22,24] [13,24] [4,5,6,7,11,14,16,17,18,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,14,15,16,18,19,22] [1,2,8,13,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [4,5,6,7,11,14,16,17,18,19,22] [11] [4,5,6,7,14,16,17,18,19,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,6,7,17,18,19,22] [1,2,8,10,11,12,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [0,2,3,4,9,10,15,18] [1,5,8,11,12,13,14,16,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,18] [1,5,7,8,11,12,13,14,17,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,11,12,13,14,16,17,19,21,22,23,24] [11,12] [1,5,8,13,14,16,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,18] [0,1,5,7,8,9,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,13,14,16,17,19,21,22,23,24] [16] [1,5,8,13,14,17,19,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,6,16,18] [0,1,5,7,12,13,14,17,19,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [2,3,4,10,15,16] [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,10,15,16,18] [0,1,5,7,9,11,12,13,14,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [0,2,3,9,10] [1,6,7,8,11,12,13,14,15,16,17,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,9,10] [1,5,7,8,11,13,14,17,19,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 21 [3,17] [17] [3] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [20,21] [6,7,18,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,7,9,10,11,12,13,14,15,18,19,22,23] [17,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [21] [4,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,6,7,8,9,10,11,13,14,16,18,20,23,24] [5,17,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [20,21] [4,7,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,8,9,10,12,13,18,24] [5,17,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [5,6,7,15,16,18,19,20,21,22] [7,19,22] [5,6,15,16,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,7,9,12,19,22,23,24] [4,5,6,15,16,17,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [5,6,15,16,18,20,21] [5] [6,15,16,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,7,8,13,14,19,23,24] [2,4,6,9,10,11,12,15,16,17,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [6,15,16,18,20,21] [15] [6,16,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,7,8,11,12,14,15,22] [4,5,6,17,18,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [6,16,18,20,21] [16] [6,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,10,12,13,14,16] [4,5,6,17,18,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] [1,7,8,11,12,13,14,23,24] [0,9,17,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,7,8,11,12,13,14,16,18,23,24] [5,6,17,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [1,6,7,8,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,7,8,12,13,14,19] [6,11,15,16,17,20,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,7,8,9,10,12,13,14,19] [5,6,17,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,11,15,16,17,20,21,22,23,24] [15,16,23] [6,11,17,20,21,22,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,9,13,14,15,16,23] [5,6,17,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19,22] [19] [5,7,17,22] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 5 [4,7,15,16,18] [7,15,16,18] [4] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,12,15,16,17,18,22] [1,6,8,11,13,14,19,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,16,17,22] [1,6,8,13,14,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,22] [7,22] [5,17] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 5 [4,7,15,16,18] [4,15,18] [7,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,15,16,18,20] [4,16,18] [15,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [15,20] [15] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,17,19] [3,7,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,15,17,19,22,23,24] [1,5,8,13,14,17,19,23,24] [0,15,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [7,22] [7] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,15,22] [0,15] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [7,16] [16] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,10,15,16,17] [1,6,8,9,13,14,19,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [0,4,6,9,10,15,16,18,21] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,9,17,19,20,21,22] [0,9,19,22] [17,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,11,17,20,21,22,24] [11,22] [6,17,20,21,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,19,22] [1,5,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,13,14,15,17,19,22,23,24] [0,15,22] [1,5,8,13,14,17,19,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [17,20,21] [21] [17,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18,20] [20] [4,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,12,15,16,18,24] [24] [1,4,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,5,11,12,13,14,15,16,17,18,19] [0,8,9,10,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [22] [1,5,8,13,14,17,19,21,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [17,20] [20] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17] [5] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,16,17,18] [0,1,5,6,8,10,11,13,14,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [5,7,10,19,22] [3,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,15,17,18] [0,1,5,7,10,11,13,19,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [5,7,17,18,19,22] [5,7,19,22] [17,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,11,13,14,17,18,23,24] [0,2,5,7,9,10,12,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [6,18,20,21] [6,20] [18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,15,20,22] [1,4,8,11,13,14,17,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,7,18,19,22] [6,18] [7,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [7,19,22] [7] [19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,10,15,16,18,19] [1,6,7,8,9,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,7,11,17,19,22] [5,7,11,19] [4,17,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,13,14,17,18,24] [0,2,5,7,8,9,10,11,12,15,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17,20,21,24] [24] [6,17,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,24] [0,2,5,6,8,9,10,15,16,17,18,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17,20,21] [20] [6,17,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,16,20,22] [1,5,6,8,13,14,17,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,7,22] [1,3,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,9,12,13,14,15,17,18,24] [5,6,7,8,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,17,19] [19] [1,3,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,10,11,12,13,16,17,18] [6,8,19,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [19] [3,5,7,17,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,7,9,11,12,13,14,16,17,18,22] [6,8,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20] [6,20] [2,4,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,12,13,14,16,17,18] [0,5,6,8,9,10,11,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [5,7,19,22] [1,3,13,17,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,4,9,10,11,17,18] [5,6,7,8,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [4,5,6,7,14,16,17,18,19,22] [5,6,7,19,22] [4,14,16,17,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,15,16,17,18] [0,2,5,6,7,9,10,12,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,12,15,16,18] [18] [1,4,12,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,7,9,10,17,18,19,22] [1,2,4,5,6,8,11,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,9,10] [3,5,7,14,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,13,15,17,18] [0,1,8,9,10,11,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,13,17,24] [13] [1,3,17,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,5,7,14,17,19,22,24] [2,4,6,8,9,10,11,12,13,15,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [3,5,7,14,17,19,22] [5] [3,7,14,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,11,12,15,17,19,22] [1,4,5,6,8,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [18,21] [18] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 4 [6,17,21] [17,21] [6] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,15,16,18,19,22] [1,4,8,11,13,14,17,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,15,16,18] [18] [4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,17,18,19] [0,1,2,4,6,8,9,13,14,15,16,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [4,15,16,18] [18] [4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,17,18,19,22] [1,2,4,6,8,13,14,15,16,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [1,5,8,13,14,17,19,23,24] [1,8,13,14,23,24] [5,17,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,6,8,12,13,14,18,20,23,24] [0,2,4,5,7,9,10,15,16,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,5,7,17,22] [7,22] [3,5,17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 11 [2,4,15,16,18] [18] [2,4,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,17,18,19,22] [1,2,4,6,8,12,13,14,15,16,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,23,24] [1,8,13,14,23,24] [5,17,19,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,6,8,13,14,18,23,24] [0,2,4,5,7,9,10,11,12,15,16,19,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [4,7,15,16,18] [18] [4,7,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,17,18] [0,1,2,4,6,8,9,10,11,13,14,15,16,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [19] [5,17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,6,13,14,18,19,20] [0,2,4,5,7,8,9,10,11,12,15,16,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [4,14,16,17,18] [14] [4,16,17,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,6,17,20] [0,1,2,7,9,13,14,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 1 [3,7,14,17,19,22] [7,22] [3,14,17,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 0 [2,4,10,11,12,15,16,18] [18] [2,4,10,11,12,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,17,18,19,22] [1,2,4,6,8,10,11,13,14,15,16,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [21] [0,4,6,9,10,15,16,18,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20] [18] [0,4,6,9,10,15,16,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [19,22] [22] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,20] [0,4,9,10,15,16,20] [6] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 5 [4,7,15,16] [4,15,16] [7] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,1,3,4,5,9,10,11,12,13,14,15,16,17,18,23,24] [6,7,19,20,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 19 [4,15,16] [4,16] [15] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,13,14,15,17,19,22,23,24] [4,6,7,16,18,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [4,7,15,16] [4,7,15] [16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,17,22] [4,22] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,16,17] [0,1,2,4,6,7,9,10,13,14,15,18,19,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,12,13,14,16,18,23,24] [0,2,6,8,9,10,15,17,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17,21] [21] [6,17] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [1,5,8,13,14,17,19,23,24] [1,5,13,14,17,19,23,24] [8] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,19,20,23,24] [0,2,4,7,8,9,10,11,12,15,16,21,22] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17] [17] [6] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 16 [17,18] [18] [17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,17] [0,1,2,5,7,10,11,14,15,16,18,19,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,17,22] [22] [4,17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,16,17] [0,1,2,6,8,12,13,15,18,19,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,15,16,18] [15,16] [4,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,18,20,22] [1,5,8,11,13,14,15,16,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [19,22] [22] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,5,11,13,14,18,19] [0,2,6,7,8,9,10,15,16,17,20,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [4,7,15,16,18] [4,7,15] [16,18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,17] [17] [4] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,5,12,13,14,16,18,23,24] [0,2,6,8,9,10,15,17,19,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [16,18] [16] [18] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,16,17] [0,1,2,4,6,7,9,10,13,14,15,18,19,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 1 [3,7,14,17,19,22] [7,19,22] [3,14,17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,14,15,16,17,18] [0,1,7,12,19,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [1,5,8,13,14,17,19,23,24] [1,8,13,14,23,24] [5,17,19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,20,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [17,19] [5] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,6,17,19,20] [0,1,2,4,5,8,9,11,14,15,16,18,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,18,20] [1,2,7,8,9,10,12,14,15,16,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18] [18] [4,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,17,18,19] [0,1,2,4,6,8,9,13,14,15,16,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [4,15,16,18] [18] [4,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,17,18,19,22] [1,2,4,6,8,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,15,16,18] [18] [2,4,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,17,18,19,22] [1,2,4,6,8,12,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18] [18] [4,7,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,17,18] [0,1,2,4,6,8,9,10,11,13,14,15,16,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,10,11,12,15,16,18] [18] [2,4,10,11,12,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,17,18,19,22] [1,2,4,6,8,10,11,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [18] [0,4,6,9,10,15,16,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [19,22] [22] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,20,21] [0,4,9,10,15,16,20,21] [6] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [4,7,15,16] [4,15,16] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,4,5,9,10,11,12,13,14,15,16,17,18,23,24] [6,7,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,15,16] [4,16] [15] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,13,14,15,17,19,22,23,24] [4,6,7,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16] [4,7,15] [16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,17,22] [4,22] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,16,17] [0,1,2,4,6,7,9,10,13,14,15,18,19,20,21,22,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,5,12,13,14,16,18,23,24] [0,2,6,8,9,10,15,17,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [5,7,17,18,19,22] [7,19,22] [5,17,18] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [1,5,8,13,14,17,23,24] [19,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,6,8,11,13,14,17,18,23,24] [0,2,7,9,10,12,15,16,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,13,14,15,17,19,22,23,24] [1,8,13,14,23,24] [0,5,15,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,20,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,5,15,17,19,22] [5,17] [0,15,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,17,18,20] [0,1,2,7,11,12,13,14,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] [1,8,11,13,14,17,23,24] [0,7,9,12,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,11,13,14,17,18,23,24] [0,2,5,7,9,10,12,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [1,6,7,8,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,11,12,13,14,17] [6,7,8,15,16,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,17] [0,2,5,7,9,10,15,16,18,19,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,15,19,22] [0,15,22] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [5,7,17,19,22] [5,7,17,19] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,15,22] [0,15] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [19,21,22] [19] [21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [4,16,18] [15,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [15,20,21] [15] [20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,7,19] [3,17,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,17,22] [17] [3,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [5,7,17,19] [3,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4,6,15,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [7,19,22] [7,22] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,6,13,14,18,19,20] [0,2,7,9,10,12,15,16,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,7,9,12,19,20,21,22] [0,7,9,21,22] [12,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [12,19,20] [12] [19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,17,19,20] [0,1,2,4,7,8,9,10,11,12,15,16,18,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19,22] [7,22] [5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [19,21,22] [22] [19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [19,20] [20] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [4,15,16,18,21] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [1,6,7,8,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,11,12,13,14,24] [6,7,8,15,16,17,19,20,21,22,23] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,24] [0,2,5,6,8,9,10,15,16,17,18,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,8,15,16,17,19,20,21,22,23] [23] [6,7,8,15,16,17,19,20,21,22] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,13,14,23,24] [0,2,5,6,8,9,10,11,12,15,16,17,18,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [4,15,16,18] [4] [15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 16 [5,17,18] [18] [5,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,17,19,22] [1,2,6,8,13,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [15,16] [4,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,15,16,17,19] [0,4,6,8,9,10,11,12,18,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [15,16] [4,7,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,13,15,16,17,24] [0,4,6,8,9,10,11,12,18,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [1,8,13,14,23,24] [5,17,19,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,13,14,15,17,19,22,23,24] [1,8,13,14,23,24] [0,5,15,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,20,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [4,5,6,7,14,16,17,18,19,22] [6,18] [4,5,7,14,16,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,12,17,19,22] [1,2,6,8,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [4,5,7,14,16,17,19,22] [14] [4,5,7,16,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,6,7,9,10,11,12,16,18,22] [1,2,8,13,14,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [16] [0,4,6,9,10,15,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,7,13,14,16,17,19] [0,4,6,8,9,10,11,12,18,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,15,18,20,21] [15] [0,4,6,9,10,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,7,13,14,15,17,19] [0,4,6,8,9,10,11,12,16,18,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] [1,8,13,14,23,24] [0,7,9,11,12,17,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,13,14,18,23,24] [0,2,5,6,7,9,10,11,12,15,16,17,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,7,9,11,12,17,19,20,21,22] [11] [0,7,9,12,17,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,18,23,24] [0,2,5,6,7,8,9,10,12,15,16,17,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,5,15,17,19,22] [0,15,22] [5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [5,7,17,19,22] [5,7,17,19] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,15,22] [0,15] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 19 [4,18,20,21] [4,18] [20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,4,5,16,17,18,19] [1,6,8,9,10,11,12,13,14,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [5,17,19,21,22] [5,17,19] [21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [4,7,18,20,21] [4,18] [7,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,7,19] [3,17,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,17,22] [17] [3,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,18,20,21] [4,6,10,18,20] [0,9,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,10,11,12,15,18,19,20] [0,1,8,13,14,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,21] [0,9] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,18,20,21] [20] [4,18,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,7,9,12,17,19,20,21,22] [0,7,9,21,22] [12,17,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [12,17,19,20] [12] [17,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,17,19,20] [0,1,2,4,7,8,9,10,11,12,15,16,18,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,7,8,15,16,17,19,20,21,22] [7,8,15,16,21,22] [6,17,19,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,19,20,23,24] [0,2,4,7,8,9,10,11,12,15,16,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [7,10,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19,22] [22] [5,7,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,8,10,11,12,13,14,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [5,17,19,21,22] [22] [5,17,19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,7,11,17,19,22] [7,11] [4,5,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,14,17,19,20] [0,2,7,8,9,10,11,12,13,15,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,12,15,16,18,24] [24] [1,4,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,15,16,17,18,19,20] [0,8,9,10,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,18,20,21] [21] [0,4,6,9,10,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,7,22] [3,5,9,10,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [4,18,21] [21] [4,18] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 24 [3,5,17,19] [5,17,19] [3] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [5,7,17,19] [5,17,19] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,12,18,20,22] [1,5,8,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [5,17,19,21] [5,17,19] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,7,17,19] [7] [5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [17,19,20] [20] [17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17,19,20] [20] [6,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,16,20,22] [1,5,6,8,13,14,17,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20] [6,20] [2,4,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,15,18,19] [0,6,8,9,10,11,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,18,20] [6,20] [0,4,9,10,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 3 [5,6,7,15,16,18,19,20,21,22] [7,22] [5,6,15,16,18,19,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,22] [1,5,6,8,11,12,13,14,17,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [17,19] [19] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17,19] [5,19] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,16,17,18] [0,1,5,6,8,10,11,13,14,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [5,17] [5] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,11,13,14,17,18,23,24] [0,2,5,7,9,10,12,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,17,19] [5,19] [3,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,15,17,18] [0,1,5,7,10,11,13,19,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,17,19] [19] [6,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,19,22] [1,5,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [6,7,20,21,22] [18,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,11,13,14,18,19] [0,2,6,7,8,9,10,15,16,17,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [18,19] [18] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,13,14,17,18,24] [0,2,4,5,6,8,9,10,12,15,16,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [5,17,19] [5] [17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,18,20] [1,2,7,8,9,10,12,14,15,16,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,18,20,21] [4,18,21] [7,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,6,17,19,20] [0,1,2,4,5,8,9,11,14,15,16,18,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,20] [20] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,11,12,15,16,18,22] [1,5,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,7,17,19,22] [7,22] [5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [4,16,18] [15,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [15,20,21] [15] [20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,17,19] [3,7,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,9,10,13,14,18,22] [5,8,17,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [4,15,18] [7,16,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,12,15,17,18] [0,1,6,7,13,14,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,7,8,15,16,17,19,20,21,22] [15,16,17] [6,7,8,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,15,16,17] [0,1,5,7,9,10,11,13,14,19,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [5,17,19] [1,8,13,14,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,12,17,18,19] [1,7,8,11,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,13,14,15,17,19,22,23,24] [15,17] [0,1,5,8,13,14,19,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,11,12,15,17,18,20] [0,1,5,7,8,9,13,14,19,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,13,14,19,22,23,24] [19] [0,1,5,8,13,14,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,10,18,19,20] [0,1,7,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] [11,12,17] [0,1,7,8,9,13,14,19,20,21,22,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,11,12,17,18] [0,1,5,6,7,8,9,13,14,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [20,21] [20] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [1,5,8,13,14,23,24] [0,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [7,22] [7] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,22] [0] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [0,4,6,9,10,15,16,18,21] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,8,11,13,14,17,19,20,22,23,24] [0,2,4,6,7,9,10,15,16,18,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 23 [1,3,5,7,17,19,22] [5,17,19] [1,3,7,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,7,11,12,13,14,15,18,22] [5,8,17,19,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 8 [1,3,5,7,13,17,19,22,24] [5,19] [1,3,7,13,17,22,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,6,7,9,10,11,12,13,14,15,16,17,18,20,22] [5,8,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 16 [5,17,18] [5,17] [18] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 6 [1,8,13,14,21,22,23,24] [1,8,13,14,23,24] [21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [1,8,13,14,23,24] [0,5,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,20,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [7,22] [7] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,5,22] [0] [5,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [5,22] [5] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,8,10,11,12,13,14,21,22,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,7,22] [7] [3,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 5 [7,16,20,21] [16] [7,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,10,15,16,17] [1,6,8,9,13,14,19,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [5,7,17,19] [3,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4,6,15,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,12,15,16,18,24] [4] [1,12,15,16,18,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,13,14,17,19,22] [1,2,6,8,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,7,8,19,20,21,22] [8] [6,7,19,20,21,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,13,14,17,23,24] [0,2,6,7,9,10,11,12,15,16,18,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20] [4] [2,6,15,16,18,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,14,17,19,22] [1,2,6,8,12,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,4,10,11,12,15,16,18] [4] [2,10,11,12,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,4,5,7,19,22] [1,2,6,8,9,11,13,14,15,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4] [0,6,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,7,13,14,17,19] [0,2,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,16,20,21] [16] [7,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 14 [7,22] [22] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,5,10,15,16,17] [1,6,8,9,13,14,19,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [3,5,15,16,17] [1,7,8,10,11,12,13,14,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,20,21] [20] [7,21] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [0,1,5,8,13,14,23,24] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,8,9,13,14,17,20,23,24] [2,4,6,7,10,11,12,15,16,18,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [7,22] [7] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,7,22] [7] [3,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,6,9,10,15,16,18,20,21] [6,10,15,16,18,21] [0,9,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,3,5,9,11,13,14,17,20,22,24] [2,4,6,7,10,12,15,16,18,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,20] [0,9] [20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,7,19,20,21,22] [7,19,21,22] [6,20] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [1,5,8,13,14,23,24] [0,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [7,22] [7] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,22] [0] [22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,15,16,17,18,19,20] [1,8,11,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 24 [3,7,22] [7] [3,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,13,15,17,18,20,22] [5,7,8,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [1,8,13,14,21,22,23,24] [1,8,13,14,23,24] [21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,13,14,17,23,24] [0,2,4,7,9,10,11,12,15,16,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [5,7,17,19] [3,10,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,12,18,20,22] [1,5,7,8,13,17,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,6,9,10,15,16,18,20,21] [6,15,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [15,16,18] [18] [15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,17,18,19,22] [1,2,4,6,8,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,6,15,16,18,20] [18] [2,6,15,16,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,17,18,19,22] [1,2,4,6,8,12,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,12,15,16,18,24] [18] [1,12,15,16,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,17,18,19,22] [1,2,4,6,8,11,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 0 [2,10,11,12,15,16,18] [18] [2,10,11,12,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,17,18,19,22] [1,2,4,6,8,10,11,13,14,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,6,9,10,15,16,18,20,21] [18] [0,6,9,10,15,16,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,20] [20] [6] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 6 [1,8,13,14,21,22,23,24] [1,8,13,14,23,24] [21,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,23,24] [0,2,4,7,9,10,15,16,20,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 11 [2,6,15,16,20] [6] [2,15,16,20] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,6,7,9,10,11,17,18,22] [1,2,4,8,14,15,16,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,6,9,10,15,16,20,21] [6] [0,9,10,15,16,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,6,7,17,19] [1,2,4,8,11,15,16,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [22] [6,7,18,19,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 6 [21,22] [22] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 14 [7,22] [7] [22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,16,17,18,22] [1,5,7,8,11,12,13,14,19,20,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 24 [3,7,22] [7] [3,22] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,13,14,15,17,18,22] [5,7,8,19,20,21,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 7 [0,9,10,15,16,20,21] [0,9,10,15,16] [20,21] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,10,12,13,16,17,18,22] [5,7,19,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 11 [2,15,16,20] [20] [2,15,16] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,13,14,17,19,20,22] [1,2,4,6,8,15,16,18,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [5,17] [3,7,10,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,14,16,19,20,22] [1,5,6,8,13,17,18,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [0,9,10,15,16,20,21] [20] [0,9,10,15,16,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [3,5,7,17,19,20] [0,2,4,6,8,9,10,14,15,16,18,21,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [5,17] [0,3,7,9,10,14,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,19,20,22] [1,5,6,8,11,12,17,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 3 [5,6,7,15,16,18,19,20,21,22] [22] [5,6,7,15,16,18,19,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,8,11,12,13,14,22,23,24] [0,2,4,5,7,9,10,15,16,18,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [7,22] [22] [7] (by decide) (by decide) ?_ ?_
        · intro hK
          refine L_lib_30858.split hK 7 [0,9,10,15,16,21] [0,9,10,15,16] [21] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [0,1,5,22,23,24] [8,13,14] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
          intro hK
          refine L_lib_30858.split hK 20 [8,13,14] [8,13] [14] (by decide) (by decide) ?_ ?_
          · intro hK
            exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
          intro hK
          exact L_lib_30858.leaf M h hK [3,4,6,14,15,18,20] [5,7,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [0,5,22] [1,8,13,14,23,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,5,7,11,17,19,22] [5,7,11,19,22] [4,17] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,16,18,20,23,24] [0,2,5,7,9,10,11,12,15,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 15 [4,17] [17] [4] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,20,23,24] [0,2,5,7,9,10,12,15,17,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 12 [15,16] [16] [15] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,14,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 11 [2,15,16] [16] [2,15] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 10 [1,12,15,16,24] [16] [1,12,15,24] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,14,16,17,19,22] [1,2,4,6,8,11,13,15,18,20,21,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 17 [6,7,18,19,20,21] [6,20] [7,18,19,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,6,8,11,13,14,17,20,22,23,24] [0,2,4,5,7,9,10,12,15,16,18,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 2 [4,5,6,7,14,16,17,18,19,22] [4,6,14,16,18] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,15,17,19,22] [1,2,4,6,8,14,16,18,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [7,22] [22] [7] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 7 [0,6,9,10,15,16,20,21] [0,9,10,15,16] [6,20,21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 7 [6,20,21] [6,20] [21] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [0,1,5,22,23,24] [8,13,14] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,1,2,3,4,5,6,9,10,11,12,15,16,20,22,23,24] [7,19,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [8,13,14] [8,13] [14] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,13,15,16,17,19,20] [7,21] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [3,4,6,14,15,18,20] [5,7,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [22] [6,7,18,19,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,9,10,11,12,17,22] [1,4,5,7,8,13,14,15,16,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [0,1,5,8,13,14,22,23,24] [0,5,22] [1,8,13,14,23,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,9,10,11,12,17,20,22] [1,7,8,13,14,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,7,11,17,19,22] [5,7,11,19,22] [4,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,16,18,20,23,24] [0,2,5,7,9,10,11,12,15,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,17] [17] [4] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,20,23,24] [0,2,5,7,9,10,12,15,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 12 [15,16] [16] [15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,14,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,12,15,16,24] [16] [1,12,15,24] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,14,16,17,19,22] [1,2,4,6,8,11,13,15,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,6,15,16,20] [16] [2,6,15,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,16,17,19,22] [1,2,4,6,8,13,15,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [4,5,6,7,14,16,17,18,19,22] [4,6,14,16,18] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,15,17,19,22] [1,2,4,6,8,14,16,18,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,15,16,18,20,21] [21] [4,15,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,12,18,20,22] [1,5,8,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 3 [5,6,7,15,16,18,19,20,21,22] [7,22] [5,6,15,16,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,22] [1,5,6,8,11,12,13,14,17,18,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [0,1,5,8,13,14,15,17,19,22,23,24] [0,15,22] [1,5,8,13,14,17,19,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,15,16,18,20,22] [1,5,7,8,11,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,15,16,18,20] [20] [4,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,12,13,14,17,19,20,23,24] [0,2,4,6,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,12,15,16,18,24] [24] [1,4,12,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,2,3,4,5,11,12,13,14,15,16,17,18,19] [0,8,9,10,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,22,23,24] [22] [1,5,8,13,14,17,19,21,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,7,8,15,16,17,19,20,21,22] [7,15,16,20,22] [6,8,17,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,16,20,22] [1,5,6,8,13,14,17,18,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [0,1,7,8,9,11,12,13,14,17,19,20,21,22,23,24] [0,7,9,21,22] [1,8,11,12,13,14,17,19,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,13,14,17,19,20,23,24] [0,2,4,7,9,10,15,16,18,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [1,8,11,12,13,14,17,19,20,23,24] [12] [1,8,11,13,14,17,19,20,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,12,16,18] [1,5,6,8,9,10,11,13,14,17,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [1,8,11,13,14,17,19,20,23,24] [20] [1,8,11,13,14,17,19,23,24] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,15,18,20,22] [1,5,6,8,11,12,13,14,17,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [5,17,18] [5] [17,18] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 18 [1,8,11,13,14,17,19,23,24] [1,8,11,13,14,17,23,24] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,11,13,14,17,18,23,24] [0,2,5,7,9,10,12,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [1,5,8,13,14,17,19,23,24] [1,5,8,13,14,17,23,24] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 16 [17,18] [17] [18] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 19 [4,15,16,18] [15,16] [4,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,18,20,22] [1,5,8,11,13,14,15,16,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [6,7,20,21,22] [18,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,5,11,13,14,18,19] [0,2,6,7,8,9,10,15,16,17,20,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [1,5,8,13,14,17,19,23,24] [1,8,13,14,23,24] [5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,20,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [6,8,17,19,21] [8,21] [6,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,18,19,20,24] [0,2,4,8,9,10,11,12,15,16,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [1,8,11,13,14,17,19,23,24] [1,8,13,14,23,24] [11,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,17,19,20] [1,2,4,7,8,12,13,14,15,16,18,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [11,17,19] [11] [17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,17,19,20] [0,1,2,4,7,8,9,10,11,12,15,16,18,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [7,10,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,6,12,16,17,18,19,20] [0,1,7,9,10,11,13,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,23,24] [1,8,13,14,23,24] [5,17,19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,13,14,18,23,24] [0,2,5,7,9,10,11,12,15,16,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20] [6,20] [2,4,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,15,18,19] [0,6,8,9,10,11,20,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,7,11,17,19,22] [7,11] [4,5,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,14,17,19,20] [0,2,7,8,9,10,11,12,13,15,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,4,12,15,16,18] [18] [1,4,12,15,16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,3,7,9,10,17,18,19,22] [1,2,4,5,6,8,11,15,16,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [6,20,21] [0,4,9,10,15,16,18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,7,22] [3,5,9,10,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [18,19] [18] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 18 [17,19] [17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,13,14,17,18,24] [0,2,4,5,6,8,9,10,12,15,16,20,21] (by decide)
        intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17,19] [5] [17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,7,9,10,15,17,19,22] [1,4,5,6,8,13,14,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [5,17,19] [5] [17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,4,5,6,18,20] [1,2,7,8,9,10,12,14,15,16,17,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [4,15,16,18,21] [7,20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,6,17,19,20] [0,1,2,4,5,8,9,11,14,15,16,18,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [7,20] [7] [20] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [17,19] [17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,11,12,15,16,18,22] [1,5,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [17,19] [17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,16,17,18] [0,1,5,6,8,10,11,13,14,19,20,21,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [4,15,16,18] [4] [15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,17,19] [0,2,6,7,8,9,10,11,12,13,14,15,16,18,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,8,17,19,21] [8,17] [6,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,8,13,14,17,23,24] [0,2,6,7,9,10,11,12,15,16,18,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,5,7,10,17,19,22] [7,22] [3,5,10,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,10,12,14,15,16,17,18,19] [0,1,7,13,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,4,12,15,16,18] [4] [1,12,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,13,14,17,19,22] [1,2,6,8,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,4,6,15,16,18,20] [4] [2,6,15,16,18,20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,4,5,7,9,10,11,14,17,19,22] [1,2,6,8,12,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,4,10,11,12,15,16,18] [4] [2,10,11,12,15,16,18] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,4,5,7,19,22] [1,2,6,8,9,11,13,14,15,16,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4] [0,6,9,10,15,16,18,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,5,7,13,14,17,19] [0,2,6,8,9,10,11,12,15,16,18,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 4 [6,19,21] [19,21] [6] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 20 [1,5,8,13,14,17,19,23,24] [1,5,8,13,14,17,23,24] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,11,12,13,14,17,18,20,23,24] [0,2,4,7,9,10,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 4 [19,21] [21] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,13,14,17,18,19,20,24] [0,2,4,8,9,10,11,12,15,16,21,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,19,22] [1,5,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 19 [15,16,18] [15,16] [18] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,11,12,17,18,20,22] [1,4,8,13,14,15,16,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,23,24] [1,5,8,13,14,17,23,24] [19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,13,14,17,23,24] [0,2,4,7,9,10,11,12,15,16,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [4,7,15,18,20] [16,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,17,18,20,22] [1,6,8,13,14,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [16,21] [16] [21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,10,15,16,17] [1,6,8,9,13,14,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [1,8,11,13,14,17,19,23,24] [1,8,13,14,19,23,24] [11,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,11,12,17,18] [0,1,5,6,7,8,9,13,14,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [15,16,18] [18] [15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,17,18,19] [0,1,2,4,6,8,9,13,14,15,16,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 12 [15,16,18] [18] [15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,11,12,17,18,19,22] [1,2,4,6,8,13,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 11 [2,6,15,16,18,20] [6,18,20] [2,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,15,16,17,19] [0,4,6,8,9,10,11,18,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,5,10,17,19] [10] [3,5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,12,15,16,19] [0,1,8,10,11,13,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 10 [1,12,15,16,18] [18] [1,12,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,9,10,17,18,19,22] [1,2,4,6,8,11,13,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [4,5,6,7,14,16,17,18,19,22] [4,6,7,18,22] [5,14,16,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,8,13,14,15,16,17,19,23,24] [0,2,4,6,7,9,10,11,12,18,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [5,14,16,17,19] [14] [5,16,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,15,16,17,19] [0,1,2,7,9,10,11,14,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 9 [2,4,11,12,15,16] [4] [2,11,12,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,10,11,12,13,14,15,16,17,19] [0,4,6,7,8,9,18,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 0 [2,10,11,12,15,16,18] [18] [2,10,11,12,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,3,5,7,17,18,19,22] [1,2,4,6,8,10,11,13,14,15,16,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,15,16,18,20,21] [18] [4,7,15,16,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,17,18] [0,1,2,4,6,8,9,10,11,13,14,15,16,20,21,22,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,6,9,10,15,16,18,20,21] [18] [0,6,9,10,15,16,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,7,14,17,18,19] [0,2,4,6,8,9,10,11,12,13,15,16,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 19 [15,16] [15] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 12 [15,16] [16] [15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,4,6,8,9,10,11,12,16,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 11 [2,15,16] [16] [2,15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,12,13,14,15,17,19] [0,4,6,7,8,9,10,11,16,18,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [5,16,17,19] [16] [5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,14,15,17,19] [1,2,4,6,7,8,9,10,11,13,16,18,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [1,8,11,13,14,17,19,23,24] [1,8,13,14,23,24] [11,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,8,12,13,14,16,18,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [11,17,19] [11] [17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,18] [0,2,5,7,9,10,17,19,20,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 20 [1,5,8,13,14,17,19,23,24] [1,8,13,14,23,24] [5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,12,13,14,15,18,20,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 10 [1,12,15,16] [16] [1,12,15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,2,3,5,14,15,17,19] [0,4,6,7,8,9,10,16,18,21,22,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 7 [0,6,9,10,15,16,20,21] [6,16,20,21] [0,9,10,15] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,2,3,5,9,10,13,14,15,17,19,22,23,24] [4,6,7,16,18,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,23,24] [1,8,13,14,23,24] [5,17,19,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,23,24] [0,2,5,7,9,10,17,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,7,11,17,19,22] [7,11] [4,5,17,19,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,14,17,19,20] [0,2,7,8,9,10,11,12,13,15,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [22] [6,7,18,19,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,7,22] [3,5,9,10,14,17,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 18 [17,19] [19] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
        intro hK
        refine L_lib_30858.split hK 14 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
        · intro hK
          exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
        intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17,19] [5,19] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,16,17,18] [0,1,5,6,8,10,11,13,14,19,20,21,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 2 [5,17,19] [5,19] [17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,15,16,17,18] [0,2,5,6,7,9,10,12,19,20,21,22,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 13 [3,5,17,19] [5,19] [3,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,12,15,17,18] [0,1,5,7,10,11,13,19,20,21,22,23] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [6,7,18,19,20,21] [6,18,20,21] [7,19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 17 [7,19] [7] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [2,3,4,5,10,15,16,18,19] [1,6,7,8,9,13,14,17,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 24 [3,5,17,19] [19] [3,5,17] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,1,3,4,7,9,11,12,13,14,16,17,18,22] [6,8,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 15 [4,5,17,19,22] [5,19] [4,17,22] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,4,13,14,17,18,24] [0,2,5,7,8,9,10,11,12,15,19,21] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [4,7,15,16,20,21] [4,7,15] [16,20,21] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
      intro hK
      refine L_lib_30858.split hK 5 [16,20,21] [20,21] [16] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,11,12,15,16,18,22] [1,5,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [3,4,5,13,14,16] [0,2,6,7,9,10,17,18,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [4,5,7,11,17,19,22] [7,11,22] [4,5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,16,17,18,19] [0,1,2,7,8,10,11,13,15,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [4,5,17,19] [4] [5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,13,14,16,17,19] [1,2,4,6,8,12,15,18,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [1,8,11,13,14,17,19,23,24] [1,11,13,14,23,24] [8,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,11,12,13,14,18,23,24] [0,2,5,7,8,9,10,15,17,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [8,17,19] [8] [17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,8,13,14,16,18,23,24] [0,2,5,7,9,10,11,12,15,17,19,20,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 20 [1,5,8,13,14,17,19,23,24] [1,8,13,14,23,24] [5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,18,20,23,24] [0,2,5,7,9,10,12,15,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [7,22] [3,5,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,5,6,9,10,12,14,17,19,20] [7,8,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 6 [1,5,8,13,14,17,19,21,23,24] [1,8,13,14,23,24] [5,17,19,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,6,8,11,13,14,16,18,23,24] [0,2,5,7,9,10,15,17,19,21,22] (by decide)
    intro hK
    refine L_lib_30858.split hK 7 [0,6,9,10,15,16,20,21] [6,20,21] [0,9,10,15,16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,9,10,16,17,18,19] [6,7,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,18,19,20,21,22] [22] [6,7,18,19,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,8,12,13,14,17,22,23,24] [0,2,4,5,7,9,10,15,16,19,20,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,7,22] [3,5,9,10,14,17,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [3,5,6,15,16,17,18,19,20] [0,1,7,11,12,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 18 [17,19] [19] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      refine L_lib_30858.split hK 20 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,20,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
      intro hK
      refine L_lib_30858.split hK 14 [5,17,19] [5,17] [19] (by decide) (by decide) ?_ ?_
      · intro hK
        exact L_lib_30858.leaf M h hK [0,2,3,4,7,9,10,11,12,15,18,19,22] [1,5,6,8,13,14,17,20,21,23,24] (by decide)
      intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,5,6,7,9,10,12,17,20,22] [1,4,8,13,14,15,16,18,19,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 14 [5,17,19] [5,19] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,12,16,17,18] [0,1,5,6,8,10,11,13,14,19,20,21,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 15 [5,17,19] [5,19] [17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,13,14,17,18,24] [0,2,5,7,8,9,10,11,12,15,19,21] (by decide)
    intro hK
    refine L_lib_30858.split hK 13 [3,5,17,19] [5,19] [3,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,12,15,17,18] [0,1,5,7,10,11,13,19,20,21,22,23] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [6,7,18,19,20,21] [6,18,20,21] [7,19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,11,12,15,16,19,22] [1,6,8,13,14,17,18,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 17 [7,19] [7] [19] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [2,3,4,5,10,15,16,18,19] [1,6,7,8,9,13,14,17,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 2 [5,16,17,19] [5,19] [16,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,4,11,13,14,15,16,17,18] [0,2,5,6,7,9,10,12,19,20,21,22,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 24 [3,5,17,19] [19] [3,5,17] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,1,3,4,7,9,11,12,13,14,16,17,18,22] [6,8,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [4,7,15,16,20,21] [4,7,15] [16,20,21] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,5,7,9,10,12,15,22] [1,6,8,13,14,17,18,19,20,21,23,24] (by decide)
    intro hK
    refine L_lib_30858.split hK 5 [16,20,21] [20,21] [16] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [0,2,3,4,6,7,9,10,11,12,15,16,18,22] [1,5,8,13,14,17,20,21,23,24] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [1,3,4,5,12,13,14,16,18,23,24] [0,2,6,8,9,10,15,17,19,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 14 [5,7,9,10,11,17,19,22] [9,10,11] [5,7,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,5,6,7,15,17,18,20,22] [0,1,8,9,10,11,12,13,14,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 19 [0,4,9,10,15,16,18,20,21] [0,10,18] [4,9,15,16,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,2,3,5,8,10,11,12,14,17,18,19] [6,7,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 1 [0,3,5,7,9,10,14,17,19,22] [0,9] [3,5,7,10,14,17,19,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [3,5,6,7,13,14,16,17,18,19,20,22] [0,1,8,9,11,12,21,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 18 [0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,2,4,8,9,10,11,12,14,15,16,21,23,24] [0,3,7,13,17,19,20,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [3,5,6,7,17,20,22] [1,2,4,8,9,10,11,12,14,15,16,18,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 18 [0,3,7,13,17,19,20,22] [3,13,17] [0,7,19,20,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,2,3,4,8,9,11,12,13,14,17,18,23,24] [5,6,7,19,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 6 [0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24] [0,2,3,5,8,9,10,11,12,13,14,17,18,19] [1,4,15,16,21,22,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,5,6,8,9,10,11,12,13,14,17,18,19] [7,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 6 [1,4,15,16,21,22,23,24] [4,15,16,21,24] [1,22,23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,7,13,14,17,19,20,22] [0,2,4,6,8,9,10,11,12,15,16,18,21,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24] [1,2,8,10,12,13,15,16,21,23,24] [0,3,6,7,9,11,14,17,19,20,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [3,5,6,7,17,20,22] [1,2,4,8,10,12,13,15,16,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 4 [0,3,6,7,9,11,14,17,19,20,22] [0,3,9] [6,7,11,14,17,19,20,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,4,9,10] [1,5,7,8,11,13,14,17,19,21,22,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 4 [6,7,11,14,17,19,20,22] [14] [6,7,11,17,19,20,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [1,2,3,4,8,10,12,14,23,24] [5,6,7,17,18,19,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 20 [0,1,5,8,9,10,11,13,14,15,17,19,22,23,24] [9,10,11] [0,1,5,8,13,14,15,17,19,22,23,24] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,4,6,9,10,11,12,18,20] [0,1,5,7,13,14,17,19,21,22,23] (by decide)
  intro hK
  refine L_lib_30858.split hK 2 [0,1,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24] [1,8,9,11,12,13,21,23,24] [0,4,5,6,7,10,14,16,17,18,19,20,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [3,5,6,7,15,17,20,22] [1,2,8,9,11,12,13,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 6 [1,22,23] [1,23] [22] (by decide) (by decide) ?_ ?_
  · intro hK
    refine L_lib_30858.split hK 18 [0,7,19,20,22] [0,7,19,22] [20] (by decide) (by decide) ?_ ?_
    · intro hK
      exact L_lib_30858.leaf M h hK [1,3,5,6,8,12,13,14,17,23,24] [0,2,4,7,9,10,15,16,18,19,21,22] (by decide)
    intro hK
    exact L_lib_30858.leaf M h hK [1,3,5,6,12,13,14,17,19,23,24] [0,2,4,7,8,9,10,15,16,18,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 14 [5,7,17,19,22] [5,7,17,19] [22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,4,6,9,10,18,22] [1,5,7,8,11,12,13,14,17,19,20,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 24 [3,5,7,17,19,22] [5,7,17,19] [3,22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,9,10,11,12,16,18,22] [5,7,8,17,19,21,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 19 [4,9,15,16,20,21] [4,9,16] [15,20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,4,5,9,10,16,17,18,19] [1,7,8,12,13,14,20,21,22,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 19 [15,20,21] [15] [20,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,5,15,17,19] [0,1,6,7,8,9,10,11,12,13,14,20,21,22] (by decide)
  intro hK
  refine L_lib_30858.split hK 7 [0,4,6,9,10,15,16,18,20,21] [4,6,15,16,18,20] [0,9,10,21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [2,3,4,6,7,15,16,18,19,20] [0,1,8,10,11,12,13,14,21,22,23,24] (by decide)
  intro hK
  refine L_lib_30858.split hK 7 [0,9,10,21] [0,9,10] [21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_30858.leaf M h hK [0,2,3,5,7,9,10,11,12,15,16,17,19] [1,4,6,8,13,14,18,20,21,22,23,24] (by decide)
  intro hK
  exact L_lib_30858.leaf M h hK [0,1,2,3,4,6,10,12,13,16,17,18,22] [5,7,19,20,21] (by decide)
