import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31128

def Nl : List (List ℕ) := [[3, 4], [5, 6], [27, 28], [1, 2, 4], [1, 2], [2, 6, 7], [0, 7, 8], [2, 8, 9], [0, 9, 10], [2, 10, 11], [0, 11, 12], [2, 12, 13], [0, 13, 14], [2, 14, 15], [0, 15, 16], [2, 16, 17], [0, 17, 18], [2, 18, 19], [0, 19, 20], [2, 20, 21], [0, 21, 22], [2, 22, 23], [0, 23, 24], [2, 24, 25], [0, 25, 26], [0, 2, 26], [0, 2], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 34 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 34) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 34 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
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

def Y0 (v : ℕ) : List ℕ := (List.range 34).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 34).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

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
  X.all (fun v => (decide (v < 34) && (Nl.getD v []).any (fun w => X.contains w)) ||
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
  A.contains 15 && B.contains 25 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 25 ∧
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
  have hp : ∀ i, f^[i] 15 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 25 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 15, fun i => g^[i] 25, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_31128

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_31128 : (
  let N : List (List ℕ) := [[3, 4], [5, 6], [27, 28], [1, 2, 4], [1, 2], [2, 6, 7], [0, 7, 8], [2, 8, 9], [0, 9, 10], [2, 10, 11], [0, 11, 12], [2, 12, 13], [0, 13, 14], [2, 14, 15], [0, 15, 16], [2, 16, 17], [0, 17, 18], [2, 18, 19], [0, 19, 20], [2, 20, 21], [0, 21, 22], [2, 22, 23], [0, 23, 24], [2, 24, 25], [0, 25, 26], [0, 2, 26], [0, 2], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [0, 1, 33], [0, 1]]
  ∀ M : List (List ℕ), M.length = 34 →
    (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 25 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M hlen h
  have hK := L_lib_31128.init M h
  refine L_lib_31128.split hK 4 [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] [0, 3, 6, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 28, 30, 32] [5, 7, 9, 12, 21, 25, 26, 27, 29, 31, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31128.leaf M h hK [0, 3, 4, 6, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 28, 30, 32] [1, 2, 5, 25, 27, 29, 31, 33] (by decide)
  intro hK
  refine L_lib_31128.split hK 4 [5, 7, 9, 12, 21, 25, 26, 27, 29, 31, 33] [9, 12, 25, 26, 31] [5, 7, 21, 27, 29, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31128.leaf M h hK [1, 2, 3, 6, 7, 15, 16, 17, 18, 20, 22, 23, 27, 28, 30, 33] [0, 4, 8, 9, 11, 12, 25, 26, 31] (by decide)
  intro hK
  refine L_lib_31128.split hK 4 [5, 7, 21, 27, 29, 33] [21, 27, 29, 33] [5, 7] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31128.leaf M h hK [0, 4, 10, 12, 13, 15, 17, 18, 19, 21, 22, 24, 27, 29, 30, 32, 33] [1, 2, 3, 5, 8, 9, 11, 25, 26, 28] (by decide)
  intro hK
  refine L_lib_31128.split hK 4 [5, 7] [7] [5] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31128.leaf M h hK [0, 4, 7, 8, 15, 17, 19, 20, 24] [1, 2, 3, 5, 25, 27, 28, 29, 30, 33] (by decide)
  intro hK
  refine L_lib_31128.split hK 26 [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33] [1, 4, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 22, 24, 27, 29, 31, 33] [3, 6, 10, 12, 14, 16, 18, 20, 23, 25, 28, 30, 32] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31128.leaf M h hK [1, 4, 5, 7, 8, 9, 11, 13, 15, 17, 19, 21, 22, 24, 26, 27, 29, 31, 33] [0, 2, 3, 6, 10, 14, 16, 18, 25, 28, 30, 32] (by decide)
  intro hK
  refine L_lib_31128.split hK 26 [3, 6, 10, 12, 14, 16, 18, 20, 23, 25, 28, 30, 32] [10, 12, 14, 16, 18, 23, 25, 30, 32] [3, 6, 20, 28] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31128.leaf M h hK [0, 2, 3, 8, 15, 17, 20, 22, 27, 29, 31, 33] [1, 4, 5, 7, 9, 10, 12, 13, 14, 16, 18, 19, 21, 23, 25, 26, 30, 32] (by decide)
  intro hK
  refine L_lib_31128.split hK 26 [3, 6, 20, 28] [6, 20] [3, 28] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31128.leaf M h hK [1, 2, 3, 5, 15, 17, 19, 28, 32, 33] [6, 8, 9, 11, 13, 14, 16, 18, 20, 21, 22, 23, 25, 26] (by decide)
  intro hK
  refine L_lib_31128.split hK 26 [3, 28] [28] [3] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31128.leaf M h hK [0, 2, 3, 4, 13, 15, 18, 20, 27, 33] [1, 5, 7, 9, 10, 12, 14, 16, 17, 19, 21, 22, 24, 25, 26, 28, 31, 32] (by decide)
  intro hK
  exact L_lib_31128.leaf M h hK [0, 2, 4, 6, 15, 17, 20, 23, 27, 29, 30, 32, 33] [1, 3, 5, 7, 9, 11, 12, 14, 16, 18, 19, 21, 22, 24, 25, 26] (by decide)
