import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31060

def NN : List (List ℕ) := [[1, 3], [2, 25], [0, 33], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 24], [1, 2], [2, 26], [0, 27], [2, 28], [0, 29], [2, 30], [0, 31], [2, 32], [0, 2], [0, 34], [0, 1]]

def GoalP (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 27 ∧ q 0 = 33 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)

def baseD (v : ℕ) : List ℕ := (List.range 35).filter (fun w => decide (w ≠ v ∧ w ∉ NN.getD v []))

def dom (D : List (ℕ × List ℕ)) (v : ℕ) : List ℕ :=
  match D.lookup v with
  | some l => l
  | none => baseD v

lemma walkL (M : List (List ℕ)) (A B : List ℕ) (h27 : 27 ∈ A) (h33 : 33 ∈ B)
    (hd : ∀ x ∈ A, x ∉ B)
    (hA : ∀ v ∈ A, ∃ w ∈ A, w ∈ M.getD v [])
    (hB : ∀ v ∈ B, ∃ w ∈ B, w ∈ M.getD v []) : GoalP M := by
  classical
  have fA : ∀ v, ∃ w, v ∈ A → (w ∈ A ∧ w ∈ M.getD v []) := by
    intro v
    by_cases hv : v ∈ A
    · obtain ⟨w, hw, hm⟩ := hA v hv
      exact ⟨w, fun _ => ⟨hw, hm⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  have fB : ∀ v, ∃ w, v ∈ B → (w ∈ B ∧ w ∈ M.getD v []) := by
    intro v
    by_cases hv : v ∈ B
    · obtain ⟨w, hw, hm⟩ := hB v hv
      exact ⟨w, fun _ => ⟨hw, hm⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose gA hgA using fA
  choose gB hgB using fB
  have pA : ∀ i, gA^[i] 27 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h27
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hgA _ ih).1
  have pB : ∀ i, gB^[i] 33 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h33
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hgB _ ih).1
  refine ⟨fun i => gA^[i] 27, fun i => gB^[i] 33, by simp, by simp, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨(hgA _ (pA i)).2, (hgB _ (pB i)).2⟩
  · intro i j h
    have h' : gA^[i] 27 = gB^[j] 33 := h
    exact hd _ (pA i) (h' ▸ pB j)

lemma pairL (M : List (List ℕ)) (e : ℕ → ℕ) (he : ∀ v < 35, e v ∈ M.getD v [])
    (hN : ∀ v < 35, ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (A B nA nB : List ℕ) (h27 : 27 ∈ A) (h33 : 33 ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (hltA : ∀ v ∈ A, v < 35) (hltB : ∀ v ∈ B, v < 35)
    (covA : ∀ v ∈ A, v ∈ nA ∨ ∃ w ∈ NN.getD v [], w ∈ A)
    (covB : ∀ v ∈ B, v ∈ nB ∨ ∃ w ∈ NN.getD v [], w ∈ B)
    (hnA : ∀ v ∈ nA, e v ∈ A) (hnB : ∀ v ∈ nB, e v ∈ B) : GoalP M := by
  apply walkL M A B h27 h33 hd
  · intro v hv
    rcases covA v hv with h | ⟨w, hw, hwA⟩
    · exact ⟨e v, hnA v h, he v (hltA v hv)⟩
    · exact ⟨w, hwA, hN v (hltA v hv) w hw⟩
  · intro v hv
    rcases covB v hv with h | ⟨w, hw, hwB⟩
    · exact ⟨e v, hnB v h, he v (hltB v hv)⟩
    · exact ⟨w, hwB, hN v (hltB v hv) w hw⟩

lemma allmem {e : ℕ → ℕ} (needy A : List ℕ) {D : List (ℕ × List ℕ)}
    (H : ∀ w < 35, e w ∈ dom D w) (hlt : ∀ v ∈ needy, v < 35)
    (hs : ∀ v ∈ needy, ∀ x ∈ dom D v, x ∈ A) : ∀ v ∈ needy, e v ∈ A :=
  fun v hv => hs v hv _ (H v (hlt v hv))

lemma split2 {e : ℕ → ℕ} {D : List (ℕ × List ℕ)} {v : ℕ} (hv : e v ∈ dom D v)
    (l1 l2 : List ℕ) (h : ∀ x ∈ dom D v, x ∈ l1 ∨ x ∈ l2) : e v ∈ l1 ∨ e v ∈ l2 :=
  h _ hv

lemma step {e : ℕ → ℕ} {D : List (ℕ × List ℕ)} (v : ℕ) (l : List ℕ)
    (H : ∀ w < 35, e w ∈ dom D w) (hl : e v ∈ l) :
    ∀ w < 35, e w ∈ dom ((v, l) :: D) w := by
  intro w hw
  by_cases hwv : w = v
  · subst hwv
    simp [dom, List.lookup, hl]
  · have := H w hw
    have hb : (w == v) = false := by simp [hwv]
    unfold dom at this ⊢
    simp only [List.lookup, hb]
    exact this

lemma main (M : List (List ℕ)) (hlen : M.length = 35)
    (h : ∀ v : ℕ, v < 35 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    GoalP M := by
  classical
  have hex : ∀ v, ∃ w, v < 35 → (w ∈ M.getD v [] ∧ w < 35 ∧ w ≠ v ∧ w ∉ NN.getD v []) := by
    intro v
    by_cases hv : v < 35
    · obtain ⟨h1, h2, h3⟩ := h v hv
      have hx : ∃ w, w ∈ M.getD v [] ∧ w ∉ NN.getD v [] := by
        by_contra hc
        push_neg at hc
        have hsub : (M.getD v []).toFinset ⊆ (NN.getD v []).toFinset := by
          intro w hw
          rw [List.mem_toFinset] at hw ⊢
          exact hc w hw
        have hc2 := Finset.card_le_card hsub
        have hl : (NN.getD v []).toFinset.card ≤ 2 := by
          have := List.toFinset_card_le (NN.getD v [])
          have h2 : (NN.getD v []).length = 2 := by
            interval_cases v <;> rfl
          omega
        omega
      obtain ⟨w, hw, hn⟩ := hx
      exact ⟨w, fun _ => ⟨hw, (h2 w hw).1, (h2 w hw).2, hn⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose e hfull using hex
  have he : ∀ v < 35, e v ∈ M.getD v [] := fun v hv => (hfull v hv).1
  have H : ∀ w < 35, e w ∈ dom [] w := by
    intro w hw
    obtain ⟨a, b, c, d⟩ := hfull w hw
    simp [dom, List.lookup, baseD, b, c]
    simpa using d
  have hN : ∀ v < 35, ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (h v hv).1
  have hv := H 2 (by norm_num)
  rcases split2 hv [11, 12, 27, 28, 29, 30, 31] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 34] (by decide) with h1 | h2
  ·
    have H := step 2 [11, 12, 27, 28, 29, 30, 31] H h1
    exact pairL M e he hN [2, 11, 12, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 11, 12, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
  ·
    have H := step 2 [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 34] H h2
    have hv := H 25 (by norm_num)
    rcases split2 hv [1, 24, 33, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
    ·
      have H := step 25 [1, 24, 33, 34] H h1
      exact pairL M e he hN [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28, 29, 30] [1, 24, 25, 33, 34] [] [25] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [25] [1, 24, 25, 33, 34] H (by decide) (by decide))
    ·
      have H := step 25 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32] H h2
      have hv := H 2 (by norm_num)
      rcases split2 hv [19, 20] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 32, 34] (by decide) with h1 | h2
      ·
        have H := step 2 [19, 20] H h1
        exact pairL M e he hN [2, 19, 20, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 19, 20, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
      ·
        have H := step 2 [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 32, 34] H h2
        have hv := H 25 (by norm_num)
        rcases split2 hv [14, 15] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
        ·
          have H := step 25 [14, 15] H h1
          exact pairL M e he hN [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28] [1, 14, 15, 25, 33, 34] [] [25] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28] H (by decide) (by decide)) (allmem [25] [1, 14, 15, 25, 33, 34] H (by decide) (by decide))
        ·
          have H := step 25 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32] H h2
          have hv := H 31 (by norm_num)
          rcases split2 hv [1, 20, 21, 25, 26, 27, 28, 29, 30, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 33] (by decide) with h1 | h2
          ·
            have H := step 31 [1, 20, 21, 25, 26, 27, 28, 29, 30, 34] H h1
            exact pairL M e he hN [1, 20, 21, 25, 26, 27, 28, 29, 30, 31, 34] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33] [31] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [31] [1, 20, 21, 25, 26, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33] H (by decide) (by decide))
          ·
            have H := step 31 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 33] H h2
            have hv := H 26 (by norm_num)
            rcases split2 hv [1, 5, 6, 7, 8, 9, 10, 11, 14, 15, 25, 33, 34] [2, 3, 4, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32] (by decide) with h1 | h2
            ·
              have H := step 26 [1, 5, 6, 7, 8, 9, 10, 11, 14, 15, 25, 33, 34] H h1
              exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29] [1, 5, 6, 7, 8, 9, 10, 11, 14, 15, 25, 26, 33, 34] [] [26] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29] H (by decide) (by decide)) (allmem [26] [1, 5, 6, 7, 8, 9, 10, 11, 14, 15, 25, 26, 33, 34] H (by decide) (by decide))
            ·
              have H := step 26 [2, 3, 4, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32] H h2
              have hv := H 2 (by norm_num)
              rcases split2 hv [15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 21, 22, 23, 24, 25, 26, 32, 34] (by decide) with h1 | h2
              ·
                have H := step 2 [15, 16] H h1
                exact pairL M e he hN [2, 15, 16, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 15, 16, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
              ·
                have H := step 2 [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 21, 22, 23, 24, 25, 26, 32, 34] H h2
                have hv := H 24 (by norm_num)
                rcases split2 hv [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30] [31, 32, 33, 34] (by decide) with h1 | h2
                ·
                  have H := step 24 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30] H h1
                  exact pairL M e he hN [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] [1, 2, 33, 34] [24] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [] [1, 2, 33, 34] H (by decide) (by decide))
                ·
                  have H := step 24 [31, 32, 33, 34] H h2
                  have hv := H 1 (by norm_num)
                  rcases split2 hv [5, 6, 7, 8, 9, 20, 21, 33, 34] [0, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                  ·
                    have H := step 1 [5, 6, 7, 8, 9, 20, 21, 33, 34] H h1
                    exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30] [1, 5, 6, 7, 8, 9, 20, 21, 33, 34] [] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [1] [1, 5, 6, 7, 8, 9, 20, 21, 33, 34] H (by decide) (by decide))
                  ·
                    have H := step 1 [0, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32] H h2
                    have hv := H 1 (by norm_num)
                    rcases split2 hv [16, 17] [0, 3, 4, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                    ·
                      have H := step 1 [16, 17] H h1
                      exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30] [1, 5, 6, 7, 8, 9, 16, 17, 33, 34] [] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [1] [1, 5, 6, 7, 8, 9, 16, 17, 33, 34] H (by decide) (by decide))
                    ·
                      have H := step 1 [0, 3, 4, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32] H h2
                      have hv := H 26 (by norm_num)
                      rcases split2 hv [12, 13] [2, 3, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                      ·
                        have H := step 26 [12, 13] H h1
                        exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30, 31] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25, 26, 33, 34] [] [26] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [26] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25, 26, 33, 34] H (by decide) (by decide))
                      ·
                        have H := step 26 [2, 3, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32] H h2
                        have hv := H 2 (by norm_num)
                        rcases split2 hv [32] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 21, 22, 23, 24, 25, 26, 34] (by decide) with h1 | h2
                        ·
                          have H := step 2 [32] H h1
                          exact pairL M e he hN [2, 27, 28, 29, 30, 31, 32] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 27, 28, 29, 30, 31, 32] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                        ·
                          have H := step 2 [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 21, 22, 23, 24, 25, 26, 34] H h2
                          have hv := H 26 (by norm_num)
                          rcases split2 hv [16, 17] [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                          ·
                            have H := step 26 [16, 17] H h1
                            exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29] [1, 5, 6, 7, 8, 9, 10, 11, 16, 17, 25, 26, 33, 34] [] [26] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29] H (by decide) (by decide)) (allmem [26] [1, 5, 6, 7, 8, 9, 10, 11, 16, 17, 25, 26, 33, 34] H (by decide) (by decide))
                          ·
                            have H := step 26 [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32] H h2
                            have hv := H 2 (by norm_num)
                            rcases split2 hv [23, 24] [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 21, 22, 25, 26, 34] (by decide) with h1 | h2
                            ·
                              have H := step 2 [23, 24] H h1
                              exact pairL M e he hN [2, 23, 24, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 23, 24, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                            ·
                              have H := step 2 [1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 21, 22, 25, 26, 34] H h2
                              have hv := H 1 (by norm_num)
                              rcases split2 hv [24] [0, 3, 4, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 26, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                              ·
                                have H := step 1 [24] H h1
                                exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30] [1, 5, 6, 7, 8, 9, 24, 33, 34] [] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [1] [1, 5, 6, 7, 8, 9, 24, 33, 34] H (by decide) (by decide))
                              ·
                                have H := step 1 [0, 3, 4, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 26, 27, 28, 29, 30, 31, 32] H h2
                                have hv := H 26 (by norm_num)
                                rcases split2 hv [24] [2, 3, 4, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                                ·
                                  have H := step 26 [24] H h1
                                  exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30, 31] [1, 24, 25, 26, 33, 34] [] [26] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [26] [1, 24, 25, 26, 33, 34] H (by decide) (by decide))
                                ·
                                  have H := step 26 [2, 3, 4, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 32] H h2
                                  have hv := H 31 (by norm_num)
                                  rcases split2 hv [6, 7] [0, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 33] (by decide) with h1 | h2
                                  ·
                                    have H := step 31 [6, 7] H h1
                                    exact pairL M e he hN [1, 6, 7, 25, 26, 27, 28, 29, 30, 31] [0, 2, 3, 4, 33] [31] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [31] [1, 6, 7, 25, 26, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 2, 3, 4, 33] H (by decide) (by decide))
                                  ·
                                    have H := step 31 [0, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 33] H h2
                                    have hv := H 2 (by norm_num)
                                    rcases split2 hv [7, 8] [1, 3, 4, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22, 25, 26, 34] (by decide) with h1 | h2
                                    ·
                                      have H := step 2 [7, 8] H h1
                                      exact pairL M e he hN [2, 7, 8, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 7, 8, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                    ·
                                      have H := step 2 [1, 3, 4, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22, 25, 26, 34] H h2
                                      have hv := H 25 (by norm_num)
                                      rcases split2 hv [18, 19] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                                      ·
                                        have H := step 25 [18, 19] H h1
                                        exact pairL M e he hN [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28, 29, 30] [1, 18, 19, 25, 33, 34] [] [25] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [25] [1, 18, 19, 25, 33, 34] H (by decide) (by decide))
                                      ·
                                        have H := step 25 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32] H h2
                                        have hv := H 2 (by norm_num)
                                        rcases split2 hv [9, 10] [1, 3, 4, 5, 6, 13, 14, 17, 18, 21, 22, 25, 26, 34] (by decide) with h1 | h2
                                        ·
                                          have H := step 2 [9, 10] H h1
                                          exact pairL M e he hN [2, 9, 10, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 9, 10, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                        ·
                                          have H := step 2 [1, 3, 4, 5, 6, 13, 14, 17, 18, 21, 22, 25, 26, 34] H h2
                                          have hv := H 2 (by norm_num)
                                          rcases split2 hv [21, 22] [1, 3, 4, 5, 6, 13, 14, 17, 18, 25, 26, 34] (by decide) with h1 | h2
                                          ·
                                            have H := step 2 [21, 22] H h1
                                            exact pairL M e he hN [2, 21, 22, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 21, 22, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                          ·
                                            have H := step 2 [1, 3, 4, 5, 6, 13, 14, 17, 18, 25, 26, 34] H h2
                                            have hv := H 2 (by norm_num)
                                            rcases split2 hv [3, 4] [1, 5, 6, 13, 14, 17, 18, 25, 26, 34] (by decide) with h1 | h2
                                            ·
                                              have H := step 2 [3, 4] H h1
                                              exact pairL M e he hN [2, 3, 4, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 3, 4, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                            ·
                                              have H := step 2 [1, 5, 6, 13, 14, 17, 18, 25, 26, 34] H h2
                                              have hv := H 26 (by norm_num)
                                              rcases split2 hv [22, 23] [2, 3, 4, 18, 19, 20, 21, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                                              ·
                                                have H := step 26 [22, 23] H h1
                                                exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30, 31] [1, 22, 23, 25, 26, 33, 34] [] [26] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [26] [1, 22, 23, 25, 26, 33, 34] H (by decide) (by decide))
                                              ·
                                                have H := step 26 [2, 3, 4, 18, 19, 20, 21, 28, 29, 30, 31, 32] H h2
                                                have hv := H 2 (by norm_num)
                                                rcases split2 hv [5, 6] [1, 13, 14, 17, 18, 25, 26, 34] (by decide) with h1 | h2
                                                ·
                                                  have H := step 2 [5, 6] H h1
                                                  exact pairL M e he hN [2, 5, 6, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 5, 6, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                ·
                                                  have H := step 2 [1, 13, 14, 17, 18, 25, 26, 34] H h2
                                                  have hv := H 23 (by norm_num)
                                                  rcases split2 hv [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30] [2, 25, 26, 31, 32, 33, 34] (by decide) with h1 | h2
                                                  ·
                                                    have H := step 23 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30] H h1
                                                    exact pairL M e he hN [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30] [1, 2, 33, 34] [23] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [23] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [] [1, 2, 33, 34] H (by decide) (by decide))
                                                  ·
                                                    have H := step 23 [2, 25, 26, 31, 32, 33, 34] H h2
                                                    have hv := H 26 (by norm_num)
                                                    rcases split2 hv [18, 19, 20, 21] [2, 3, 4, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                                                    ·
                                                      have H := step 26 [18, 19, 20, 21] H h1
                                                      exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30] [1, 6, 7, 8, 9, 18, 19, 20, 21, 25, 26, 33, 34] [] [26] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [26] [1, 6, 7, 8, 9, 18, 19, 20, 21, 25, 26, 33, 34] H (by decide) (by decide))
                                                    ·
                                                      have H := step 26 [2, 3, 4, 28, 29, 30, 31, 32] H h2
                                                      have hv := H 2 (by norm_num)
                                                      rcases split2 hv [17, 18] [1, 13, 14, 25, 26, 34] (by decide) with h1 | h2
                                                      ·
                                                        have H := step 2 [17, 18] H h1
                                                        exact pairL M e he hN [2, 17, 18, 27, 28, 29, 30, 31] [0, 1, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 17, 18, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                      ·
                                                        have H := step 2 [1, 13, 14, 25, 26, 34] H h2
                                                        have hv := H 34 (by norm_num)
                                                        rcases split2 hv [33] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                                                        ·
                                                          have H := step 34 [33] H h1
                                                          exact pairL M e he hN [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28, 29, 30] [33, 34] [] [34] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [34] [33, 34] H (by decide) (by decide))
                                                        ·
                                                          have H := step 34 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] H h2
                                                          have hv := H 25 (by norm_num)
                                                          rcases split2 hv [5, 6, 7, 8, 9, 16, 17, 22, 23] [0, 3, 4, 10, 11, 12, 13, 20, 21, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                                                          ·
                                                            have H := step 25 [5, 6, 7, 8, 9, 16, 17, 22, 23] H h1
                                                            exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30] [1, 5, 6, 7, 8, 9, 15, 16, 17, 22, 23, 25, 33, 34] [] [25] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [25] [1, 5, 6, 7, 8, 9, 15, 16, 17, 22, 23, 25, 33, 34] H (by decide) (by decide))
                                                          ·
                                                            have H := step 25 [0, 3, 4, 10, 11, 12, 13, 20, 21, 27, 28, 29, 30, 31, 32] H h2
                                                            have hv := H 25 (by norm_num)
                                                            rcases split2 hv [10, 11, 12, 13, 21] [0, 3, 4, 20, 27, 28, 29, 30, 31, 32] (by decide) with h1 | h2
                                                            ·
                                                              have H := step 25 [10, 11, 12, 13, 21] H h1
                                                              exact pairL M e he hN [0, 2, 3, 4, 27, 28, 29, 30] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 25, 33, 34] [] [25] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [25] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 25, 33, 34] H (by decide) (by decide))
                                                            ·
                                                              have H := step 25 [0, 3, 4, 20, 27, 28, 29, 30, 31, 32] H h2
                                                              have hv := H 2 (by norm_num)
                                                              rcases split2 hv [13, 14] [1, 25, 26, 34] (by decide) with h1 | h2
                                                              ·
                                                                have H := step 2 [13, 14] H h1
                                                                exact pairL M e he hN [2, 13, 14, 27, 28, 29, 30, 31] [0, 1, 3, 4, 5, 25, 26, 33] [2] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 13, 14, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [] [0, 1, 3, 4, 5, 25, 26, 33] H (by decide) (by decide))
                                                              ·
                                                                have H := step 2 [1, 25, 26, 34] H h2
                                                                have hv := H 2 (by norm_num)
                                                                rcases split2 hv [25] [1, 26, 34] (by decide) with h1 | h2
                                                                ·
                                                                  have H := step 2 [25] H h1
                                                                  have hv := H 24 (by norm_num)
                                                                  rcases split2 hv [32, 33] [31, 34] (by decide) with h1 | h2
                                                                  ·
                                                                    have H := step 24 [32, 33] H h1
                                                                    exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 25, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] H (by decide) (by decide))
                                                                  ·
                                                                    have H := step 24 [31, 34] H h2
                                                                    have hv := H 24 (by norm_num)
                                                                    rcases split2 hv [34] [31] (by decide) with h1 | h2
                                                                    ·
                                                                      have H := step 24 [34] H h1
                                                                      exact pairL M e he hN [2, 25, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 25, 27, 28, 29] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] H (by decide) (by decide))
                                                                    ·
                                                                      have H := step 24 [31] H h2
                                                                      exact pairL M e he hN [2, 25, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] [2] [24, 31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 25, 27, 28, 29] H (by decide) (by decide)) (allmem [24, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] H (by decide) (by decide))
                                                                ·
                                                                  have H := step 2 [1, 26, 34] H h2
                                                                  have hv := H 25 (by norm_num)
                                                                  rcases split2 hv [29, 30, 31, 32] [0, 3, 4, 20, 27, 28] (by decide) with h1 | h2
                                                                  ·
                                                                    have H := step 25 [29, 30, 31, 32] H h1
                                                                    have hv := H 32 (by norm_num)
                                                                    rcases split2 hv [1, 25, 29, 30, 31, 33, 34] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28] (by decide) with h1 | h2
                                                                    ·
                                                                      have H := step 32 [1, 25, 29, 30, 31, 33, 34] H h1
                                                                      exact pairL M e he hN [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28] [1, 25, 29, 30, 31, 32, 33, 34] [] [25, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 28] H (by decide) (by decide)) (allmem [25, 32] [1, 25, 29, 30, 31, 32, 33, 34] H (by decide) (by decide))
                                                                    ·
                                                                      have H := step 32 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28] H h2
                                                                      have hv := H 2 (by norm_num)
                                                                      rcases split2 hv [34] [1, 26] (by decide) with h1 | h2
                                                                      ·
                                                                        have H := step 2 [34] H h1
                                                                        have hv := H 34 (by norm_num)
                                                                        rcases split2 hv [2, 17, 18, 27, 28, 29] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32] (by decide) with h1 | h2
                                                                        ·
                                                                          have H := step 34 [2, 17, 18, 27, 28, 29] H h1
                                                                          exact pairL M e he hN [2, 17, 18, 27, 28, 29, 34] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 17, 18, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] H (by decide) (by decide))
                                                                        ·
                                                                          have H := step 34 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32] H h2
                                                                          have hv := H 34 (by norm_num)
                                                                          rcases split2 hv [11, 12, 30, 31] [3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] (by decide) with h1 | h2
                                                                          ·
                                                                            have H := step 34 [11, 12, 30, 31] H h1
                                                                            exact pairL M e he hN [2, 11, 12, 27, 28, 29, 30, 31, 34] [0, 1, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 11, 12, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                                          ·
                                                                            have H := step 34 [3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] H h2
                                                                            have hv := H 34 (by norm_num)
                                                                            rcases split2 hv [3, 4] [5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] (by decide) with h1 | h2
                                                                            ·
                                                                              have H := step 34 [3, 4] H h1
                                                                              exact pairL M e he hN [2, 3, 4, 27, 28, 29, 30, 31, 34] [0, 1, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 3, 4, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                                            ·
                                                                              have H := step 34 [5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] H h2
                                                                              have hv := H 34 (by norm_num)
                                                                              rcases split2 hv [9, 10] [5, 6, 7, 8, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] (by decide) with h1 | h2
                                                                              ·
                                                                                have H := step 34 [9, 10] H h1
                                                                                exact pairL M e he hN [2, 9, 10, 27, 28, 29, 30, 31, 34] [0, 1, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 9, 10, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                                              ·
                                                                                have H := step 34 [5, 6, 7, 8, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] H h2
                                                                                have hv := H 23 (by norm_num)
                                                                                rcases split2 hv [25, 26, 33] [2, 31, 32, 34] (by decide) with h1 | h2
                                                                                ·
                                                                                  have H := step 23 [25, 26, 33] H h1
                                                                                  exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 33] [2] [23] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [23] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 33] H (by decide) (by decide))
                                                                                ·
                                                                                  have H := step 23 [2, 31, 32, 34] H h2
                                                                                  have hv := H 34 (by norm_num)
                                                                                  rcases split2 hv [15, 16] [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 32] (by decide) with h1 | h2
                                                                                  ·
                                                                                    have H := step 34 [15, 16] H h1
                                                                                    exact pairL M e he hN [2, 15, 16, 27, 28, 29, 34] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 15, 16, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] H (by decide) (by decide))
                                                                                  ·
                                                                                    have H := step 34 [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 32] H h2
                                                                                    have hv := H 34 (by norm_num)
                                                                                    rcases split2 hv [32] [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26] (by decide) with h1 | h2
                                                                                    ·
                                                                                      have H := step 34 [32] H h1
                                                                                      exact pairL M e he hN [2, 27, 28, 29, 30, 31, 32, 34] [0, 1, 3, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 27, 28, 29, 30, 31, 32, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 25, 26, 33] H (by decide) (by decide))
                                                                                    ·
                                                                                      have H := step 34 [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26] H h2
                                                                                      have hv := H 24 (by norm_num)
                                                                                      rcases split2 hv [32, 33] [31, 34] (by decide) with h1 | h2
                                                                                      ·
                                                                                        have H := step 24 [32, 33] H h1
                                                                                        exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] H (by decide) (by decide))
                                                                                      ·
                                                                                        have H := step 24 [31, 34] H h2
                                                                                        have hv := H 34 (by norm_num)
                                                                                        rcases split2 hv [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 26] [25] (by decide) with h1 | h2
                                                                                        ·
                                                                                          have H := step 34 [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 26] H h1
                                                                                          exact pairL M e he hN [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34] [0, 1, 2, 33] [24, 32, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [24, 32, 34] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34] H (by decide) (by decide)) (allmem [] [0, 1, 2, 33] H (by decide) (by decide))
                                                                                        ·
                                                                                          have H := step 34 [25] H h2
                                                                                          have hv := H 1 (by norm_num)
                                                                                          rcases split2 hv [0, 26, 27, 28, 29, 30] [3, 4, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 31, 32] (by decide) with h1 | h2
                                                                                          ·
                                                                                            have H := step 1 [0, 26, 27, 28, 29, 30] H h1
                                                                                            exact pairL M e he hN [0, 1, 26, 27, 28, 29, 30] [2, 3, 4, 5, 6, 25, 33, 34] [1] [34] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [1] [0, 1, 26, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [34] [2, 3, 4, 5, 6, 25, 33, 34] H (by decide) (by decide))
                                                                                          ·
                                                                                            have H := step 1 [3, 4, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 31, 32] H h2
                                                                                            have hv := H 1 (by norm_num)
                                                                                            rcases split2 hv [3, 22, 23] [4, 10, 11, 12, 13, 14, 15, 18, 19, 31, 32] (by decide) with h1 | h2
                                                                                            ·
                                                                                              have H := step 1 [3, 22, 23] H h1
                                                                                              exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 22, 23, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 22, 23, 33] H (by decide) (by decide))
                                                                                            ·
                                                                                              have H := step 1 [4, 10, 11, 12, 13, 14, 15, 18, 19, 31, 32] H h2
                                                                                              have hv := H 1 (by norm_num)
                                                                                              rcases split2 hv [32] [4, 10, 11, 12, 13, 14, 15, 18, 19, 31] (by decide) with h1 | h2
                                                                                              ·
                                                                                                have H := step 1 [32] H h1
                                                                                                exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 32, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 32, 33] H (by decide) (by decide))
                                                                                              ·
                                                                                                have H := step 1 [4, 10, 11, 12, 13, 14, 15, 18, 19, 31] H h2
                                                                                                have hv := H 1 (by norm_num)
                                                                                                rcases split2 hv [4, 18, 19] [10, 11, 12, 13, 14, 15, 31] (by decide) with h1 | h2
                                                                                                ·
                                                                                                  have H := step 1 [4, 18, 19] H h1
                                                                                                  exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 4, 5, 18, 19, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 4, 5, 18, 19, 33] H (by decide) (by decide))
                                                                                                ·
                                                                                                  have H := step 1 [10, 11, 12, 13, 14, 15, 31] H h2
                                                                                                  have hv := H 1 (by norm_num)
                                                                                                  rcases split2 hv [12, 13] [10, 11, 14, 15, 31] (by decide) with h1 | h2
                                                                                                  ·
                                                                                                    have H := step 1 [12, 13] H h1
                                                                                                    exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 12, 13, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 12, 13, 33] H (by decide) (by decide))
                                                                                                  ·
                                                                                                    have H := step 1 [10, 11, 14, 15, 31] H h2
                                                                                                    have hv := H 1 (by norm_num)
                                                                                                    rcases split2 hv [10, 11] [14, 15, 31] (by decide) with h1 | h2
                                                                                                    ·
                                                                                                      have H := step 1 [10, 11] H h1
                                                                                                      exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 4, 5, 10, 11, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 4, 5, 10, 11, 33] H (by decide) (by decide))
                                                                                                    ·
                                                                                                      have H := step 1 [14, 15, 31] H h2
                                                                                                      have hv := H 1 (by norm_num)
                                                                                                      rcases split2 hv [14, 15] [31] (by decide) with h1 | h2
                                                                                                      ·
                                                                                                        have H := step 1 [14, 15] H h1
                                                                                                        exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 33] H (by decide) (by decide))
                                                                                                      ·
                                                                                                        have H := step 1 [31] H h2
                                                                                                        have hv := H 31 (by norm_num)
                                                                                                        rcases split2 hv [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [0, 3, 4, 5, 33] (by decide) with h1 | h2
                                                                                                        ·
                                                                                                          have H := step 31 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] H h1
                                                                                                          exact pairL M e he hN [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34] [0, 1, 2, 33] [24, 31, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [24, 31, 34] [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 2, 33] H (by decide) (by decide))
                                                                                                        ·
                                                                                                          have H := step 31 [0, 3, 4, 5, 33] H h2
                                                                                                          exact pairL M e he hN [2, 25, 27, 28, 29, 34] [0, 1, 3, 4, 5, 31, 33] [2, 34] [1, 31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [1, 31] [0, 1, 3, 4, 5, 31, 33] H (by decide) (by decide))
                                                                      ·
                                                                        have H := step 2 [1, 26] H h2
                                                                        have hv := H 2 (by norm_num)
                                                                        rcases split2 hv [1] [26] (by decide) with h1 | h2
                                                                        ·
                                                                          have H := step 2 [1] H h1
                                                                          have hv := H 23 (by norm_num)
                                                                          rcases split2 hv [25, 26, 33] [2, 31, 32, 34] (by decide) with h1 | h2
                                                                          ·
                                                                            have H := step 23 [25, 26, 33] H h1
                                                                            exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 33] [2] [23] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [23] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 33] H (by decide) (by decide))
                                                                          ·
                                                                            have H := step 23 [2, 31, 32, 34] H h2
                                                                            have hv := H 24 (by norm_num)
                                                                            rcases split2 hv [33, 34] [31, 32] (by decide) with h1 | h2
                                                                            ·
                                                                              have H := step 24 [33, 34] H h1
                                                                              exact pairL M e he hN [1, 2, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] H (by decide) (by decide))
                                                                            ·
                                                                              have H := step 24 [31, 32] H h2
                                                                              have hv := H 24 (by norm_num)
                                                                              rcases split2 hv [32] [31] (by decide) with h1 | h2
                                                                              ·
                                                                                have H := step 24 [32] H h1
                                                                                exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] H (by decide) (by decide))
                                                                              ·
                                                                                have H := step 24 [31] H h2
                                                                                exact pairL M e he hN [1, 2, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] [2] [24, 31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29] H (by decide) (by decide)) (allmem [24, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] H (by decide) (by decide))
                                                                        ·
                                                                          have H := step 2 [26] H h2
                                                                          have hv := H 24 (by norm_num)
                                                                          rcases split2 hv [32, 33] [31, 34] (by decide) with h1 | h2
                                                                          ·
                                                                            have H := step 24 [32, 33] H h1
                                                                            exact pairL M e he hN [2, 26, 27, 28, 29, 30, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 26, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] H (by decide) (by decide))
                                                                          ·
                                                                            have H := step 24 [31, 34] H h2
                                                                            have hv := H 24 (by norm_num)
                                                                            rcases split2 hv [31] [34] (by decide) with h1 | h2
                                                                            ·
                                                                              have H := step 24 [31] H h1
                                                                              exact pairL M e he hN [2, 26, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] [2] [24, 31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 26, 27, 28, 29] H (by decide) (by decide)) (allmem [24, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] H (by decide) (by decide))
                                                                            ·
                                                                              have H := step 24 [34] H h2
                                                                              exact pairL M e he hN [2, 26, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 26, 27, 28, 29] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] H (by decide) (by decide))
                                                                  ·
                                                                    have H := step 25 [0, 3, 4, 20, 27, 28] H h2
                                                                    have hv := H 2 (by norm_num)
                                                                    rcases split2 hv [34] [1, 26] (by decide) with h1 | h2
                                                                    ·
                                                                      have H := step 2 [34] H h1
                                                                      have hv := H 34 (by norm_num)
                                                                      rcases split2 hv [2, 17, 18, 27, 28, 29] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32] (by decide) with h1 | h2
                                                                      ·
                                                                        have H := step 34 [2, 17, 18, 27, 28, 29] H h1
                                                                        exact pairL M e he hN [2, 17, 18, 27, 28, 29, 34] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 17, 18, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] H (by decide) (by decide))
                                                                      ·
                                                                        have H := step 34 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32] H h2
                                                                        have hv := H 34 (by norm_num)
                                                                        rcases split2 hv [11, 12, 30, 31] [3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] (by decide) with h1 | h2
                                                                        ·
                                                                          have H := step 34 [11, 12, 30, 31] H h1
                                                                          exact pairL M e he hN [2, 11, 12, 27, 28, 29, 30, 31, 34] [0, 1, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 11, 12, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                                        ·
                                                                          have H := step 34 [3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] H h2
                                                                          have hv := H 34 (by norm_num)
                                                                          rcases split2 hv [3, 4] [5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] (by decide) with h1 | h2
                                                                          ·
                                                                            have H := step 34 [3, 4] H h1
                                                                            exact pairL M e he hN [2, 3, 4, 27, 28, 29, 30, 31, 34] [0, 1, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 3, 4, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                                          ·
                                                                            have H := step 34 [5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] H h2
                                                                            have hv := H 34 (by norm_num)
                                                                            rcases split2 hv [9, 10] [5, 6, 7, 8, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] (by decide) with h1 | h2
                                                                            ·
                                                                              have H := step 34 [9, 10] H h1
                                                                              exact pairL M e he hN [2, 9, 10, 27, 28, 29, 30, 31, 34] [0, 1, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 9, 10, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                                            ·
                                                                              have H := step 34 [5, 6, 7, 8, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32] H h2
                                                                              have hv := H 23 (by norm_num)
                                                                              rcases split2 hv [25, 26, 33] [2, 31, 32, 34] (by decide) with h1 | h2
                                                                              ·
                                                                                have H := step 23 [25, 26, 33] H h1
                                                                                exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 33] [2] [23] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [23] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 33] H (by decide) (by decide))
                                                                              ·
                                                                                have H := step 23 [2, 31, 32, 34] H h2
                                                                                have hv := H 34 (by norm_num)
                                                                                rcases split2 hv [15, 16] [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 32] (by decide) with h1 | h2
                                                                                ·
                                                                                  have H := step 34 [15, 16] H h1
                                                                                  exact pairL M e he hN [2, 15, 16, 27, 28, 29, 34] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 15, 16, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] H (by decide) (by decide))
                                                                                ·
                                                                                  have H := step 34 [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 32] H h2
                                                                                  have hv := H 34 (by norm_num)
                                                                                  rcases split2 hv [32] [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26] (by decide) with h1 | h2
                                                                                  ·
                                                                                    have H := step 34 [32] H h1
                                                                                    exact pairL M e he hN [2, 27, 28, 29, 30, 31, 32, 34] [0, 1, 3, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 27, 28, 29, 30, 31, 32, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 25, 26, 33] H (by decide) (by decide))
                                                                                  ·
                                                                                    have H := step 34 [5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26] H h2
                                                                                    have hv := H 24 (by norm_num)
                                                                                    rcases split2 hv [32, 33] [31, 34] (by decide) with h1 | h2
                                                                                    ·
                                                                                      have H := step 24 [32, 33] H h1
                                                                                      exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] H (by decide) (by decide))
                                                                                    ·
                                                                                      have H := step 24 [31, 34] H h2
                                                                                      have hv := H 34 (by norm_num)
                                                                                      rcases split2 hv [7, 8] [5, 6, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26] (by decide) with h1 | h2
                                                                                      ·
                                                                                        have H := step 34 [7, 8] H h1
                                                                                        exact pairL M e he hN [2, 7, 8, 27, 28, 29, 34] [0, 1, 3, 4, 5, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 7, 8, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 4, 5, 25, 26, 33] H (by decide) (by decide))
                                                                                      ·
                                                                                        have H := step 34 [5, 6, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26] H h2
                                                                                        have hv := H 34 (by norm_num)
                                                                                        rcases split2 hv [13, 14] [5, 6, 19, 20, 21, 22, 23, 24, 25, 26] (by decide) with h1 | h2
                                                                                        ·
                                                                                          have H := step 34 [13, 14] H h1
                                                                                          exact pairL M e he hN [2, 13, 14, 27, 28, 29, 30, 31, 34] [0, 1, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 13, 14, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 25, 26, 33] H (by decide) (by decide))
                                                                                        ·
                                                                                          have H := step 34 [5, 6, 19, 20, 21, 22, 23, 24, 25, 26] H h2
                                                                                          have hv := H 34 (by norm_num)
                                                                                          rcases split2 hv [19, 20] [5, 6, 21, 22, 23, 24, 25, 26] (by decide) with h1 | h2
                                                                                          ·
                                                                                            have H := step 34 [19, 20] H h1
                                                                                            exact pairL M e he hN [2, 19, 20, 27, 28, 29, 30, 31, 34] [0, 1, 3, 23, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 19, 20, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 23, 25, 26, 33] H (by decide) (by decide))
                                                                                          ·
                                                                                            have H := step 34 [5, 6, 21, 22, 23, 24, 25, 26] H h2
                                                                                            have hv := H 34 (by norm_num)
                                                                                            rcases split2 hv [21, 22] [5, 6, 23, 24, 25, 26] (by decide) with h1 | h2
                                                                                            ·
                                                                                              have H := step 34 [21, 22] H h1
                                                                                              exact pairL M e he hN [2, 21, 22, 27, 28, 29, 30, 31, 34] [0, 1, 3, 23, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 21, 22, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 23, 25, 26, 33] H (by decide) (by decide))
                                                                                            ·
                                                                                              have H := step 34 [5, 6, 23, 24, 25, 26] H h2
                                                                                              have hv := H 23 (by norm_num)
                                                                                              rcases split2 hv [32] [2, 31, 34] (by decide) with h1 | h2
                                                                                              ·
                                                                                                have H := step 23 [32] H h1
                                                                                                exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33] [2] [23] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [23] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33] H (by decide) (by decide))
                                                                                              ·
                                                                                                have H := step 23 [2, 31, 34] H h2
                                                                                                have hv := H 34 (by norm_num)
                                                                                                rcases split2 hv [5, 6] [23, 24, 25, 26] (by decide) with h1 | h2
                                                                                                ·
                                                                                                  have H := step 34 [5, 6] H h1
                                                                                                  exact pairL M e he hN [2, 5, 6, 27, 28, 29, 30, 31, 34] [0, 1, 3, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 5, 6, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 25, 26, 33] H (by decide) (by decide))
                                                                                                ·
                                                                                                  have H := step 34 [23, 24, 25, 26] H h2
                                                                                                  have hv := H 31 (by norm_num)
                                                                                                  rcases split2 hv [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [0, 3, 4, 5, 33] (by decide) with h1 | h2
                                                                                                  ·
                                                                                                    have H := step 31 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] H h1
                                                                                                    exact pairL M e he hN [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34] [0, 1, 2, 33] [24, 31, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [24, 31, 34] [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [] [0, 1, 2, 33] H (by decide) (by decide))
                                                                                                  ·
                                                                                                    have H := step 31 [0, 3, 4, 5, 33] H h2
                                                                                                    have hv := H 34 (by norm_num)
                                                                                                    rcases split2 hv [23, 24] [25, 26] (by decide) with h1 | h2
                                                                                                    ·
                                                                                                      have H := step 34 [23, 24] H h1
                                                                                                      exact pairL M e he hN [2, 23, 24, 27, 28, 29, 34] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] [2, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 23, 24, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [] [0, 1, 3, 4, 5, 6, 7, 25, 26, 33] H (by decide) (by decide))
                                                                                                    ·
                                                                                                      have H := step 34 [25, 26] H h2
                                                                                                      have hv := H 34 (by norm_num)
                                                                                                      rcases split2 hv [25] [26] (by decide) with h1 | h2
                                                                                                      ·
                                                                                                        have H := step 34 [25] H h1
                                                                                                        have hv := H 1 (by norm_num)
                                                                                                        rcases split2 hv [0, 26, 27, 28, 29, 30] [3, 4, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 31, 32] (by decide) with h1 | h2
                                                                                                        ·
                                                                                                          have H := step 1 [0, 26, 27, 28, 29, 30] H h1
                                                                                                          exact pairL M e he hN [0, 1, 26, 27, 28, 29, 30] [2, 3, 4, 5, 6, 25, 33, 34] [1] [34] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [1] [0, 1, 26, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [34] [2, 3, 4, 5, 6, 25, 33, 34] H (by decide) (by decide))
                                                                                                        ·
                                                                                                          have H := step 1 [3, 4, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 31, 32] H h2
                                                                                                          have hv := H 1 (by norm_num)
                                                                                                          rcases split2 hv [3, 22, 23] [4, 10, 11, 12, 13, 14, 15, 18, 19, 31, 32] (by decide) with h1 | h2
                                                                                                          ·
                                                                                                            have H := step 1 [3, 22, 23] H h1
                                                                                                            exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 22, 23, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 22, 23, 33] H (by decide) (by decide))
                                                                                                          ·
                                                                                                            have H := step 1 [4, 10, 11, 12, 13, 14, 15, 18, 19, 31, 32] H h2
                                                                                                            have hv := H 1 (by norm_num)
                                                                                                            rcases split2 hv [32] [4, 10, 11, 12, 13, 14, 15, 18, 19, 31] (by decide) with h1 | h2
                                                                                                            ·
                                                                                                              have H := step 1 [32] H h1
                                                                                                              exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 32, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 32, 33] H (by decide) (by decide))
                                                                                                            ·
                                                                                                              have H := step 1 [4, 10, 11, 12, 13, 14, 15, 18, 19, 31] H h2
                                                                                                              have hv := H 1 (by norm_num)
                                                                                                              rcases split2 hv [4, 18, 19] [10, 11, 12, 13, 14, 15, 31] (by decide) with h1 | h2
                                                                                                              ·
                                                                                                                have H := step 1 [4, 18, 19] H h1
                                                                                                                exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 4, 5, 18, 19, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 4, 5, 18, 19, 33] H (by decide) (by decide))
                                                                                                              ·
                                                                                                                have H := step 1 [10, 11, 12, 13, 14, 15, 31] H h2
                                                                                                                have hv := H 1 (by norm_num)
                                                                                                                rcases split2 hv [12, 13] [10, 11, 14, 15, 31] (by decide) with h1 | h2
                                                                                                                ·
                                                                                                                  have H := step 1 [12, 13] H h1
                                                                                                                  exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 12, 13, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 12, 13, 33] H (by decide) (by decide))
                                                                                                                ·
                                                                                                                  have H := step 1 [10, 11, 14, 15, 31] H h2
                                                                                                                  have hv := H 1 (by norm_num)
                                                                                                                  rcases split2 hv [10, 11] [14, 15, 31] (by decide) with h1 | h2
                                                                                                                  ·
                                                                                                                    have H := step 1 [10, 11] H h1
                                                                                                                    exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 4, 5, 10, 11, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 4, 5, 10, 11, 33] H (by decide) (by decide))
                                                                                                                  ·
                                                                                                                    have H := step 1 [14, 15, 31] H h2
                                                                                                                    have hv := H 1 (by norm_num)
                                                                                                                    rcases split2 hv [14, 15] [31] (by decide) with h1 | h2
                                                                                                                    ·
                                                                                                                      have H := step 1 [14, 15] H h1
                                                                                                                      exact pairL M e he hN [2, 25, 27, 28, 29, 30, 31, 34] [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 33] [2, 34] [1] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [1] [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 33] H (by decide) (by decide))
                                                                                                                    ·
                                                                                                                      have H := step 1 [31] H h2
                                                                                                                      exact pairL M e he hN [2, 25, 27, 28, 29, 34] [0, 1, 3, 4, 5, 31, 33] [2, 34] [1, 31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 25, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [1, 31] [0, 1, 3, 4, 5, 31, 33] H (by decide) (by decide))
                                                                                                      ·
                                                                                                        have H := step 34 [26] H h2
                                                                                                        have hv := H 32 (by norm_num)
                                                                                                        rcases split2 hv [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 34] [1, 25, 33] (by decide) with h1 | h2
                                                                                                        ·
                                                                                                          have H := step 32 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 34] H h1
                                                                                                          exact pairL M e he hN [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34] [0, 1, 2, 33] [24, 32, 34] [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [24, 32, 34] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34] H (by decide) (by decide)) (allmem [] [0, 1, 2, 33] H (by decide) (by decide))
                                                                                                        ·
                                                                                                          have H := step 32 [1, 25, 33] H h2
                                                                                                          have hv := H 25 (by norm_num)
                                                                                                          rcases split2 hv [0, 3, 20] [4, 27, 28] (by decide) with h1 | h2
                                                                                                          ·
                                                                                                            have H := step 25 [0, 3, 20] H h1
                                                                                                            exact pairL M e he hN [2, 26, 27, 28, 29, 30, 31, 34] [0, 1, 3, 20, 21, 25, 33] [2, 34] [25] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 26, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [25] [0, 1, 3, 20, 21, 25, 33] H (by decide) (by decide))
                                                                                                          ·
                                                                                                            have H := step 25 [4, 27, 28] H h2
                                                                                                            have hv := H 23 (by norm_num)
                                                                                                            rcases split2 hv [31] [2, 34] (by decide) with h1 | h2
                                                                                                            ·
                                                                                                              have H := step 23 [31] H h1
                                                                                                              exact pairL M e he hN [2, 26, 27, 28, 29, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 31, 33] [2, 34] [23, 31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 26, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [23, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 31, 33] H (by decide) (by decide))
                                                                                                            ·
                                                                                                              have H := step 23 [2, 34] H h2
                                                                                                              have hv := H 26 (by norm_num)
                                                                                                              rcases split2 hv [28, 29, 30, 31, 32] [2, 3, 4] (by decide) with h1 | h2
                                                                                                              ·
                                                                                                                have H := step 26 [28, 29, 30, 31, 32] H h1
                                                                                                                exact pairL M e he hN [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27] [1, 25, 26, 28, 29, 30, 31, 32, 33, 34] [] [26, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27] H (by decide) (by decide)) (allmem [26, 32] [1, 25, 26, 28, 29, 30, 31, 32, 33, 34] H (by decide) (by decide))
                                                                                                              ·
                                                                                                                have H := step 26 [2, 3, 4] H h2
                                                                                                                have hv := H 25 (by norm_num)
                                                                                                                rcases split2 hv [27, 28] [4] (by decide) with h1 | h2
                                                                                                                ·
                                                                                                                  have H := step 25 [27, 28] H h1
                                                                                                                  exact pairL M e he hN [0, 1, 25, 27, 28, 29, 30] [2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 26, 33, 34] [25] [23, 26, 34] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [25] [0, 1, 25, 27, 28, 29, 30] H (by decide) (by decide)) (allmem [23, 26, 34] [2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 26, 33, 34] H (by decide) (by decide))
                                                                                                                ·
                                                                                                                  have H := step 25 [4] H h2
                                                                                                                  exact pairL M e he hN [2, 26, 27, 28, 29, 34] [0, 1, 3, 4, 5, 6, 7, 25, 30, 33] [2, 34] [25] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2, 34] [2, 26, 27, 28, 29, 34] H (by decide) (by decide)) (allmem [25] [0, 1, 3, 4, 5, 6, 7, 25, 30, 33] H (by decide) (by decide))
                                                                    ·
                                                                      have H := step 2 [1, 26] H h2
                                                                      have hv := H 2 (by norm_num)
                                                                      rcases split2 hv [1] [26] (by decide) with h1 | h2
                                                                      ·
                                                                        have H := step 2 [1] H h1
                                                                        have hv := H 23 (by norm_num)
                                                                        rcases split2 hv [25, 26, 33] [2, 31, 32, 34] (by decide) with h1 | h2
                                                                        ·
                                                                          have H := step 23 [25, 26, 33] H h1
                                                                          exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 33] [2] [23] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [23] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 33] H (by decide) (by decide))
                                                                        ·
                                                                          have H := step 23 [2, 31, 32, 34] H h2
                                                                          have hv := H 24 (by norm_num)
                                                                          rcases split2 hv [33, 34] [31, 32] (by decide) with h1 | h2
                                                                          ·
                                                                            have H := step 24 [33, 34] H h1
                                                                            exact pairL M e he hN [1, 2, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] H (by decide) (by decide))
                                                                          ·
                                                                            have H := step 24 [31, 32] H h2
                                                                            have hv := H 24 (by norm_num)
                                                                            rcases split2 hv [32] [31] (by decide) with h1 | h2
                                                                            ·
                                                                              have H := step 24 [32] H h1
                                                                              exact pairL M e he hN [1, 2, 27, 28, 29, 30, 31, 34] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29, 30, 31, 34] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] H (by decide) (by decide))
                                                                            ·
                                                                              have H := step 24 [31] H h2
                                                                              exact pairL M e he hN [1, 2, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] [2] [24, 31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [1, 2, 27, 28, 29] H (by decide) (by decide)) (allmem [24, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] H (by decide) (by decide))
                                                                      ·
                                                                        have H := step 2 [26] H h2
                                                                        have hv := H 24 (by norm_num)
                                                                        rcases split2 hv [32, 33] [31, 34] (by decide) with h1 | h2
                                                                        ·
                                                                          have H := step 24 [32, 33] H h1
                                                                          exact pairL M e he hN [2, 26, 27, 28, 29, 30, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 26, 27, 28, 29, 30, 31] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33] H (by decide) (by decide))
                                                                        ·
                                                                          have H := step 24 [31, 34] H h2
                                                                          have hv := H 24 (by norm_num)
                                                                          rcases split2 hv [31] [34] (by decide) with h1 | h2
                                                                          ·
                                                                            have H := step 24 [31] H h1
                                                                            exact pairL M e he hN [2, 26, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] [2] [24, 31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 26, 27, 28, 29] H (by decide) (by decide)) (allmem [24, 31] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33] H (by decide) (by decide))
                                                                          ·
                                                                            have H := step 24 [34] H h2
                                                                            exact pairL M e he hN [2, 26, 27, 28, 29] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] [2] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (allmem [2] [2, 26, 27, 28, 29] H (by decide) (by decide)) (allmem [24] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 33, 34] H (by decide) (by decide))

end PEqualNP.Outside.L_lib_31060

theorem PEqualNP.Outside.L_lib_31060 : (
  let N : List (List ℕ) := [[1, 3], [2, 25], [0, 33], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 24], [1, 2], [2, 26], [0, 27], [2, 28], [0, 29], [2, 30], [0, 31], [2, 32], [0, 2], [0, 34], [0, 1]]
  ∀ M : List (List ℕ), M.length = 35 →
    (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 27 ∧ q 0 = 33 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  exact PEqualNP.Outside.L_lib_31060.main M hlen h
