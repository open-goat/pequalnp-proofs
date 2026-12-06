import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30825

def NN : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 10], [5, 12], [6, 13, 16], [0, 14], [1, 2], [2, 3], [3, 4], [4, 11], [4, 5], [5, 6, 16], [0, 6, 16], [0, 15], [0, 1], [0, 14]]

lemma extra (L : List ℕ) (a b : ℕ) (h3 : 3 ≤ L.toFinset.card) : ∃ w ∈ L, w ≠ a ∧ w ≠ b := by
  by_contra hcon
  have hsub : L.toFinset ⊆ ({a, b} : Finset ℕ) := by
    intro w hw
    rw [List.mem_toFinset] at hw
    by_cases hwa : w = a
    · simp [hwa]
    · by_cases hwb : w = b
      · simp [hwb]
      · exact absurd ⟨w, hw, hwa, hwb⟩ hcon
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

lemma branch (M : List (List ℕ))
    (h : ∀ v : ℕ, v < 17 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (v a b : ℕ) (hv : v < 17) :
    ∃ w, w < 17 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b ∧ w ∈ M.getD v [] := by
  obtain ⟨w, hw, ha, hb⟩ := extra (M.getD v []) a b (h v hv).2.2
  exact ⟨w, ((h v hv).2.1 w hw).1, ((h v hv).2.1 w hw).2, ha, hb, hw⟩

lemma xnil (M : List (List ℕ)) : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by
  intro e he
  cases he

lemma xcons (M : List (List ℕ)) (v w : ℕ) (X : List (ℕ × ℕ)) (hw : w ∈ M.getD v [])
    (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 []) : ∀ e ∈ (v, w) :: X, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he2
  · exact hw
  · exact hX e he2

lemma walks (M : List (List ℕ))
    (h : ∀ v : ℕ, v < 17 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (X : List (ℕ × ℕ)) (s c : List ℕ)
    (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 [])
    (hgood : c.getD 5 0 = 1 ∧ c.getD 15 0 = 2 ∧ ∀ v ∈ List.range 17,
      (c.getD v 0 = 0 ∨ (s.getD v 0 < 17 ∧ c.getD (s.getD v 0) 0 = c.getD v 0 ∧
        (s.getD v 0 ∈ NN.getD v [] ∨ (v, s.getD v 0) ∈ X)))) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h5, h15, hall⟩ := hgood
  have hstep : ∀ v : ℕ, v < 17 → c.getD v 0 ≠ 0 →
      (s.getD v 0 < 17 ∧ c.getD (s.getD v 0) 0 = c.getD v 0 ∧
        (s.getD v 0 ∈ NN.getD v [] ∨ (v, s.getD v 0) ∈ X)) := by
    intro v hv hc
    rcases hall v (List.mem_range.mpr hv) with h0 | hs
    · exact absurd h0 hc
    · exact hs
  have hedge : ∀ v : ℕ, v < 17 → c.getD v 0 ≠ 0 → s.getD v 0 ∈ M.getD v [] := by
    intro v hv hc
    rcases (hstep v hv hc).2.2 with hn | hx
    · exact (h v hv).1 _ hn
    · exact hX (v, s.getD v 0) hx
  have key : ∀ (a k : ℕ), a < 17 → c.getD a 0 = k → k ≠ 0 → ∀ i : ℕ,
      (fun v => s.getD v 0)^[i] a < 17 ∧ c.getD ((fun v => s.getD v 0)^[i] a) 0 = k := by
    intro a k ha hk hk0 i
    induction i with
    | zero => exact ⟨ha, hk⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hc : c.getD ((fun v => s.getD v 0)^[m] a) 0 ≠ 0 := by rw [ih.2]; exact hk0
      have hs := hstep _ ih.1 hc
      exact ⟨hs.1, hs.2.1.trans ih.2⟩
  have hp := key 5 1 (by norm_num) h5 (by norm_num)
  have hq := key 15 2 (by norm_num) h15 (by norm_num)
  refine ⟨fun i => (fun v => s.getD v 0)^[i] 5, fun i => (fun v => s.getD v 0)^[i] 15, rfl, rfl, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show (fun v => s.getD v 0)^[i + 1] 5 ∈ M.getD ((fun v => s.getD v 0)^[i] 5) []
      rw [Function.iterate_succ_apply']
      exact hedge _ (hp i).1 (by rw [(hp i).2]; norm_num)
    · show (fun v => s.getD v 0)^[i + 1] 15 ∈ M.getD ((fun v => s.getD v 0)^[i] 15) []
      rw [Function.iterate_succ_apply']
      exact hedge _ (hq i).1 (by rw [(hq i).2]; norm_num)
  · intro i j hij
    have hij2 : (fun v => s.getD v 0)^[i] 5 = (fun v => s.getD v 0)^[j] 15 := hij
    have h1 := (hp i).2
    rw [hij2, (hq j).2] at h1
    norm_num at h1

lemma main (M : List (List ℕ))
    (h : ∀ v : ℕ, v < 17 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w11, hlt11, hne11, ha11, hb11, hw11⟩ := branch M h 11 4 5 (by norm_num)
  interval_cases w11 <;> try first | exact absurd rfl hne11 | exact absurd rfl ha11 | exact absurd rfl hb11
  · obtain ⟨w14, hlt14, hne14, ha14, hb14, hw14⟩ := branch M h 14 0 15 (by norm_num)
    interval_cases w14 <;> try first | exact absurd rfl hne14 | exact absurd rfl ha14 | exact absurd rfl hb14
    · exact walks M h [(11, 0), (14, 1)] [7, 8, 9, 10, 12, 16, 0, 2, 3, 4, 11, 5, 6, 0, 1, 0, 14] [2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 1 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 2)] [1, 8, 9, 10, 5, 16, 0, 0, 3, 4, 11, 0, 0, 0, 2, 0, 14] [2, 2, 1, 2, 1, 1, 0, 0, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 2 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 3)] [1, 2, 9, 10, 12, 16, 0, 0, 0, 4, 11, 5, 6, 0, 3, 0, 14] [2, 2, 2, 1, 2, 1, 2, 0, 0, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 3 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 4)] [1, 2, 3, 10, 5, 16, 0, 0, 0, 0, 11, 0, 0, 0, 4, 0, 14] [2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 4 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 5)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 5 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 6)] [1, 2, 3, 10, 0, 16, 14, 0, 0, 0, 11, 0, 0, 0, 6, 0, 14] [2, 2, 2, 2, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 6 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 7)] [1, 8, 9, 10, 5, 16, 0, 2, 3, 4, 11, 0, 0, 0, 7, 0, 14] [2, 2, 1, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 7 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 8)] [1, 2, 9, 10, 12, 16, 0, 0, 3, 4, 11, 5, 6, 0, 8, 0, 14] [2, 2, 2, 1, 2, 1, 2, 0, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 8 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 9)] [1, 2, 3, 10, 5, 16, 0, 0, 0, 4, 11, 0, 0, 0, 9, 0, 14] [2, 2, 2, 2, 1, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 9 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 10)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 11, 5, 6, 0, 10, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 10 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 11)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 5, 6, 0, 11, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 1, 2, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 11 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 12)] [1, 2, 3, 10, 0, 16, 0, 0, 0, 0, 11, 0, 5, 0, 12, 0, 14] [2, 2, 2, 2, 0, 1, 0, 0, 0, 0, 2, 2, 1, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 12 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 13)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 16, 13, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 1, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 13 _ hw14 (xnil M))) (by decide)
    · exact walks M h [(11, 0), (14, 16)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 0, 16, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 0 _ hw11 (xcons M 14 16 _ hw14 (xnil M))) (by decide)
  · exact walks M h [(11, 1)] [7, 8, 9, 10, 5, 16, 0, 2, 3, 4, 11, 1, 0, 0, 0, 1, 14] [1, 2, 1, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 1 _ hw11 (xnil M)) (by decide)
  · obtain ⟨w7, hlt7, hne7, ha7, hb7, hw7⟩ := branch M h 7 1 2 (by norm_num)
    interval_cases w7 <;> try first | exact absurd rfl hne7 | exact absurd rfl ha7 | exact absurd rfl hb7
    · exact walks M h [(11, 2), (7, 0)] [7, 2, 3, 10, 0, 16, 0, 0, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 0 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 3)] [7, 2, 9, 10, 12, 16, 14, 3, 0, 4, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 1, 2, 1, 2, 1, 0, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 3 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 4)] [7, 2, 3, 10, 5, 16, 0, 4, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 1, 1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 4 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 5)] [7, 2, 3, 10, 0, 16, 0, 5, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 5 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 6)] [7, 2, 3, 10, 0, 16, 0, 6, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 6 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 8)] [7, 2, 9, 10, 12, 16, 14, 8, 3, 4, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 8 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 9)] [7, 2, 3, 10, 5, 16, 0, 9, 0, 4, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 1, 1, 0, 1, 0, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 9 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 10)] [7, 2, 3, 4, 12, 16, 14, 10, 0, 0, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 2, 2, 1, 2, 1, 0, 0, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 10 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 11)] [7, 2, 3, 4, 12, 16, 14, 11, 0, 0, 0, 5, 6, 0, 15, 1, 0] [1, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 2, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 11 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 12)] [7, 2, 3, 10, 0, 16, 0, 12, 0, 0, 11, 2, 5, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 12 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 13)] [7, 2, 3, 10, 0, 16, 0, 13, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 1, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 13 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 2), (7, 14)] [7, 2, 3, 10, 0, 16, 0, 14, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 14 _ hw7 (xnil M))) (by decide)
    · obtain ⟨w14, hlt14, hne14, ha14, hb14, hw14⟩ := branch M h 14 0 15 (by norm_num)
      interval_cases w14 <;> try first | exact absurd rfl hne14 | exact absurd rfl ha14 | exact absurd rfl hb14
      · exact walks M h [(11, 2), (7, 15), (14, 1)] [7, 8, 9, 10, 12, 16, 0, 2, 3, 4, 11, 5, 6, 0, 1, 0, 14] [2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 1 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 2)] [7, 0, 9, 0, 5, 16, 0, 15, 0, 4, 0, 0, 0, 0, 2, 0, 14] [2, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 2 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 3)] [1, 2, 9, 10, 12, 16, 0, 0, 0, 4, 11, 5, 6, 0, 3, 0, 14] [2, 2, 2, 1, 2, 1, 2, 0, 0, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 3 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 4)] [1, 2, 3, 10, 5, 16, 0, 0, 0, 0, 11, 2, 0, 0, 4, 0, 14] [2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 4 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 5)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 5 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 6)] [1, 2, 3, 10, 0, 16, 14, 0, 0, 0, 11, 2, 0, 0, 6, 0, 14] [2, 2, 2, 2, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 6 _ hw14 (xnil M)))) (by decide)
      · obtain ⟨w0, hlt0, hne0, ha0, hb0, hw0⟩ := branch M h 0 1 7 (by norm_num)
        interval_cases w0 <;> try first | exact absurd rfl hne0 | exact absurd rfl ha0 | exact absurd rfl hb0
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 2)] [2, 8, 9, 10, 12, 16, 0, 1, 3, 4, 11, 5, 6, 0, 7, 0, 14] [2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 2 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 3)] [3, 2, 9, 10, 12, 16, 14, 1, 0, 4, 11, 5, 6, 0, 7, 1, 0] [1, 2, 2, 1, 2, 1, 2, 2, 0, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 3 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 4)] [4, 0, 9, 10, 12, 16, 0, 2, 0, 3, 11, 2, 6, 0, 7, 0, 14] [2, 0, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 4 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 5)] [5, 2, 3, 10, 0, 16, 0, 0, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 5 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 6)] [6, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 0, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 2, 1, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 6 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 8)] [8, 2, 9, 10, 12, 16, 14, 1, 3, 4, 11, 5, 6, 0, 7, 1, 0] [1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 8 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 9)] [9, 0, 3, 10, 12, 16, 0, 2, 0, 4, 11, 2, 6, 0, 7, 0, 14] [2, 0, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 9 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 10)] [10, 2, 3, 4, 12, 16, 14, 1, 0, 0, 11, 5, 6, 0, 7, 1, 0] [1, 2, 2, 2, 2, 1, 2, 2, 0, 0, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 10 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 11)] [11, 2, 3, 4, 12, 16, 14, 1, 0, 0, 0, 5, 6, 0, 7, 1, 0] [1, 2, 2, 2, 2, 1, 2, 2, 0, 0, 0, 1, 2, 0, 2, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 11 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 12)] [12, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 6, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 2, 1, 0, 1, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 12 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 13)] [13, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 0, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 2, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 13 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 14)] [14, 2, 3, 10, 0, 16, 0, 0, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 14 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 15)] [15, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 0, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 15 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 2), (7, 15), (14, 7), (0, 16)] [16, 2, 3, 10, 0, 16, 0, 0, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 16 _ hw0 (xnil M))))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 8)] [1, 2, 9, 10, 12, 16, 0, 0, 3, 4, 11, 5, 6, 0, 8, 0, 14] [2, 2, 2, 1, 2, 1, 2, 0, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 8 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 9)] [1, 2, 3, 10, 5, 16, 0, 0, 0, 4, 11, 2, 0, 0, 9, 0, 14] [2, 2, 2, 2, 1, 1, 0, 0, 0, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 9 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 10)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 11, 5, 6, 0, 10, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 10 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 11)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 5, 6, 0, 11, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 1, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 11 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 12)] [1, 2, 3, 10, 0, 16, 0, 0, 0, 0, 11, 2, 5, 0, 12, 0, 14] [2, 2, 2, 2, 0, 1, 0, 0, 0, 0, 2, 2, 1, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 12 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 13)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 16, 13, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 1, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 13 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 2), (7, 15), (14, 16)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 0, 16, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 16 _ hw14 (xnil M)))) (by decide)
    · exact walks M h [(11, 2), (7, 16)] [7, 2, 3, 10, 0, 16, 0, 16, 0, 0, 11, 2, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 2 _ hw11 (xcons M 7 16 _ hw7 (xnil M))) (by decide)
  · exact walks M h [(11, 3)] [7, 8, 9, 10, 5, 16, 0, 2, 3, 4, 11, 3, 0, 0, 0, 1, 14] [1, 2, 1, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 3 _ hw11 (xnil M)) (by decide)
  · exact walks M h [(11, 6)] [7, 8, 9, 10, 5, 16, 14, 2, 3, 4, 11, 6, 0, 0, 15, 1, 0] [1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 0, 0, 2, 2, 1] (xcons M 11 6 _ hw11 (xnil M)) (by decide)
  · obtain ⟨w0, hlt0, hne0, ha0, hb0, hw0⟩ := branch M h 0 1 7 (by norm_num)
    interval_cases w0 <;> try first | exact absurd rfl hne0 | exact absurd rfl ha0 | exact absurd rfl hb0
    · exact walks M h [(11, 7), (0, 2)] [2, 8, 9, 10, 5, 16, 0, 1, 3, 4, 11, 7, 0, 0, 0, 1, 14] [1, 2, 1, 2, 1, 1, 0, 2, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 2 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 3)] [3, 2, 9, 10, 12, 16, 14, 0, 0, 4, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 1, 2, 1, 2, 0, 0, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 3 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 4)] [4, 2, 3, 10, 5, 16, 0, 1, 0, 0, 11, 7, 0, 0, 0, 1, 14] [1, 2, 2, 2, 1, 1, 0, 2, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 4 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 5)] [5, 2, 3, 10, 0, 16, 0, 1, 0, 0, 11, 7, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 5 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 6)] [6, 2, 3, 10, 0, 16, 0, 1, 0, 0, 11, 7, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 1, 2, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 6 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 8)] [8, 2, 9, 10, 12, 16, 14, 0, 3, 4, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 1, 2, 1, 2, 0, 1, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 8 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 9)] [9, 2, 3, 10, 5, 16, 0, 1, 0, 4, 11, 7, 0, 0, 0, 1, 14] [1, 2, 2, 2, 1, 1, 0, 2, 0, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 9 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 10)] [10, 2, 3, 4, 12, 16, 14, 0, 0, 0, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 2, 2, 1, 2, 0, 0, 0, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 10 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 11)] [11, 2, 3, 4, 12, 16, 14, 0, 0, 0, 0, 5, 6, 0, 15, 1, 0] [1, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 1, 2, 0, 2, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 11 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 12)] [12, 2, 3, 10, 0, 16, 0, 1, 0, 0, 11, 7, 5, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 12 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 13)] [13, 2, 3, 10, 0, 16, 0, 1, 0, 0, 11, 7, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 0, 1, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 13 _ hw0 (xnil M))) (by decide)
    · exact walks M h [(11, 7), (0, 14)] [14, 2, 3, 10, 0, 16, 0, 1, 0, 0, 11, 7, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 14 _ hw0 (xnil M))) (by decide)
    · obtain ⟨w14, hlt14, hne14, ha14, hb14, hw14⟩ := branch M h 14 0 15 (by norm_num)
      interval_cases w14 <;> try first | exact absurd rfl hne14 | exact absurd rfl ha14 | exact absurd rfl hb14
      · exact walks M h [(11, 7), (0, 15), (14, 1)] [7, 8, 9, 10, 12, 16, 0, 2, 3, 4, 11, 5, 6, 0, 1, 0, 14] [2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 1 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 2)] [1, 8, 9, 10, 5, 16, 0, 1, 3, 4, 11, 7, 0, 0, 2, 0, 14] [2, 2, 1, 2, 1, 1, 0, 2, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 2 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 3)] [1, 2, 9, 10, 12, 16, 0, 0, 0, 4, 11, 5, 6, 0, 3, 0, 14] [2, 2, 2, 1, 2, 1, 2, 0, 0, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 3 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 4)] [1, 2, 3, 10, 5, 16, 0, 1, 0, 0, 11, 7, 0, 0, 4, 0, 14] [2, 2, 2, 2, 1, 1, 0, 2, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 4 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 5)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 5 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 6)] [1, 2, 3, 10, 0, 16, 14, 1, 0, 0, 11, 7, 0, 0, 6, 0, 14] [2, 2, 2, 2, 0, 1, 1, 2, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 6 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 7)] [15, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 0, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 7 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 8)] [1, 2, 9, 10, 12, 16, 0, 0, 3, 4, 11, 5, 6, 0, 8, 0, 14] [2, 2, 2, 1, 2, 1, 2, 0, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 8 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 9)] [1, 2, 3, 10, 5, 16, 0, 1, 0, 4, 11, 7, 0, 0, 9, 0, 14] [2, 2, 2, 2, 1, 1, 0, 2, 0, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 9 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 10)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 11, 5, 6, 0, 10, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 10 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 11)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 5, 6, 0, 11, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 1, 2, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 11 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 12)] [1, 2, 3, 10, 0, 16, 0, 1, 0, 0, 11, 7, 5, 0, 12, 0, 14] [2, 2, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 12 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 13)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 16, 13, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 1, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 13 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 7), (0, 15), (14, 16)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 0, 16, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 15 _ hw0 (xcons M 14 16 _ hw14 (xnil M)))) (by decide)
    · exact walks M h [(11, 7), (0, 16)] [16, 2, 3, 10, 0, 16, 0, 1, 0, 0, 11, 7, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 7 _ hw11 (xcons M 0 16 _ hw0 (xnil M))) (by decide)
  · exact walks M h [(11, 8)] [7, 8, 9, 10, 5, 16, 0, 2, 3, 4, 11, 8, 0, 0, 0, 1, 14] [1, 2, 1, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 8 _ hw11 (xnil M)) (by decide)
  · obtain ⟨w7, hlt7, hne7, ha7, hb7, hw7⟩ := branch M h 7 1 2 (by norm_num)
    interval_cases w7 <;> try first | exact absurd rfl hne7 | exact absurd rfl ha7 | exact absurd rfl hb7
    · exact walks M h [(11, 9), (7, 0)] [7, 2, 3, 10, 0, 16, 0, 0, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 0 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 3)] [7, 2, 9, 10, 12, 16, 14, 3, 0, 4, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 1, 2, 1, 2, 1, 0, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 3 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 4)] [7, 2, 3, 10, 5, 16, 0, 4, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 1, 1, 0, 1, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 4 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 5)] [7, 2, 3, 10, 0, 16, 0, 5, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 5 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 6)] [7, 2, 3, 10, 0, 16, 0, 6, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 6 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 8)] [7, 2, 9, 10, 12, 16, 14, 8, 3, 4, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 8 _ hw7 (xnil M))) (by decide)
    · obtain ⟨w2, hlt2, hne2, ha2, hb2, hw2⟩ := branch M h 2 3 9 (by norm_num)
      interval_cases w2 <;> try first | exact absurd rfl hne2 | exact absurd rfl ha2 | exact absurd rfl hb2
      · exact walks M h [(11, 9), (7, 9), (2, 0)] [7, 8, 0, 10, 0, 16, 0, 2, 3, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 1, 2, 0, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 0 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 1)] [7, 2, 1, 0, 5, 16, 0, 9, 0, 4, 0, 0, 0, 0, 0, 1, 14] [1, 2, 2, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 1 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 4)] [7, 8, 4, 10, 5, 16, 0, 2, 3, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 1, 2, 1, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 4 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 5)] [7, 8, 5, 10, 0, 16, 0, 2, 3, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 1, 2, 0, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 5 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 6)] [7, 8, 6, 10, 0, 16, 0, 2, 3, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 1, 2, 0, 1, 1, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 6 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 7)] [7, 8, 7, 10, 0, 16, 0, 2, 3, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 1, 2, 0, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 7 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 8)] [7, 2, 8, 0, 5, 16, 0, 9, 2, 4, 0, 0, 0, 0, 0, 1, 14] [1, 2, 2, 0, 1, 1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 8 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 10)] [7, 8, 10, 4, 12, 16, 14, 2, 3, 0, 11, 5, 6, 0, 15, 1, 0] [1, 2, 1, 2, 2, 1, 2, 1, 2, 0, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 10 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 11)] [7, 8, 11, 4, 12, 16, 14, 2, 3, 0, 0, 5, 6, 0, 15, 1, 0] [1, 2, 1, 2, 2, 1, 2, 1, 2, 0, 0, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 11 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 12)] [7, 8, 12, 10, 0, 16, 0, 2, 3, 3, 11, 9, 5, 0, 0, 1, 14] [1, 2, 1, 2, 0, 1, 0, 1, 2, 2, 2, 2, 1, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 12 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 13)] [7, 8, 13, 10, 0, 16, 0, 2, 3, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 1, 2, 0, 1, 0, 1, 2, 2, 2, 2, 0, 1, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 13 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 14)] [7, 8, 14, 10, 0, 16, 0, 2, 3, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 1, 2, 0, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 14 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 15)] [7, 2, 15, 0, 5, 16, 0, 9, 0, 4, 0, 0, 0, 0, 0, 1, 14] [1, 2, 2, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 15 _ hw2 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 9), (2, 16)] [7, 8, 16, 10, 0, 16, 0, 2, 3, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 1, 2, 0, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 9 _ hw7 (xcons M 2 16 _ hw2 (xnil M)))) (by decide)
    · exact walks M h [(11, 9), (7, 10)] [7, 2, 3, 4, 12, 16, 14, 10, 0, 0, 11, 5, 6, 0, 15, 1, 0] [1, 2, 2, 2, 2, 1, 2, 1, 0, 0, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 10 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 11)] [7, 2, 3, 4, 12, 16, 14, 11, 0, 0, 0, 5, 6, 0, 15, 1, 0] [1, 2, 2, 2, 2, 1, 2, 1, 0, 0, 0, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 11 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 12)] [7, 2, 3, 10, 0, 16, 0, 12, 0, 3, 11, 9, 5, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 2, 2, 2, 1, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 12 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 13)] [7, 2, 3, 10, 0, 16, 0, 13, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 2, 2, 2, 0, 1, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 13 _ hw7 (xnil M))) (by decide)
    · exact walks M h [(11, 9), (7, 14)] [7, 2, 3, 10, 0, 16, 0, 14, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 14 _ hw7 (xnil M))) (by decide)
    · obtain ⟨w14, hlt14, hne14, ha14, hb14, hw14⟩ := branch M h 14 0 15 (by norm_num)
      interval_cases w14 <;> try first | exact absurd rfl hne14 | exact absurd rfl ha14 | exact absurd rfl hb14
      · exact walks M h [(11, 9), (7, 15), (14, 1)] [7, 8, 9, 10, 12, 16, 0, 2, 3, 4, 11, 5, 6, 0, 1, 0, 14] [2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 1 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 2)] [7, 0, 9, 0, 5, 16, 0, 15, 0, 4, 0, 0, 0, 0, 2, 0, 14] [2, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 2 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 3)] [1, 2, 9, 10, 12, 16, 0, 0, 0, 4, 11, 5, 6, 0, 3, 0, 14] [2, 2, 2, 1, 2, 1, 2, 0, 0, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 3 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 4)] [1, 2, 3, 10, 5, 16, 0, 0, 0, 3, 11, 9, 0, 0, 4, 0, 14] [2, 2, 2, 2, 1, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 4 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 5)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 5 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 6)] [1, 2, 3, 10, 0, 16, 14, 0, 0, 3, 11, 9, 0, 0, 6, 0, 14] [2, 2, 2, 2, 0, 1, 1, 0, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 6 _ hw14 (xnil M)))) (by decide)
      · obtain ⟨w0, hlt0, hne0, ha0, hb0, hw0⟩ := branch M h 0 1 7 (by norm_num)
        interval_cases w0 <;> try first | exact absurd rfl hne0 | exact absurd rfl ha0 | exact absurd rfl hb0
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 2)] [2, 8, 9, 10, 12, 16, 0, 1, 3, 4, 11, 5, 6, 0, 7, 0, 14] [2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 2 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 3)] [3, 2, 9, 10, 12, 16, 14, 1, 0, 4, 11, 5, 6, 0, 7, 1, 0] [1, 2, 2, 1, 2, 1, 2, 2, 0, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 3 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 4)] [4, 0, 9, 10, 12, 16, 0, 2, 0, 3, 11, 5, 6, 0, 7, 0, 14] [2, 0, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 4 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 5)] [5, 2, 3, 10, 0, 16, 0, 0, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 5 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 6)] [6, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 0, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 2, 1, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 6 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 8)] [8, 2, 9, 10, 12, 16, 14, 1, 3, 4, 11, 5, 6, 0, 7, 1, 0] [1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 8 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 9)] [9, 0, 3, 10, 12, 16, 0, 2, 0, 4, 11, 5, 6, 0, 7, 0, 14] [2, 0, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 9 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 10)] [10, 2, 3, 4, 12, 16, 14, 1, 0, 0, 11, 5, 6, 0, 7, 1, 0] [1, 2, 2, 2, 2, 1, 2, 2, 0, 0, 1, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 10 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 11)] [11, 2, 3, 4, 12, 16, 14, 1, 0, 0, 0, 5, 6, 0, 7, 1, 0] [1, 2, 2, 2, 2, 1, 2, 2, 0, 0, 0, 1, 2, 0, 2, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 11 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 12)] [12, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 6, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 2, 1, 0, 1, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 12 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 13)] [13, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 0, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 2, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 13 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 14)] [14, 2, 3, 10, 0, 16, 0, 0, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 14 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 15)] [15, 0, 9, 0, 5, 16, 0, 2, 0, 4, 0, 0, 0, 0, 7, 0, 14] [2, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 15 _ hw0 (xnil M))))) (by decide)
        · exact walks M h [(11, 9), (7, 15), (14, 7), (0, 16)] [16, 2, 3, 10, 0, 16, 0, 0, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 7 _ hw14 (xcons M 0 16 _ hw0 (xnil M))))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 8)] [1, 2, 9, 10, 12, 16, 0, 0, 3, 4, 11, 5, 6, 0, 8, 0, 14] [2, 2, 2, 1, 2, 1, 2, 0, 1, 2, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 8 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 9)] [7, 0, 0, 0, 5, 16, 0, 15, 0, 4, 0, 0, 0, 0, 9, 0, 14] [2, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 9 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 10)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 11, 5, 6, 0, 10, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 1, 1, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 10 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 11)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 5, 6, 0, 11, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 1, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 11 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 12)] [1, 2, 3, 10, 0, 16, 0, 0, 0, 3, 11, 9, 5, 0, 12, 0, 14] [2, 2, 2, 2, 0, 1, 0, 0, 0, 2, 2, 2, 1, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 12 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 13)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 16, 13, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 1, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 13 _ hw14 (xnil M)))) (by decide)
      · exact walks M h [(11, 9), (7, 15), (14, 16)] [1, 2, 3, 4, 12, 16, 0, 0, 0, 0, 0, 0, 6, 0, 16, 0, 14] [2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 15 _ hw7 (xcons M 14 16 _ hw14 (xnil M)))) (by decide)
    · exact walks M h [(11, 9), (7, 16)] [7, 2, 3, 10, 0, 16, 0, 16, 0, 3, 11, 9, 0, 0, 0, 1, 14] [1, 2, 2, 2, 0, 1, 0, 1, 0, 2, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 9 _ hw11 (xcons M 7 16 _ hw7 (xnil M))) (by decide)
  · exact walks M h [(11, 10)] [7, 8, 9, 10, 5, 16, 0, 2, 3, 4, 11, 10, 0, 0, 0, 1, 14] [1, 2, 1, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 10 _ hw11 (xnil M)) (by decide)
  · exact walks M h [(11, 12)] [7, 8, 9, 10, 5, 16, 14, 2, 3, 4, 11, 12, 6, 0, 15, 1, 0] [1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 2, 0, 2, 2, 1] (xcons M 11 12 _ hw11 (xnil M)) (by decide)
  · exact walks M h [(11, 13)] [7, 8, 9, 10, 5, 16, 14, 2, 3, 4, 11, 13, 0, 6, 15, 1, 0] [1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1] (xcons M 11 13 _ hw11 (xnil M)) (by decide)
  · exact walks M h [(11, 14)] [7, 8, 9, 10, 5, 16, 0, 2, 3, 4, 11, 14, 0, 0, 15, 1, 0] [1, 2, 1, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 2, 2, 1] (xcons M 11 14 _ hw11 (xnil M)) (by decide)
  · exact walks M h [(11, 15)] [7, 8, 9, 10, 5, 16, 0, 2, 3, 4, 11, 15, 0, 0, 0, 1, 14] [1, 2, 1, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 1, 2, 1] (xcons M 11 15 _ hw11 (xnil M)) (by decide)
  · exact walks M h [(11, 16)] [7, 8, 9, 10, 5, 13, 0, 2, 3, 4, 11, 16, 0, 6, 15, 1, 14] [1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 2, 0, 1, 2, 2, 2] (xcons M 11 16 _ hw11 (xnil M)) (by decide)

end PEqualNP.Outside.L_lib_30825

theorem PEqualNP.Outside.L_lib_30825 : (
  let N : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 10], [5, 12], [6, 13, 16], [0, 14], [1, 2], [2, 3], [3, 4], [4, 11], [4, 5], [5, 6, 16], [0, 6, 16], [0, 15], [0, 1], [0, 14]]
  ∀ M : List (List ℕ), M.length = 17 →
    (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30825.main M h
