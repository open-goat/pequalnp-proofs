import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29431

def ok (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

def dj (n A B : ℕ) : Bool := (List.range n).all (fun u => !(A.testBit u && B.testBit u))

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem consE {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (hw : w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
  intro a b h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact hw
  · exact hE a b h

theorem walk (M N : List (List ℕ)) (n : ℕ) (E : List (ℕ × ℕ)) (A s0 : ℕ)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hok : ok n N E A = true) (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  have step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
    intro u hu hA
    have h1 := hok
    simp only [ok, List.all_eq_true, List.mem_range] at h1
    have h2 := h1 u hu
    simp only [hA, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at h2
    obtain ⟨w, hw, hAw, hm⟩ := h2
    exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩
  classical
  let f : ℕ → ℕ := fun u => if h : u < n ∧ A.testBit u = true then Classical.choose (step u h.1 h.2) else 0
  have hf : ∀ u, u < n → A.testBit u = true → f u < n ∧ A.testBit (f u) = true ∧ f u ∈ M.getD u [] := by
    intro u hu hA
    have h3 := Classical.choose_spec (step u hu hA)
    simp only [f, dif_pos (And.intro hu hA)]
    exact h3
  have inv : ∀ i, f^[i] s0 < n ∧ A.testBit (f^[i] s0) = true := by
    intro i
    induction i with
    | zero => exact ⟨hs0, hs⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf _ ih.1 ih.2).1, (hf _ ih.1 ih.2).2.1⟩
  refine ⟨fun i => f^[i] s0, rfl, inv, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact (hf _ (inv i).1 (inv i).2).2.2

theorem fin {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : (ok n N E A && ok n N E B && dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n)) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨⟨⟨hA, hB⟩, hd⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M N n E A s0 hN hE hA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M N n E B t0 hN hE hB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  simp only [dj, List.all_eq_true, List.mem_range] at hd
  have h5 := hd (p i) (hpA i).1
  have h6 := (hpA i).2
  have h7 := (hqB j).2
  rw [hij] at h5 h6
  simp [h6, h7] at h5

end PEqualNP.Outside.L_lib_29431

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29431 : (let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [17, 18], [5, 6], [6, 19], [7, 8], [8, 9], [9, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [6, 7], [9, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 21 → ∀ w ∈ ([[11, 12], [13, 14], [15, 16], [17, 18], [5, 6], [6, 19], [7, 8], [8, 9], [9, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [6, 7], [9, 10]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 47637 2049514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1086804 666283 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1086804 666283 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([3, 4] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 112645 1984170 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([11, 12] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 1088852 664235 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 4097 2093054 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1195368 836247 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1121616 828079 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1056096 615047 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1056064 713389 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 4737 2092414 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1056064 836277 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 4609 2092542 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 7168 2089983 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 6144 2091007 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1228136 869015 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1236328 860823 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1219944 606871 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1252688 836269 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1187168 836255 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1318224 705197 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([9, 10] : List ℕ) (M.getD 20 []) (by have h3 := (hM 20 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 20 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 1087829 665258 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([6, 19] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 19] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 143403 1904340 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 146474 1884885 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([2, 3] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28675 2068476 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28690 2068461 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([4, 5] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 53300 2042187 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040202 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 441869 1589618 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040138 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040266 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040202 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040202 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 55349 2041738 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 55861 2041162 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 54837 2042186 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 285706 1614517 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040138 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 40501 2056586 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 89653 2007370 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040138 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040138 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040138 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040138 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 235565 1853138 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 29315 2067836 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 170029 1927058 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 29187 2067964 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 29698 2067453 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 30722 2066429 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 64530 2032301 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 89106 1999533 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 154642 1901229 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 178221 1918610 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 178221 1918610 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 178221 1918610 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 146474 1868501 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([2, 3] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28675 2068476 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28690 2068461 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([4, 5] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 56885 2040266 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 301069 1730210 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 20530 2076621 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 40501 2056586 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29431.fin hN hE 28722 2068429 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 38965 1590978 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 29315 2067836 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 38965 1599362 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 29187 2067964 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 29698 2067453 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 30722 2066429 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 64530 2032301 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 89106 1999533 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 154642 1901229 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 285714 1737389 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 47157 1590914 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29431.fin hN hE 47157 1590914 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 144043 1903956 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 1323306 690901 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 143915 1903956 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 146474 1901269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 146474 1901269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 146474 1901269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 146474 1901269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 162858 1901269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 179242 1901269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 212010 1868501 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 146474 1901269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 408618 1622741 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
                exact PEqualNP.Outside.L_lib_29431.fin hN hE 1195306 836309 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 1087828 665258 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 114183 1982840 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 1087828 665258 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 1087828 665258 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 56855 2040168 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 81415 2015592 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
              exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
            · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
            exact PEqualNP.Outside.L_lib_29431.fin hN hE 1056096 705183 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 113670 1983161 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 56342 2040489 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 80902 2015913 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
          exact PEqualNP.Outside.L_lib_29431.fin hN hE 47126 2050025 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 112645 1984170 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 177178 1919653 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 177178 1919717 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 113285 1983850 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 176154 1919909 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 113157 1983850 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 176154 1920676 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 112645 1984170 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 112645 1984170 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 112645 1984170 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 120837 1975978 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 112645 1984170 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 275482 1821349 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 144410 1919653 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 144410 1919653 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
        exact PEqualNP.Outside.L_lib_29431.fin hN hE 144410 1919653 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1086804 666283 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 55319 2041512 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 79895 2016936 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47127 2050024 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 47637 2049514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([2, 3] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 176156 1854819 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1070418 699053 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 178717 1852770 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 178717 1852770 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 178717 1852898 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 178205 1852834 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 178205 1853090 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 29698 2067453 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 176669 1854818 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 28674 2068477 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1111378 723629 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1144146 690861 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 309789 1721698 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 178717 1852770 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 178717 1852770 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 178717 1852770 (by decide +kernel)
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 47765 2049386 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47701 2049450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48021 2049130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47701 2049450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1310615 786536 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47701 2049450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1572767 524384 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47701 2049450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48021 2049130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47701 2049450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47701 2049450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1302423 794728 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1294231 802920 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47701 2049450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48021 2049130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1441695 655456 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1310623 786528 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1572767 524384 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48021 2049130 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 47637 2049514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([9, 10] : List ℕ) (M.getD 20 []) (by have h3 := (hM 20 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 20 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1085781 667306 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48661 2048490 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1085780 665258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1085780 665258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 46613 2050410 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1192298 839317 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 40469 2056554 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 78870 2015592 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 48663 2048488 (by decide +kernel)
    · exact (hwne rfl).elim
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 47637 2049514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 47637 2049514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 47637 2049514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 55317 2041514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 47637 2049514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 112661 1984170 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 170517 1844586 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 309269 1787562 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    exact PEqualNP.Outside.L_lib_29431.fin hN hE 1193322 838293 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29431.ex ([9, 20] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 20] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 45397 2051754 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 143722 1871509 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47445 2049706 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 143722 1871509 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47445 2049706 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 143722 1920661 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47445 2049706 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1195547 786848 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 144746 1870485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47445 2049706 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47445 2049706 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47445 2049706 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 55637 2041514 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 47445 2049706 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 112981 1984170 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 170325 1844906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 301397 1713834 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29431.consE hwM hE
      exact PEqualNP.Outside.L_lib_29431.fin hN hE 1094678 999784 (by decide +kernel)
    · exact (hwK (by decide)).elim
