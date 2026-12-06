import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30006

inductive Tree where
  | L (a b : ℕ)
  | B (v : ℕ) (cs : List (ℕ × Tree))

def ok (n : ℕ) (Ms : List ℕ) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (Ms.getD u 0 &&& A) != 0 ||
    E.any (fun p => p.1 == u && p.2 < n && A.testBit p.2))

def maskOK (n : ℕ) (N : List (List ℕ)) (Ms : List ℕ) : Bool :=
  (List.range n).all (fun u => decide (Ms.getD u 0 < 2 ^ n) &&
    (List.range n).all (fun w => !(Ms.getD u 0).testBit w || decide (w ∈ N.getD u [])))

def lookup (w : ℕ) : List (ℕ × Tree) → Option Tree
  | [] => none
  | (k, t) :: rest => if k == w then some t else lookup w rest

def checkTree : ℕ → ℕ → List (List ℕ) → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → Tree → Bool
  | 0, _, _, _, _, _, _, _ => false
  | _ + 1, n, _, Ms, s0, t0, E, .L a b =>
    (a &&& b) == 0 && a.testBit s0 && b.testBit t0 &&
      decide (s0 < n) && decide (t0 < n) && ok n Ms E a && ok n Ms E b
  | fuel + 1, n, N, Ms, s0, t0, E, .B v cs =>
    decide (v < n) && decide ((N.getD v []).toFinset.card < 3) &&
      (List.range n).all (fun w =>
        decide (w = v) || decide (w ∈ N.getD v []) ||
          match lookup w cs with
          | none => false
          | some sub => checkTree fuel n N Ms s0 t0 ((v, w) :: E) sub)

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  have h1 : ∀ w ∈ L, w ∈ K := fun w hw => by
    by_contra hwk
    exact h ⟨w, hw, hwk⟩
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h1 x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem exists_bit_and {n m A : ℕ} (hm : m < 2 ^ n) (hne : (m &&& A) != 0) :
    ∃ w < n, m.testBit w = true ∧ A.testBit w = true := by
  have h0 : m &&& A ≠ 0 := by simpa using hne
  by_contra hall
  apply h0
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hw : w < n
  · cases hmw : m.testBit w with
    | false => rfl
    | true =>
      cases hAw : A.testBit w with
      | false => rfl
      | true => exact absurd ⟨w, hw, hmw, hAw⟩ hall
  · have : m.testBit w = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hw)))
    rw [this]; rfl

theorem walk (M N : List (List ℕ)) (Ms : List ℕ) (n : ℕ) (E : List (ℕ × ℕ)) (A s0 : ℕ)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hMs : maskOK n N Ms = true)
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hok : ok n Ms E A = true) (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  have step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
    intro u hu hA
    have h1 := hok
    simp only [ok, List.all_eq_true, List.mem_range] at h1
    have h2 := h1 u hu
    simp only [hA, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
    rcases h2 with hbit | hany
    · have hm1 := hMs
      simp only [maskOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm1
      obtain ⟨hlt, hmem⟩ := hm1 u hu
      obtain ⟨w, hw, hmw, hAw⟩ := exists_bit_and hlt hbit
      have h3 := hmem w hw
      simp only [hmw, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
      exact ⟨w, hw, hAw, hN u hu w h3⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hany
      obtain ⟨⟨a, b⟩, hab, ⟨ha, hb⟩, hAb⟩ := hany
      subst ha
      exact ⟨b, hb, hAb, hE a b hab⟩
  classical
  let f : ℕ → ℕ := fun u => if h : u < n ∧ A.testBit u = true then Classical.choose (step u h.1 h.2) else 0
  have hf' : ∀ u, u < n → A.testBit u = true → f u < n ∧ A.testBit (f u) = true ∧ f u ∈ M.getD u [] := by
    intro u hu hA
    have h3 := Classical.choose_spec (step u hu hA)
    have h4 : f u = Classical.choose (step u hu hA) := by simp only [f, hu, hA, and_self, ↓reduceDIte]
    rw [h4]
    exact h3
  have inv : ∀ i, f^[i] s0 < n ∧ A.testBit (f^[i] s0) = true := by
    intro i
    induction i with
    | zero => exact ⟨hs0, hs⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf' _ ih.1 ih.2).1, (hf' _ ih.1 ih.2).2.1⟩
  refine ⟨fun i => f^[i] s0, rfl, inv, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact (hf' _ (inv i).1 (inv i).2).2.2

theorem fin {M N : List (List ℕ)} {Ms : List ℕ} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hMs : maskOK n N Ms = true)
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : ((A &&& B) == 0 && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n) && ok n Ms E A && ok n Ms E B) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, hA⟩, hB⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M N Ms n E A s0 hN hMs hE hA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M N Ms n E B t0 hN hMs hE hB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  have hbit := congrArg (fun x => x.testBit (p i)) hd
  rw [Nat.testBit_and, Nat.zero_testBit, (hpA i).2, hij, (hqB j).2] at hbit
  exact Bool.noConfusion hbit

theorem tree_sound {M N : List (List ℕ)} {Ms : List ℕ} {n s0 t0 : ℕ}
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hMs : maskOK n N Ms = true)
    (fuel : ℕ) (T : Tree) (E : List (ℕ × ℕ))
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hchk : checkTree fuel n N Ms s0 t0 E T = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing T E with
  | zero => simp [checkTree] at hchk
  | succ fuel ih =>
    cases T with
    | L a b =>
      exact fin (fun v hv => (hM v hv).1) hMs hE a b hchk
    | B v cs =>
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
      obtain ⟨⟨hv, hdeg⟩, hall⟩ := hchk
      obtain ⟨w, hwM, hwK⟩ := ex (N.getD v []) (M.getD v []) (lt_of_lt_of_le hdeg (hM v hv).2.2)
      obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
      have h1 := hall w hwlt
      simp only [Bool.or_eq_true, decide_eq_true_eq, hwne, hwK, false_or] at h1
      cases hlu : lookup w cs with
      | none => simp [hlu] at h1
      | some sub =>
        simp only [hlu] at h1
        have hE' : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
          intro a b hm
          rcases List.mem_cons.mp hm with hEq | hm
          · cases hEq; exact hwM
          · exact hE a b hm
        exact ih sub ((v, w) :: E) hE' h1

def N0 : List (List ℕ) := [[1, 2], [2, 11], [3, 7], [0, 2], [2, 5], [3, 6], [2, 3], [3, 8], [0, 9], [3, 10], [0, 12], [3, 4], [0, 3]]
def Ms0 : List ℕ := [6, 2052, 136, 5, 36, 72, 12, 264, 513, 1032, 4097, 24, 9]

def cert : Tree := (.B 3 [(1,(.B 1 [(0,(.L 3 2060)),(3,(.L 10 2453)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 499 2060)),(8,(.L 371 2060)),(9,(.L 1651 2060)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 42 2453)),(6,(.L 74 2453)),(7,(.L 387 2060)),(8,(.L 259 2060)),(9,(.L 522 2453)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(4,(.L 391 2104)),(5,(.L 391 2088)),(6,(.L 391 2120)),(7,(.B 2 [(0,(.L 7 2184)),(1,(.L 7 2184)),(4,(.L 23 2184)),(5,(.L 103 2184)),(6,(.L 71 2184)),(8,(.L 263 2184)),(9,(.L 1543 2184)),(10,(.L 1031 2184)),(11,(.B 1 [(0,(.L 3 2060)),(3,(.L 11 2068)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 499 2060)),(8,(.L 371 2060)),(9,(.L 1651 2060)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 43 2068)),(6,(.L 75 2068)),(7,(.L 138 2068)),(8,(.L 259 2060)),(9,(.L 523 2068)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(12,(.L 4103 2184))])),(8,(.B 7 [(0,(.L 135 2824)),(1,(.L 135 2824)),(2,(.L 135 2824)),(4,(.L 151 2824)),(5,(.L 231 2824)),(6,(.L 199 2824)),(9,(.B 2 [(0,(.L 7 2824)),(1,(.L 7 2824)),(4,(.L 23 2824)),(5,(.L 103 2824)),(6,(.L 71 2824)),(8,(.B 1 [(0,(.L 3 2060)),(3,(.B 8 [(1,(.L 266 3733)),(2,(.L 11 2452)),(3,(.L 1671 2312)),(4,(.L 1671 2360)),(5,(.L 1671 2344)),(6,(.L 1671 2376)),(7,(.L 11 2452)),(10,(.B 9 [(0,(.L 647 7432)),(1,(.L 647 7432)),(2,(.L 647 7432)),(4,(.L 663 7432)),(5,(.L 743 7432)),(6,(.L 711 7432)),(7,(.L 647 7432)),(8,(.L 11 2964)),(11,(.L 11 2964)),(12,(.B 10 [(1,(.L 1290 6805)),(2,(.L 11 3988)),(3,(.L 4743 3336)),(4,(.L 4743 3384)),(5,(.L 4743 3368)),(6,(.L 4743 3400)),(7,(.L 11 3988)),(8,(.L 4743 3336)),(9,(.L 11 3988)),(11,(.L 4743 3336))]))])),(11,(.L 1671 2312)),(12,(.L 1671 6408))])),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 499 2060)),(8,(.L 371 2060)),(9,(.L 1651 2060)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.B 6 [(0,(.L 99 2060)),(1,(.L 98 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 483 2060)),(8,(.L 355 2060)),(9,(.L 1635 2060)),(10,(.L 1123 2060)),(11,(.L 14 2160)),(12,(.L 4195 2060))])),(6,(.B 6 [(0,(.L 67 2060)),(1,(.L 66 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 451 2060)),(8,(.L 323 2060)),(9,(.L 1603 2060)),(10,(.L 1091 2060)),(11,(.L 14 2160)),(12,(.L 4163 2060))])),(7,(.L 387 2060)),(8,(.L 259 2060)),(9,(.L 1539 2060)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(9,(.B 8 [(1,(.B 1 [(0,(.L 3 2060)),(3,(.L 266 3733)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 498 2060)),(8,(.L 370 2060)),(9,(.L 1651 2060)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 298 3733)),(6,(.L 330 3733)),(7,(.L 394 3605)),(8,(.L 258 2060)),(9,(.L 1539 2060)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(2,(.B 1 [(0,(.L 3 2060)),(3,(.L 11 2452)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 499 2060)),(8,(.L 371 2060)),(9,(.L 1651 2060)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 43 2452)),(6,(.L 75 2452)),(7,(.L 387 2060)),(8,(.L 259 2060)),(9,(.L 523 2452)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(3,(.L 1671 2312)),(4,(.L 1671 2360)),(5,(.L 1671 2344)),(6,(.L 1671 2376)),(7,(.L 1543 2440)),(10,(.B 9 [(0,(.L 647 7432)),(1,(.L 647 7432)),(2,(.L 647 7432)),(4,(.L 663 7432)),(5,(.L 743 7432)),(6,(.L 711 7432)),(7,(.L 647 7432)),(8,(.B 1 [(0,(.L 3 2060)),(3,(.L 11 2964)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 15 3056)),(8,(.L 15 2928)),(9,(.L 14 2928)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 43 2964)),(6,(.L 75 2964)),(7,(.L 139 2836)),(8,(.L 259 2060)),(9,(.L 770 2060)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(11,(.B 1 [(0,(.L 3 2060)),(3,(.L 11 2964)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 15 3056)),(8,(.L 15 2928)),(9,(.L 14 2672)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 43 2964)),(6,(.L 75 2964)),(7,(.L 139 2580)),(8,(.L 259 2060)),(9,(.L 1539 2060)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(12,(.B 10 [(1,(.B 0 [(3,(.L 1926 2057)),(4,(.L 1926 2105)),(5,(.L 1926 2089)),(6,(.L 1926 2121)),(7,(.L 1542 2185)),(8,(.L 1670 2313)),(9,(.L 1414 2569)),(10,(.B 1 [(0,(.L 3 2060)),(3,(.L 1290 6677)),(4,(.B 6 [(0,(.L 14 3185)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 14 3569)),(8,(.L 14 3441)),(9,(.L 14 3697)),(10,(.L 14 3185)),(11,(.L 14 2160)),(12,(.L 14 7281))])),(5,(.L 1322 6677)),(6,(.L 1354 6677)),(7,(.L 1418 6677)),(8,(.L 259 2060)),(9,(.L 1538 2060)),(10,(.L 1026 2060)),(12,(.L 4099 2060))])),(11,(.L 1926 2057)),(12,(.L 1926 6153))])),(2,(.B 0 [(3,(.L 1926 2057)),(4,(.L 1926 2105)),(5,(.L 1926 2089)),(6,(.L 1926 2121)),(7,(.L 1542 2185)),(8,(.L 1670 2313)),(9,(.L 1414 2569)),(10,(.B 1 [(0,(.L 3 2060)),(3,(.L 11 3988)),(4,(.B 6 [(0,(.L 14 3185)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 14 3569)),(8,(.L 14 3441)),(9,(.L 14 3697)),(10,(.L 14 3185)),(11,(.L 14 2160)),(12,(.L 14 7281))])),(5,(.L 43 3988)),(6,(.L 75 3988)),(7,(.L 139 3604)),(8,(.L 259 2060)),(9,(.L 523 3476)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(11,(.L 1926 2057)),(12,(.L 1926 6153))])),(3,(.L 4743 3336)),(4,(.L 4743 3384)),(5,(.L 4743 3368)),(6,(.L 4743 3400)),(7,(.L 4615 3464)),(8,(.L 4743 3336)),(9,(.B 1 [(0,(.L 3 2060)),(3,(.L 11 3988)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 15 4080)),(8,(.L 15 3952)),(9,(.L 14 3696)),(10,(.L 15 3696)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 43 3988)),(6,(.L 75 3988)),(7,(.L 139 3604)),(8,(.L 259 2060)),(9,(.L 1538 2060)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(11,(.L 4743 3336))]))])),(11,(.L 1671 2312)),(12,(.L 1671 6408))])),(10,(.L 1031 2952)),(11,(.B 1 [(0,(.L 3 2060)),(3,(.L 11 2068)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 499 2060)),(8,(.L 371 2060)),(9,(.L 1651 2060)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 43 2068)),(6,(.L 75 2068)),(7,(.L 139 2068)),(8,(.L 259 2060)),(9,(.L 523 2068)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(12,(.L 4103 2952))])),(10,(.L 1159 2824)),(11,(.B 1 [(0,(.L 3 2060)),(3,(.L 11 2196)),(4,(.B 6 [(0,(.L 115 2060)),(1,(.L 114 2060)),(4,(.L 14 2160)),(5,(.L 14 2160)),(7,(.L 14 2288)),(8,(.L 371 2060)),(9,(.L 1651 2060)),(10,(.L 1139 2060)),(11,(.L 14 2160)),(12,(.L 4211 2060))])),(5,(.L 43 2196)),(6,(.L 75 2196)),(7,(.L 387 2060)),(8,(.L 259 2060)),(9,(.L 523 2196)),(10,(.L 1027 2060)),(12,(.L 4099 2060))])),(12,(.L 4231 2824))])),(9,(.L 391 2568)),(10,(.L 391 7176)),(11,(.L 391 2056)),(12,(.L 391 6152))])

theorem ms_ok : maskOK 13 N0 Ms0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkTree 11 13 N0 Ms0 1 11 [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30006

theorem PEqualNP.Outside.L_lib_30006 :
  let N : List (List ℕ) := [[1, 2], [2, 11], [3, 7], [0, 2], [2, 5], [3, 6], [2, 3], [3, 8], [0, 9], [3, 10], [0, 12], [3, 4], [0, 3]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30006.tree_sound hM PEqualNP.Outside.L_lib_30006.ms_ok 11 PEqualNP.Outside.L_lib_30006.cert [] (by intro a b h; simp at h) PEqualNP.Outside.L_lib_30006.cert_ok
