import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30133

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

def N0 : List (List ℕ) := [[1, 4], [3, 4], [8, 9], [4, 5], [5, 10], [6, 7], [7, 11], [2, 12], [0, 1, 9], [0, 1], [5, 6], [2, 7], [0, 2]]
def Ms0 : List ℕ := [18, 24, 768, 48, 1056, 192, 2176, 4100, 515, 3, 96, 132, 5]

def cert : Tree := (.B 0 [(2,(.B 12 [(1,(.L 261 4346)),(3,(.L 261 4344)),(4,(.L 261 4344)),(5,(.L 261 4344)),(6,(.L 261 4344)),(7,(.L 261 4344)),(8,(.L 517 4602)),(9,(.L 261 4858)),(10,(.L 261 5368)),(11,(.L 261 6392))])),(3,(.L 3414 4265)),(5,(.L 3414 4265)),(6,(.B 12 [(1,(.L 3413 4266)),(3,(.L 3415 4264)),(4,(.L 2373 4282)),(5,(.L 3415 4264)),(6,(.B 10 [(0,(.L 1303 4328)),(1,(.L 1303 4328)),(2,(.L 1303 4328)),(3,(.L 485 1050)),(4,(.L 1303 4328)),(7,(.B 1 [(0,(.L 263 4344)),(2,(.L 263 4344)),(5,(.L 2406 5273)),(6,(.L 2374 4281)),(7,(.B 11 [(0,(.L 1430 2153)),(1,(.L 1429 2154)),(3,(.L 1431 2152)),(4,(.L 391 2168)),(5,(.L 1431 2152)),(6,(.L 1431 2152)),(8,(.L 1685 2410)),(9,(.L 1429 2666)),(10,(.L 391 3192)),(12,(.L 1431 6248))])),(8,(.L 263 4344)),(9,(.L 775 4344)),(10,(.L 3398 4281)),(11,(.L 2311 4344)),(12,(.B 7 [(0,(.L 4358 249)),(1,(.L 3413 170)),(3,(.L 3415 168)),(4,(.L 4359 248)),(5,(.L 3415 168)),(6,(.L 4359 248)),(8,(.L 3669 426)),(9,(.L 3413 682)),(10,(.L 4359 1272)),(11,(.L 4359 2296))]))])),(8,(.L 1303 4328)),(9,(.L 1815 4328)),(11,(.L 3351 4328)),(12,(.B 7 [(0,(.L 5398 233)),(1,(.L 3413 170)),(3,(.L 3415 168)),(4,(.L 2373 186)),(5,(.L 3415 168)),(6,(.L 5399 232)),(8,(.L 3669 426)),(9,(.L 3413 682)),(10,(.L 2373 1210)),(11,(.L 5399 2280))]))])),(7,(.L 3415 4264)),(8,(.L 3669 4522)),(9,(.L 3413 4778)),(10,(.L 2373 5306)),(11,(.B 10 [(0,(.L 1303 6376)),(1,(.L 1303 6376)),(2,(.L 1303 6376)),(3,(.L 485 1050)),(4,(.L 1303 6376)),(7,(.B 6 [(0,(.L 1367 6312)),(1,(.L 1367 6312)),(2,(.L 1367 6312)),(3,(.L 1431 104)),(4,(.L 1367 6312)),(5,(.L 1431 104)),(8,(.L 1367 6312)),(9,(.L 1879 6312)),(10,(.L 1367 6312)),(12,(.L 3478 4201))])),(8,(.L 1303 6376)),(9,(.L 1815 6376)),(11,(.L 3350 4329)),(12,(.B 7 [(0,(.L 5398 233)),(1,(.L 3413 170)),(3,(.L 3415 168)),(4,(.L 2373 186)),(5,(.L 3415 168)),(6,(.L 5399 232)),(8,(.L 3669 426)),(9,(.L 3413 682)),(10,(.L 2373 1210)),(11,(.L 5399 2280))]))]))])),(7,(.L 3414 4265)),(8,(.L 3670 4521)),(9,(.L 3414 4777)),(10,(.B 4 [(0,(.B 12 [(1,(.L 277 4330)),(3,(.L 279 4328)),(4,(.L 3397 4282)),(5,(.L 279 4328)),(6,(.L 279 4328)),(7,(.L 279 4328)),(8,(.L 533 4586)),(9,(.L 277 4842)),(10,(.L 279 5352)),(11,(.L 279 6376))])),(1,(.L 1509 26)),(2,(.L 278 5353)),(3,(.L 1509 26)),(6,(.L 2390 5289)),(7,(.B 11 [(0,(.L 406 3177)),(1,(.L 405 2154)),(3,(.L 407 2152)),(4,(.B 1 [(0,(.L 391 2168)),(2,(.L 391 2168)),(5,(.L 423 3160)),(6,(.L 2374 4249)),(7,(.L 391 2168)),(8,(.L 391 2168)),(9,(.L 903 2168)),(10,(.L 3430 4249)),(11,(.L 2310 4345)),(12,(.L 4487 2168))])),(5,(.L 407 2152)),(6,(.L 407 2152)),(8,(.L 661 2410)),(9,(.L 405 2666)),(10,(.L 407 3176)),(12,(.L 406 7273))])),(8,(.L 278 5353)),(9,(.L 1509 538)),(11,(.L 2326 5353)),(12,(.B 7 [(0,(.L 4374 1257)),(1,(.L 3413 170)),(3,(.L 3415 168)),(4,(.L 3397 186)),(5,(.L 3415 168)),(6,(.L 4375 1256)),(8,(.L 3669 426)),(9,(.L 3413 682)),(10,(.L 4375 1256)),(11,(.L 4375 3304))]))])),(11,(.B 12 [(1,(.L 3413 4266)),(3,(.L 3415 4264)),(4,(.L 2309 4346)),(5,(.L 3415 4264)),(6,(.L 2309 4346)),(7,(.L 3415 4264)),(8,(.L 3669 4522)),(9,(.L 3413 4778)),(10,(.L 2309 5370)),(11,(.B 6 [(0,(.L 1367 6312)),(1,(.L 1367 6312)),(2,(.L 1367 6312)),(3,(.L 2309 122)),(4,(.L 1367 6312)),(5,(.L 2309 122)),(8,(.L 1367 6312)),(9,(.L 1879 6312)),(10,(.L 1367 6312)),(12,(.B 7 [(0,(.L 5462 2217)),(1,(.L 3413 170)),(3,(.L 3415 168)),(4,(.L 2309 250)),(5,(.L 3415 168)),(6,(.L 2309 250)),(8,(.L 3669 426)),(9,(.L 3413 682)),(10,(.L 2309 1274)),(11,(.L 5463 2216))]))]))])),(12,(.L 3414 4265))])

theorem ms_ok : maskOK 13 N0 Ms0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkTree 7 13 N0 Ms0 2 3 [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30133

theorem PEqualNP.Outside.L_lib_30133 :
  let N : List (List ℕ) := [[1, 4], [3, 4], [8, 9], [4, 5], [5, 10], [6, 7], [7, 11], [2, 12], [0, 1, 9], [0, 1], [5, 6], [2, 7], [0, 2]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30133.tree_sound hM PEqualNP.Outside.L_lib_30133.ms_ok 7 PEqualNP.Outside.L_lib_30133.cert [] (by intro a b h; simp at h) PEqualNP.Outside.L_lib_30133.cert_ok
